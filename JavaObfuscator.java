import com.sun.source.tree.*;
import com.sun.source.util.*;
import javax.lang.model.element.*;
import javax.tools.*;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;
import java.util.regex.*;

// Учебная переработка идеи проекта AlexIT17/Obfuscator:
// https://github.com/AlexIT17/Obfuscator
// Для запуска нужен JDK 17 или новее. Внешние библиотеки не нужны.
final class JavaObfuscator {
    // Результат обработки: путь к файлу, размеры до и после, число переименований.
    record Result(Path output, int before, int after, int renamed) {}

    // Токен - отдельный фрагмент исходного текста. Литералы хранятся целиком.
    private record Token(int from, int to, String text, boolean comment) {}

    // Распознаём комментарии, строки, символы, идентификаторы и остальной текст.
    // Комментарии не входят в строковые литералы и наоборот.
    private static final Pattern TOKEN = Pattern.compile(
        "(?s)//[^\\r\\n]*|/\\*.*?\\*/|"
        + "\"\"\"(?:\\\\.|(?!\"\"\").)*\"\"\"|"
        + "\"(?:\\\\.|[^\"\\\\])*\"|'(?:\\\\.|[^'\\\\])*'|"
        + "\\p{javaJavaIdentifierStart}\\p{javaJavaIdentifierPart}*|[^\\s]"
    );

    private static List<Token> readTokens(String source) {
        List<Token> result = new ArrayList<>();
        Matcher matcher = TOKEN.matcher(source);
        while (matcher.find()) {
            String text = matcher.group();
            boolean comment = text.startsWith("//") || text.startsWith("/*");
            result.add(new Token(matcher.start(), matcher.end(), text, comment));
        }
        return result;
    }

    // Запуск обфускатора из другого класса, например из графического интерфейса.
    static Result process(Path source) throws IOException {
        source = source.toAbsolutePath().normalize();
        if (!source.getFileName().toString().endsWith(".java"))
            throw new IOException("Выберите файл с расширением .java");

        String original = Files.readString(source, StandardCharsets.UTF_8);
        String code = original.startsWith("\uFEFF") ? original.substring(1) : original;
        // JDK обрабатывает Unicode-подстановки до разбора токенов.
        // В учебном варианте такие неоднозначные исходники не обрабатываем.
        if (Pattern.compile("\\\\u+[0-9a-fA-F]{4}").matcher(code).find())
            throw new IOException("Unicode-подстановки в исходнике не поддерживаются.");

        List<Token> tokens = readTokens(code);
        Path folder = source.resolveSibling("obfuscated");
        Set<String> occupied = new HashSet<>();
        for (Token token : tokens) occupied.add(token.text());
        if (Files.isDirectory(folder)) {
            try (DirectoryStream<Path> files = Files.newDirectoryStream(folder, "*.java")) {
                for (Path file : files) occupied.add(file.getFileName().toString().replace(".java", ""));
            }
        }

        // Компилятор разбирает программу и определяет, к какому объявлению
        // относится каждое употребление имени (это надёжнее простой замены текста).
        try (Parsed parsed = parse(source, code)) {
            Rewrite rewrite = new Rewrite(parsed, tokens, occupied);
            String filename = source.getFileName().toString();
            String oldClass = filename.substring(0, filename.length() - 5);
            String targetClass = rewrite.prepare(oldClass);
            String result = compact(tokens, rewrite.replacements);
            Path output = folder.resolve(targetClass + ".java");

            // Если после изменения код перестал проходить проверку JDK,
            // не сохраняем потенциально сломанный файл.
            try (Parsed ignored = parse(output, result, source.getParent())) {
                Files.createDirectories(folder);
                Files.writeString(output, result, StandardCharsets.UTF_8,
                    StandardOpenOption.CREATE_NEW);
            }
            return new Result(output, original.getBytes(StandardCharsets.UTF_8).length,
                    result.getBytes(StandardCharsets.UTF_8).length, rewrite.names.size());
        }
    }

    // Храним дерево исходника и объект Trees для определения позиций и символов.
    private record Parsed(CompilationUnitTree unit, Trees trees,
                          StandardJavaFileManager files) implements AutoCloseable {
        public void close() throws IOException { files.close(); }
    }

    private static Parsed parse(Path file, String source) throws IOException {
        return parse(file, source, file.getParent());
    }

    private static Parsed parse(Path file, String source, Path classpath) throws IOException {
        JavaCompiler compiler = ToolProvider.getSystemJavaCompiler();
        if (compiler == null) throw new IOException("Установите JDK, а не только JRE.");
        DiagnosticCollector<JavaFileObject> errors = new DiagnosticCollector<>();
        StandardJavaFileManager manager = compiler.getStandardFileManager(
                errors, Locale.ROOT, StandardCharsets.UTF_8);
        try {
            JavaFileObject input = new SimpleJavaFileObject(file.toUri(), JavaFileObject.Kind.SOURCE) {
                @Override public CharSequence getCharContent(boolean ignore) { return source; }
            };
            JavacTask task = (JavacTask) compiler.getTask(null, manager, errors,
                    List.of("-proc:none", "-implicit:none", "-classpath", classpath.toString()),
                    null, List.of(input));
            CompilationUnitTree unit = task.parse().iterator().next();
            task.analyze();
            for (Diagnostic<?> error : errors.getDiagnostics()) {
                if (error.getKind() == Diagnostic.Kind.ERROR)
                    throw new IOException("Строка " + error.getLineNumber() + ": " + error.getMessage(Locale.ROOT));
            }
            return new Parsed(unit, Trees.instance(task), manager);
        } catch (IOException | RuntimeException e) {
            manager.close();
            throw e;
        }
    }

    // Генерируем новые имена: v0, v1, v2 ... Пропускаем уже занятые.
    private static final class NameGenerator {
        private final Set<String> occupied;
        private int counter;
        NameGenerator(Set<String> occupied) { this.occupied = occupied; }
        String next() {
            String name;
            do { name = "v" + Integer.toString(counter++, 36); }
            while (!occupied.add(name));
            return name;
        }
    }

    // TreePathScanner проходит по синтаксическому дереву программы.
    // Element обозначает конкретную переменную, класс или метод, а не просто текст.
    private static final class Rewrite extends TreePathScanner<Void, Void> {
        private final Parsed parsed;
        private final List<Token> tokens;
        private final SourcePositions positions;
        private final NameGenerator generator;
        private final Map<Element, String> names = new LinkedHashMap<>();
        private final Map<Integer, Element> references = new HashMap<>();
        private final Map<Integer, String> replacements = new HashMap<>();
        private Element primary;

        Rewrite(Parsed parsed, List<Token> tokens, Set<String> occupied) {
            this.parsed = parsed;
            this.tokens = tokens;
            positions = parsed.trees().getSourcePositions();
            generator = new NameGenerator(occupied);
        }

        String prepare(String oldClass) throws IOException {
            // Находим главный класс по имени исходного файла.
            for (Tree tree : parsed.unit().getTypeDecls()) {
                if (tree instanceof ClassTree type && type.getSimpleName().contentEquals(oldClass)) {
                    // Record, enum и interface сохраняют исходное имя.
                    if (type.getKind() == Tree.Kind.CLASS) {
                        primary = parsed.trees().getElement(TreePath.getPath(parsed.unit(), type));
                        names.put(primary, generator.next());
                    }
                    break;
                }
            }
            scan(parsed.unit(), null);
            // После обхода дерева заменяем объявления и обращения к ним одинаково.
            for (var entry : references.entrySet()) {
                String name = names.get(entry.getValue());
                if (name != null) replacements.put(entry.getKey(), name);
            }
            return primary == null ? oldClass : names.get(primary);
        }

        private long start(Tree tree) { return positions.getStartPosition(parsed.unit(), tree); }
        private long end(Tree tree) { return positions.getEndPosition(parsed.unit(), tree); }
        private Element symbol() { return parsed.trees().getElement(getCurrentPath()); }

        // Находим последний токен с нужным именем на заданном участке кода.
        private Token find(String name, long from, long to) {
            Token found = null;
            for (Token token : tokens) {
                if (token.from() >= to) break;
                if (!token.comment() && token.from() >= from && token.to() <= to
                        && token.text().equals(name)) found = token;
            }
            return found;
        }

        private void mark(Token token, Element element) {
            if (token != null && element != null) references.put(token.from(), element);
        }

        private void rename(Token token, Element element) {
            if (token == null || element == null) return;
            names.computeIfAbsent(element, key -> generator.next());
            mark(token, element);
        }

        @Override public Void visitClass(ClassTree tree, Void unused) {
            Element element = symbol();
            if (primary != null && primary.equals(element)) {
                // Имя класса находится сразу после слова class.
                boolean afterClass = false;
                for (Token token : tokens) {
                    if (token.from() < start(tree) || token.comment()) continue;
                    if (token.from() >= end(tree)) break;
                    if (afterClass && token.text().contentEquals(tree.getSimpleName())) {
                        mark(token, element);
                        break;
                    }
                    afterClass = token.text().equals("class");
                }
            }
            return super.visitClass(tree, unused);
        }

        @Override public Void visitVariable(VariableTree tree, Void unused) {
            Element item = symbol();
            if (item != null && end(tree) >= 0) {
                ElementKind kind = item.getKind();
                Element owner = item.getEnclosingElement();
                // Локальные переменные, обычные параметры и private-поля.
                // Не трогаем публичные поля и компоненты record.
                boolean local = kind == ElementKind.LOCAL_VARIABLE
                        || kind == ElementKind.EXCEPTION_PARAMETER
                        || kind == ElementKind.RESOURCE_VARIABLE
                        || kind == ElementKind.BINDING_VARIABLE;
                boolean parameter = kind == ElementKind.PARAMETER
                        && (owner.getKind() != ElementKind.CONSTRUCTOR
                        || owner.getEnclosingElement().getKind() != ElementKind.RECORD);
                boolean field = kind == ElementKind.FIELD
                        && item.getModifiers().contains(Modifier.PRIVATE)
                        && owner.getKind() == ElementKind.CLASS;
                if (local || parameter || field) {
                    long stop = tree.getInitializer() == null ? end(tree) : start(tree.getInitializer());
                    rename(find(tree.getName().toString(), start(tree), stop), item);
                }
            }
            return super.visitVariable(tree, unused);
        }

        @Override public Void visitMethod(MethodTree tree, Void unused) {
            Element item = symbol();
            if (item != null && end(tree) >= 0) {
                boolean constructor = item.getKind() == ElementKind.CONSTRUCTOR;
                Element owner = item.getEnclosingElement();
                String name = constructor ? owner.getSimpleName().toString() : tree.getName().toString();
                long stop = tree.getBody() == null ? end(tree) : start(tree.getBody());
                // Имя метода (или конструктора) расположено перед открывающей скобкой.
                Token declaration = null;
                int depth = 0;
                for (int i = 0; i + 1 < tokens.size(); i++) {
                    Token current = tokens.get(i);
                    if (current.from() < start(tree) || current.comment()) continue;
                    if (current.from() >= stop) break;
                    int j = i + 1;
                    while (j < tokens.size() && tokens.get(j).comment()) j++;
                    if (j < tokens.size() && depth == 0 && current.text().equals(name)
                            && tokens.get(j).text().equals("(")) declaration = current;
                    if (current.text().equals("(")) depth++;
                    if (current.text().equals(")")) depth--;
                }
                // Конструктор обязан иметь то же имя, что и класс.
                if (constructor && owner.equals(primary)) mark(declaration, owner);
                // Public/protected методы, включая main, оставляем неизменными.
                else if (!constructor && item.getModifiers().contains(Modifier.PRIVATE)
                        && !name.equals("main") && owner.getKind() == ElementKind.CLASS)
                    rename(declaration, item);
            }
            return super.visitMethod(tree, unused);
        }

        @Override public Void visitIdentifier(IdentifierTree tree, Void unused) {
            mark(find(tree.getName().toString(), start(tree), end(tree)), symbol());
            return super.visitIdentifier(tree, unused);
        }

        @Override public Void visitMemberSelect(MemberSelectTree tree, Void unused) {
            // Например, this.value: меняем именно имя поля, а не this.
            mark(find(tree.getIdentifier().toString(), end(tree.getExpression()), end(tree)), symbol());
            return super.visitMemberSelect(tree, unused);
        }

        @Override public Void visitMemberReference(MemberReferenceTree tree, Void unused) {
            mark(find(tree.getName().toString(), end(tree.getQualifierExpression()), end(tree)), symbol());
            return super.visitMemberReference(tree, unused);
        }
    }

    // Удаляем комментарии и сжимаем промежутки между токенами до одного пробела.
    // Содержимое строк и символов сохраняется. Пробелы нужны, чтобы не склеить
    // разные слова или операторы, например int x и + +.
    private static String compact(List<Token> tokens, Map<Integer, String> replacements) {
        StringBuilder output = new StringBuilder();
        Token previous = null;
        for (Token token : tokens) {
            if (token.comment()) continue;
            if (previous != null && previous.to() < token.from()) {
                output.append(' ');
            }
            output.append(replacements.getOrDefault(token.from(), token.text()));
            previous = token;
        }
        return output.append(System.lineSeparator()).toString();
    }

    // Можно запустить и без графического интерфейса:
    // javac -encoding UTF-8 JavaObfuscator.java
    // java JavaObfuscator Example.java
    public static void main(String[] args) {
        if (args.length != 1) {
            System.out.println("Использование: java JavaObfuscator <файл.java>");
            return;
        }
        try {
            Result info = process(Path.of(args[0]));
            System.out.println("Создан файл: " + info.output());
            System.out.println("Размер: " + info.before() + " -> " + info.after() + " байт");
            System.out.println("Переименовано: " + info.renamed());
        } catch (IOException e) {
            System.err.println("Ошибка: " + e.getMessage());
        }
    }
}


