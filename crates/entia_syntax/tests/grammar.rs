//! SPEC.md §3 and the parser say the same. The grammar is read from the
//! `ebnf` block of the specification itself:
//! - every rule it uses is there, and every rule is used;
//! - for every source of the repository, the grammar takes the file exactly
//!   when the parser reports no syntax error;
//! - so it does for these sources with a word or two changed at random;
//! - every program written at random from the grammar parses, and formatting
//!   it changes only its layout.

use entia_diagnostics::Diagnostic;
use entia_syntax::format::format;
use entia_syntax::lexer::{Token, TokenKind, lex};
use entia_syntax::parse_source;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::rc::Rc;

#[derive(Debug, Clone)]
enum Part {
    /// A quoted word or sign.
    Word(String),
    /// `lowerName`, `Integer`, ... or another rule.
    Name(String),
    All(Vec<Part>),
    OneOf(Vec<Part>),
    Maybe(Box<Part>),
    Many(Box<Part>),
}

/// What the lexer gives (SPEC.md §2), and the end of a member.
const BUILT_IN: [&str; 9] = [
    "lowerName",
    "UpperName",
    "Integer",
    "Decimal",
    "String",
    "TextStart",
    "TextMiddle",
    "TextEnd",
    "NL",
];

type Rules = BTreeMap<String, Part>;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

// ---- the grammar in the specification ----------------------------------------

fn grammar() -> Rules {
    let spec = std::fs::read_to_string(root().join("SPEC.md")).expect("SPEC.md");
    let from = spec.find("```ebnf\n").expect("the grammar of §3") + 8;
    let text = &spec[from..from + spec[from..].find("```").expect("its end")];
    let mut words = words(text).into_iter().peekable();
    let mut rules = Rules::new();
    while let Some(name) = words.next() {
        assert_eq!(words.next().as_deref(), Some("="), "after `{name}`");
        let part = one_of(&mut words);
        assert_eq!(words.next().as_deref(), Some(";"), "the end of `{name}`");
        assert!(
            rules.insert(name.clone(), part).is_none(),
            "`{name}` is there twice"
        );
    }
    rules
}

fn words(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        let end = if let Some(comment) = rest.strip_prefix("(*") {
            rest = &comment[comment.find("*)").expect("the end of a comment") + 2..];
            continue;
        } else if c.is_whitespace() {
            rest = rest.trim_start();
            continue;
        } else if c == '"' {
            rest[1..].find('"').expect("a closing quote") + 2
        } else if c.is_alphabetic() {
            rest.find(|c: char| !c.is_alphanumeric() && c != '_')
                .unwrap_or(rest.len())
        } else {
            1
        };
        out.push(rest[..end].to_string());
        rest = &rest[end..];
    }
    out
}

type Words = std::iter::Peekable<std::vec::IntoIter<String>>;

fn one_of(words: &mut Words) -> Part {
    let mut choices = vec![all(words)];
    while words.next_if(|w| w == "|").is_some() {
        choices.push(all(words));
    }
    match choices.len() {
        1 => choices.remove(0),
        _ => Part::OneOf(choices),
    }
}

fn all(words: &mut Words) -> Part {
    let mut parts = Vec::new();
    while let Some(word) = words.next_if(|w| !["|", ")", "]", "}", ";"].contains(&w.as_str())) {
        let mut inside = |close: &str| {
            let part = one_of(words);
            assert_eq!(words.next().as_deref(), Some(close));
            part
        };
        parts.push(match word.as_str() {
            "(" => inside(")"),
            "[" => Part::Maybe(Box::new(inside("]"))),
            "{" => Part::Many(Box::new(inside("}"))),
            w => match w.strip_prefix('"') {
                Some(w) => Part::Word(w.trim_end_matches('"').to_string()),
                None => Part::Name(w.to_string()),
            },
        });
    }
    Part::All(parts)
}

fn names(part: &Part, out: &mut BTreeSet<String>) {
    match part {
        Part::Word(_) => {}
        Part::Name(name) => {
            out.insert(name.clone());
        }
        Part::All(parts) | Part::OneOf(parts) => parts.iter().for_each(|p| names(p, out)),
        Part::Maybe(p) | Part::Many(p) => names(p, out),
    }
}

#[test]
fn every_rule_is_there_and_used() {
    let rules = grammar();
    let mut used = BTreeSet::from(["file".to_string()]);
    rules.values().for_each(|part| names(part, &mut used));
    let there: BTreeSet<String> = rules.keys().cloned().collect();
    let used: BTreeSet<String> = used
        .into_iter()
        .filter(|name| !BUILT_IN.contains(&name.as_str()))
        .collect();
    assert_eq!(there, used);
}

// ---- which files the grammar takes -------------------------------------------

/// Every place a rule can end that starts at a token.
type Ends = Rc<BTreeSet<usize>>;

struct Reader<'g> {
    rules: &'g Rules,
    tokens: Vec<Token>,
    seen: RefCell<HashMap<(&'g str, usize), Ends>>,
}

impl<'g> Reader<'g> {
    fn takes(&self) -> bool {
        self.rule("file", 0).contains(&self.tokens.len())
    }

    fn rule(&self, name: &'g str, at: usize) -> Ends {
        if let Some(ends) = self.seen.borrow().get(&(name, at)) {
            return ends.clone();
        }
        let ends = Rc::new(self.ends(&self.rules[name], at));
        self.seen.borrow_mut().insert((name, at), ends.clone());
        ends
    }

    /// Where `part` may end when it starts at the token `at`.
    fn ends(&self, part: &'g Part, at: usize) -> BTreeSet<usize> {
        let token = self.tokens.get(at);
        let is = |kind: TokenKind| match token {
            Some(t) if t.kind == kind => BTreeSet::from([at + 1]),
            _ => BTreeSet::new(),
        };
        match part {
            Part::Word(word) => match token {
                Some(t) if t.text == *word => BTreeSet::from([at + 1]),
                _ => BTreeSet::new(),
            },
            Part::Name(name) => match name.as_str() {
                "lowerName" => is(TokenKind::LowerName),
                "UpperName" => is(TokenKind::UpperName),
                "Integer" => is(TokenKind::Integer),
                "Decimal" => is(TokenKind::Decimal),
                "String" => is(TokenKind::String),
                "TextStart" => is(TokenKind::TextStart),
                "TextMiddle" => is(TokenKind::TextMiddle),
                "TextEnd" => is(TokenKind::TextEnd),
                "NL" => self.member_ends(at),
                // They go on from what stands before them on their line.
                "args" | "index" if self.new_line(at) => BTreeSet::new(),
                rule => self.rule(rule, at).as_ref().clone(),
            },
            // The value of a `return` starts on its line.
            Part::All(parts)
                if matches!(parts.first(), Some(Part::Word(w)) if w == "return")
                    && self.new_line(at + 1) =>
            {
                self.ends(&parts[0], at)
            }
            Part::All(parts) => parts.iter().fold(BTreeSet::from([at]), |from, part| {
                from.into_iter()
                    .flat_map(|at| self.ends(part, at))
                    .collect()
            }),
            Part::OneOf(parts) => parts.iter().flat_map(|p| self.ends(p, at)).collect(),
            Part::Maybe(part) => {
                let mut ends = self.ends(part, at);
                ends.insert(at);
                ends
            }
            Part::Many(part) => {
                let mut ends = BTreeSet::from([at]);
                let mut next = vec![at];
                while let Some(at) = next.pop() {
                    for end in self.ends(part, at) {
                        if ends.insert(end) {
                            next.push(end);
                        }
                    }
                }
                ends
            }
        }
    }

    fn new_line(&self, at: usize) -> bool {
        let line = |i: usize| self.tokens[i].span.start.line;
        at > 0 && at < self.tokens.len() && line(at) > self.tokens[at - 1].span.end.line
    }

    /// The end of a member: a line break, a `}`, or a `,` with another
    /// member after it on the line.
    fn member_ends(&self, at: usize) -> BTreeSet<usize> {
        match self.tokens.get(at) {
            Some(t) if t.kind == TokenKind::RightBrace || self.new_line(at) => BTreeSet::from([at]),
            Some(t)
                if t.kind == TokenKind::Comma
                    && self.tokens.get(at + 1).is_some_and(|next| {
                        next.kind != TokenKind::RightBrace && !self.new_line(at + 1)
                    }) =>
            {
                BTreeSet::from([at + 1])
            }
            _ => BTreeSet::new(),
        }
    }
}

fn sources(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).expect("readable") {
        let path = entry.expect("entry").path();
        if path.is_dir() {
            sources(&path, out);
        } else if path.extension().is_some_and(|e| e == "entia") {
            out.push(path);
        }
    }
}

/// A form the parser takes only so that the checker can say what to write:
/// a case of an enumeration without its type (§7.53.5).
const TAKEN_TO_EXPLAIN: [&str; 1] = ["when-errors/src/missing.function.AuditOption.entia"];

/// Another one: an `effect` a program declares, without `intrinsic`
/// (§7.26.1), which the checker reports as `E0900`.
fn declares_an_effect(tokens: &[Token]) -> bool {
    (1..tokens.len().saturating_sub(1)).any(|i| {
        tokens[i - 1].text == "effect"
            && tokens[i].kind == TokenKind::UpperName
            && tokens[i + 1].text == "{"
            && (i < 2 || tokens[i - 2].text != "intrinsic")
    })
}

/// Where a `return` stands is a rule about the whole body, said in words
/// after the grammar.
fn about_returns(d: &Diagnostic) -> bool {
    d.message.starts_with("nothing can follow")
        || d.message
            .starts_with("expected `return expression` at the end")
        || d.message
            .starts_with("expected the end of the line: `return` in")
        || d.message.starts_with("expected a value after `return`")
}

/// Runs `test` with room for deep nesting: a rule in a rule is a call in a
/// call here.
fn with_room(test: fn()) {
    let big = std::thread::Builder::new().stack_size(256 << 20);
    let done = big.spawn(test).expect("a thread").join();
    if let Err(panic) = done {
        std::panic::resume_unwind(panic);
    }
}

#[test]
fn the_grammar_takes_what_the_parser_takes() {
    with_room(read_every_file);
}

fn read_every_file() {
    let rules = grammar();
    let mut files = Vec::new();
    for dir in ["conformance", "examples", "standard"] {
        sources(&root().join(dir), &mut files);
    }
    let mut wrong = Vec::new();
    let mut taken = 0;
    for path in files {
        let bytes = std::fs::read(&path).expect("readable");
        let name = path
            .file_name()
            .expect("a name")
            .to_string_lossy()
            .to_string();
        let Ok(text) = std::str::from_utf8(&bytes) else {
            continue;
        };
        if TAKEN_TO_EXPLAIN.iter().any(|f| path.ends_with(f)) {
            continue;
        }
        match compared(&rules, &name, text) {
            Compared::BothTake => taken += 1,
            Compared::Differ(why) => wrong.push(format!("{}: {why}", path.display())),
            Compared::NeitherTakes | Compared::Other => {}
        }
    }
    assert!(taken > 1000, "only {taken} files");
    assert!(wrong.is_empty(), "{}\n{}", wrong.len(), wrong.join("\n"));
}

enum Compared {
    BothTake,
    NeitherTakes,
    /// What one of them takes and the other does not.
    Differ(String),
    /// The parser reports something the grammar does not speak of.
    Other,
}

fn compared(rules: &Rules, name: &str, text: &str) -> Compared {
    let (tokens, lexical) = lex(name, text);
    // Lexical errors hide syntax errors (§3.4); a reserved form (`E0900`)
    // is not in the grammar yet; one declaration per file is a rule of §1.
    let parsed = parse_source(name, text.as_bytes());
    let other = |d: &Diagnostic| matches!(d.code, "E0900" | "E0212" | "E0287");
    if !lexical.is_empty() || parsed.diagnostics.iter().any(other) {
        return Compared::Other;
    }
    let syntax = parsed
        .diagnostics
        .iter()
        .find(|d| d.code == "E0100" && !about_returns(d));
    let tokens: Vec<Token> = tokens.into_iter().filter(|t| !trivia(t)).collect();
    if declares_an_effect(&tokens) {
        return Compared::Other;
    }
    let reader = Reader {
        rules,
        tokens,
        seen: RefCell::default(),
    };
    match (reader.takes(), syntax) {
        (true, None) => Compared::BothTake,
        (false, Some(_)) => Compared::NeitherTakes,
        (true, Some(d)) => Compared::Differ(format!("only the grammar takes it: {}", d.message)),
        // The parser stops at a statement after one that returns, and does
        // not read the rest of that line.
        (false, None) if parsed.diagnostics.iter().any(about_returns) => Compared::Other,
        (false, None) => Compared::Differ("only the parser takes it".to_string()),
    }
}

/// A number below `n` from a xorshift generator, so that a run can be
/// repeated.
fn below(state: &mut u64, n: usize) -> usize {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    (*state >> 16) as usize % n
}

#[test]
fn they_take_the_same_with_a_word_changed() {
    with_room(change_words);
}

/// How often each file is changed.
const CHANGED: usize = 3;

/// The text of `tokens` with one or two of them taken out, moved, repeated
/// or put in.
fn changed(tokens: &[Token], state: &mut u64) -> String {
    /// Put in at random places.
    const WORDS: [&str; 46] = [
        "none", "true", "[", "]", "(", ")", "{", "}", ",", ".", ":", ":=", "or", "and", "is",
        "Small", "total", "lambda", "=>", "return", "when", "if", "else", "for each", "let", "var",
        "where", "|>", "with", "not", "-", "1", "\n", "=", "to", "in", "defer", "repeat", "uses",
        "requires", "ensures", "implies", "\"a\"", "start", "<", "self",
    ];
    let mut parts: Vec<String> = tokens.iter().map(|t| t.text.to_string()).collect();
    for _ in 0..1 + below(state, 2) {
        let (i, j) = (below(state, parts.len()), below(state, parts.len()));
        match below(state, 4) {
            0 => drop(parts.remove(i)),
            1 => parts.swap(i, j),
            2 => parts.insert(i, format!(" {} ", parts[j])),
            _ => parts.insert(i, format!(" {} ", WORDS[below(state, WORDS.len())])),
        }
    }
    parts.concat()
}

fn change_words() {
    let rules = grammar();
    let mut files = Vec::new();
    for dir in ["conformance", "examples", "standard"] {
        sources(&root().join(dir), &mut files);
    }
    files.sort();
    let mut wrong = Vec::new();
    let mut taken = 0;
    for path in &files {
        if TAKEN_TO_EXPLAIN.iter().any(|f| path.ends_with(f)) {
            continue;
        }
        let Ok(text) = std::fs::read_to_string(path) else {
            continue;
        };
        let (tokens, _) = lex("T.entia", &text);
        if text.len() > 1200 || tokens.len() < 4 {
            continue;
        }
        // Each file has its own changes, whatever other files there are.
        let mut state = text.bytes().fold(88_172_645_463_325_252, |state: u64, b| {
            (state ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
        });
        for _ in 0..CHANGED {
            let changed = changed(&tokens, &mut state);
            match compared(&rules, "T.entia", &changed) {
                Compared::BothTake => taken += 1,
                Compared::Differ(why) => wrong.push(format!("{why}\n{changed}\n")),
                Compared::NeitherTakes | Compared::Other => {}
            }
        }
    }
    wrong.sort_by_key(String::len);
    let shown = wrong.iter().take(8).cloned().collect::<Vec<_>>().join("\n");
    assert!(taken > 500, "only {taken} are taken");
    assert!(wrong.is_empty(), "{}\n{shown}", wrong.len());
}

fn trivia(token: &Token) -> bool {
    matches!(
        token.kind,
        TokenKind::Whitespace | TokenKind::Comment | TokenKind::DocComment
    )
}

// ---- programs written from the grammar ---------------------------------------

struct Writer<'g> {
    rules: &'g Rules,
    /// The fewest rules inside one another that each rule needs.
    depth: BTreeMap<String, usize>,
    state: u64,
    out: String,
    /// The body being written gives a value.
    gives: bool,
}

impl Writer<'_> {
    fn below(&mut self, n: usize) -> usize {
        below(&mut self.state, n)
    }

    fn pick(&mut self, from: &[&str]) {
        let i = self.below(from.len());
        self.word(from[i]);
    }

    fn word(&mut self, word: &str) {
        self.out.push_str(word);
        self.out.push(' ');
    }

    fn write(&mut self, part: &Part, left: usize) {
        match part {
            Part::Word(word) => self.word(word),
            Part::Name(name) => match name.as_str() {
                // Words with a meaning in some places are names elsewhere
                // (§2.4).
                "lowerName" => self.pick(&["total", "line", "a1", "value", "to", "start", "each"]),
                "UpperName" => self.pick(&["Order", "Draft", "Int"]),
                "Integer" => self.pick(&["0", "1_000"]),
                "Decimal" => self.word("1.50"),
                "String" => self.word("\"+\""),
                "TextStart" => self.pick(&["\"{", "\"a {"]),
                "TextMiddle" => self.pick(&["}{", "} b {"]),
                "TextEnd" => self.word("}\""),
                "NL" => self.out.push('\n'),
                // It stays on its line, where a `,` ends a member.
                "text" => {
                    let from = self.out.len();
                    self.write(&self.rules["text"], left.saturating_sub(1));
                    let written = self.out.split_off(from).replace('\n', ",");
                    let mut pieces = written.split(',').peekable();
                    while let Some(piece) = pieces.next() {
                        self.out.push_str(piece);
                        if pieces
                            .peek()
                            .is_some_and(|next| !next.trim_start().starts_with('}'))
                        {
                            self.out.push(',');
                        }
                    }
                }
                rule => {
                    if let Some(gives) = match rule {
                        "function_decl" | "operator_decl" | "constructor_decl" => Some(true),
                        "command_decl" | "action_decl" | "deletion_decl" => Some(false),
                        _ => None,
                    } {
                        self.gives = gives;
                    }
                    self.write(&self.rules[rule].clone(), left.saturating_sub(1))
                }
            },
            Part::All(parts) => {
                let command = matches!(parts.first(), Some(Part::Word(w)) if w == "command");
                let returns = matches!(parts.first(), Some(Part::Word(w)) if w == "return");
                for part in parts {
                    match part {
                        // A command gives a value when it says its type; a
                        // `return` has a value exactly in a body that gives
                        // one.
                        Part::Maybe(ty) if command => {
                            self.gives = self.below(2) == 0;
                            if self.gives {
                                self.write(ty, left);
                            }
                        }
                        Part::Maybe(value) if returns => {
                            if self.gives {
                                self.write(value, left);
                            }
                        }
                        part => self.write(part, left),
                    }
                }
            }
            Part::OneOf(parts) => {
                let fits: Vec<&Part> = parts.iter().filter(|p| self.needs(p) <= left).collect();
                let part = match fits.len() {
                    0 => parts
                        .iter()
                        .min_by_key(|p| self.needs(p))
                        .expect("a choice"),
                    n => fits[self.below(n)],
                };
                self.write(part, left);
            }
            Part::Maybe(part) => {
                if self.needs(part) <= left && self.below(3) == 0 {
                    self.write(part, left);
                }
            }
            Part::Many(part) => {
                while self.needs(part) <= left && self.below(5) < 2 {
                    self.write(part, left);
                }
            }
        }
    }

    fn needs(&self, part: &Part) -> usize {
        needs(part, &self.depth)
    }
}

fn needs(part: &Part, depth: &BTreeMap<String, usize>) -> usize {
    match part {
        Part::Word(_) => 0,
        Part::Name(name) if BUILT_IN.contains(&name.as_str()) => 0,
        Part::Name(name) => depth.get(name).map_or(usize::MAX, |d| d.saturating_add(1)),
        Part::All(parts) => parts.iter().map(|p| needs(p, depth)).max().unwrap_or(0),
        Part::OneOf(parts) => parts.iter().map(|p| needs(p, depth)).min().unwrap_or(0),
        Part::Maybe(_) | Part::Many(_) => 0,
    }
}

#[test]
fn what_the_grammar_writes_parses() {
    with_room(write_and_parse);
}

fn write_and_parse() {
    let rules = grammar();
    let mut depth = BTreeMap::new();
    for _ in 0..rules.len() {
        for (name, part) in &rules {
            let d = needs(part, &depth);
            if d != usize::MAX {
                depth.insert(name.clone(), d);
            }
        }
    }
    assert_eq!(depth.len(), rules.len(), "a rule that never ends");
    let declarations = {
        let mut all = BTreeSet::new();
        names(&rules["declaration"], &mut all);
        // Its file is read by the deployables (§13).
        all.remove("deployable_decl");
        all.insert("import".to_string());
        all
    };
    let mut wrong = Vec::new();
    for (i, declaration) in declarations.iter().enumerate() {
        for seed in 0..200u64 {
            let mut writer = Writer {
                rules: &rules,
                depth: depth.clone(),
                state: (seed + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (i as u64 + 1),
                out: String::new(),
                gives: false,
            };
            let left = 6 + (seed as usize % 20);
            writer.write(&Part::Name(declaration.clone()), left);
            let parsed = parse_source("T.entia", writer.out.as_bytes());
            let error = parsed
                .diagnostics
                .iter()
                .find(|d| (d.code == "E0100" && !about_returns(d)) || d.code.starts_with("E00"));
            if let Some(d) = error {
                wrong.push((writer.out.len(), format!("{d:?}\n{}\n", writer.out)));
            } else if declaration != "import"
                && let Some(why) = changed_by_formatting(&writer.out)
            {
                wrong.push((writer.out.len(), format!("{why}\n{}\n", writer.out)));
            }
        }
    }
    wrong.sort();
    let shown: Vec<&str> = wrong.iter().take(6).map(|w| w.1.as_str()).collect();
    assert!(wrong.is_empty(), "{}\n{}", wrong.len(), shown.join("\n"));
}

/// What formatting `text`, which parses, changes that is not layout: the
/// result must have the same words and format to itself. The formatter puts
/// all `invariants` of a body in one block, sorts members of some bodies
/// and drops the `,` between lines (§8), so words are compared as a set.
fn changed_by_formatting(text: &str) -> Option<String> {
    let words = |text: &str| {
        let (tokens, _) = lex("T.entia", text);
        let mut words: Vec<String> = tokens
            .iter()
            .filter(|t| {
                !trivia(t)
                    && !matches!(
                        t.kind,
                        TokenKind::Comma | TokenKind::LeftBrace | TokenKind::RightBrace
                    )
                    && t.text != "invariants"
            })
            .map(|t| t.text.to_string())
            .collect();
        words.sort();
        words
    };
    let once = format(&parse_source("T.entia", text.as_bytes()).syntax());
    let again = parse_source("T.entia", once.as_bytes());
    let error = |d: &&Diagnostic| d.code == "E0100" && !about_returns(d);
    if let Some(d) = again.diagnostics.iter().find(error) {
        return Some(format!("its layout does not parse: {}\n{once}", d.message));
    }
    if words(text) != words(&once) {
        return Some(format!("its layout has other words\n{once}"));
    }
    (format(&again.syntax()) != once).then(|| format!("its layout is not the last\n{once}"))
}
