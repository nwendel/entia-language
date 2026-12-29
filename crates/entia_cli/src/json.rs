//! The JSON of a store's file (SPEC.md §7.28.6): read and written so that
//! what no command uses stays as it is written, the digits of a number and
//! the order of the members included. The reference has the same in
//! `proofs/Entia/Core/Data.lean` (`Data`) and `proofs/Entia/Json.lean`.

use std::cmp::Ordering;
use std::fmt::Write as _;

/// A JSON value. The members of an object are in the order written.
#[derive(Debug, Clone)]
pub enum Json {
    Null,
    Bool(bool),
    /// A whole number in the range of `Int`.
    Int(i64),
    /// Any other number, as it is written.
    Number(String),
    Text(String),
    List(Vec<Json>),
    Object(Vec<(String, Json)>),
}

/// How deep the lists and objects of a file may nest (SPEC.md §7.28.6).
pub const DEPTH: usize = 2000;

/// The two say the same: the order of an object's members does not matter.
impl PartialEq for Json {
    fn eq(&self, other: &Json) -> bool {
        match (self, other) {
            (Json::Null, Json::Null) => true,
            (Json::Bool(a), Json::Bool(b)) => a == b,
            (Json::Int(a), Json::Int(b)) => a == b,
            (Json::Number(a), Json::Number(b)) | (Json::Text(a), Json::Text(b)) => a == b,
            (Json::List(a), Json::List(b)) => a == b,
            (Json::Object(a), Json::Object(b)) => {
                a.len() == b.len() && a.iter().all(|(k, v)| other.get(k) == Some(v))
            }
            _ => false,
        }
    }
}

/// On one line, without blanks.
impl std::fmt::Display for Json {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut out = String::new();
        self.write(None, &mut out);
        f.write_str(&out)
    }
}

/// A text as JSON (SPEC.md §12.4).
pub fn quoted(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            c if c < ' ' => {
                let _ = write!(out, "\\u{:04x}", u32::from(c));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// `value` under `key`: in the place of what has it, or at the end.
fn set(members: &mut Vec<(String, Json)>, key: String, value: Json) {
    match members.iter_mut().find(|(k, _)| *k == key) {
        Some((_, old)) => *old = value,
        None => members.push((key, value)),
    }
}

impl Json {
    /// The member `name`, of an object that has it.
    pub fn get(&self, name: &str) -> Option<&Json> {
        let Json::Object(members) = self else {
            return None;
        };
        members.iter().find(|(k, _)| k == name).map(|(_, v)| v)
    }

    pub fn int(&self) -> Option<i64> {
        match self {
            Json::Int(n) => Some(*n),
            _ => None,
        }
    }

    pub fn text(&self) -> Option<&str> {
        match self {
            Json::Text(text) => Some(text),
            _ => None,
        }
    }

    /// The order of two identities (SPEC.md §7.33.4, §7.35.3): numbers by
    /// size, texts by their bytes, a value of several fields by its fields in
    /// order. What a file has that no program wrote comes after the numbers,
    /// by its JSON.
    pub fn order(&self, other: &Json) -> Ordering {
        match (self, other) {
            (Json::Int(a), Json::Int(b)) => a.cmp(b),
            (Json::Int(_), _) => Ordering::Less,
            (_, Json::Int(_)) => Ordering::Greater,
            (Json::Text(a), Json::Text(b)) => a.as_bytes().cmp(b.as_bytes()),
            (Json::Object(a), Json::Object(b)) => (a.iter().zip(b))
                .map(|((_, a), (_, b))| a.order(b))
                .find(|order| order.is_ne())
                .unwrap_or_else(|| a.len().cmp(&b.len())),
            _ => self.to_string().cmp(&other.to_string()),
        }
    }

    /// On several lines, two blanks further in for each level, as a file
    /// has it.
    pub fn pretty(&self) -> String {
        let mut out = String::new();
        self.write(Some(0), &mut out);
        out
    }

    /// Written after `out`; `indent` is the level, when it is on several
    /// lines.
    fn write(&self, indent: Option<usize>, out: &mut String) {
        let inner = indent.map(|n| n + 1);
        let line = |level: Option<usize>, out: &mut String| {
            if let Some(level) = level {
                out.push('\n');
                out.extend(std::iter::repeat_n("  ", level));
            }
        };
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Int(n) => out.push_str(&n.to_string()),
            Json::Number(written) => out.push_str(written),
            Json::Text(text) => out.push_str(&quoted(text)),
            Json::List(items) if items.is_empty() => out.push_str("[]"),
            Json::Object(members) if members.is_empty() => out.push_str("{}"),
            Json::List(items) => {
                out.push('[');
                for (k, item) in items.iter().enumerate() {
                    out.push_str(if k > 0 { "," } else { "" });
                    line(inner, out);
                    item.write(inner, out);
                }
                line(indent, out);
                out.push(']');
            }
            Json::Object(members) => {
                out.push('{');
                for (k, (name, value)) in members.iter().enumerate() {
                    out.push_str(if k > 0 { "," } else { "" });
                    line(inner, out);
                    out.push_str(&quoted(name));
                    out.push_str(if indent.is_some() { ": " } else { ":" });
                    value.write(inner, out);
                }
                line(indent, out);
                out.push('}');
            }
        }
    }

    /// Reads a text, or says where it is not JSON.
    pub fn parse(text: &[u8]) -> Result<Json, String> {
        Json::parse_inside(text, 0)
    }

    /// The same, of what will be inside `around` lists and objects.
    pub fn parse_inside(text: &[u8], around: usize) -> Result<Json, String> {
        let text = std::str::from_utf8(text).map_err(|_| "it is not UTF-8".to_string())?;
        let mut parser = Parser {
            rest: text.chars().peekable(),
            read: 0,
        };
        let value = parser.value(DEPTH - around)?;
        match parser.rest.peek() {
            None => Ok(value),
            Some(_) => Err(format!(
                "it goes on after the JSON at character {}",
                parser.read + 1
            )),
        }
    }
}

/// What is left to read, and how many characters were read.
struct Parser<'t> {
    rest: std::iter::Peekable<std::str::Chars<'t>>,
    read: usize,
}

impl Parser<'_> {
    fn next(&mut self) {
        self.rest.next();
        self.read += 1;
    }

    fn wrong<T>(&self) -> Result<T, String> {
        Err(format!(
            "it stops being JSON at character {}",
            self.read + 1
        ))
    }

    /// Whether `c` comes next; it is then read.
    fn takes(&mut self, c: char) -> bool {
        let found = self.rest.peek() == Some(&c);
        if found {
            self.next();
        }
        found
    }

    fn word(&mut self, word: &str) -> Result<(), String> {
        for c in word.chars() {
            if !self.takes(c) {
                return self.wrong();
            }
        }
        Ok(())
    }

    fn blanks(&mut self) {
        while let Some(' ' | '\n' | '\t' | '\r') = self.rest.peek() {
            self.next();
        }
    }

    fn hex(&mut self) -> Result<u32, String> {
        let mut n = 0;
        for _ in 0..4 {
            let Some(digit) = self.rest.peek().and_then(|c| c.to_digit(16)) else {
                return self.wrong();
            };
            n = n * 16 + digit;
            self.next();
        }
        Ok(n)
    }

    /// A text, after its first `"`.
    fn text(&mut self) -> Result<String, String> {
        let mut out = String::new();
        loop {
            let c = match self.rest.peek() {
                Some(&c) if c >= ' ' => c,
                _ => return self.wrong(),
            };
            self.next();
            if c == '"' {
                return Ok(out);
            }
            if c != '\\' {
                out.push(c);
                continue;
            }
            let Some(&c) = self.rest.peek() else {
                return self.wrong();
            };
            self.next();
            out.push(match c {
                '"' | '\\' | '/' => c,
                'b' => '\u{8}',
                'f' => '\u{c}',
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                'u' => {
                    let mut n = self.hex()?;
                    if (0xD800..0xDC00).contains(&n) {
                        self.word("\\u")?;
                        let low = self.hex()?;
                        if !(0xDC00..0xE000).contains(&low) {
                            return self.wrong();
                        }
                        n = 0x10000 + (n - 0xD800) * 1024 + (low - 0xDC00);
                    }
                    match char::from_u32(n) {
                        Some(c) => c,
                        None => return self.wrong(),
                    }
                }
                _ => return self.wrong(),
            });
        }
    }

    /// One digit or more, put after `out`.
    fn digits(&mut self, out: &mut String) -> Result<(), String> {
        let before = out.len();
        while let Some(c) = self.rest.next_if(char::is_ascii_digit) {
            self.read += 1;
            out.push(c);
        }
        if out.len() == before {
            return self.wrong();
        }
        Ok(())
    }

    fn number(&mut self) -> Result<Json, String> {
        let mut out = String::new();
        if self.takes('-') {
            out.push('-');
        }
        let start = out.len();
        self.digits(&mut out)?;
        if out.len() > start + 1 && out[start..].starts_with('0') {
            return self.wrong();
        }
        let whole = out.len();
        if self.takes('.') {
            out.push('.');
            self.digits(&mut out)?;
        }
        if let Some(e) = self.rest.next_if(|c| matches!(c, 'e' | 'E')) {
            self.read += 1;
            out.push(e);
            if let Some(sign) = self.rest.next_if(|c| matches!(c, '+' | '-')) {
                self.read += 1;
                out.push(sign);
            }
            self.digits(&mut out)?;
        }
        Ok(match out.parse() {
            Ok(n) if out.len() == whole && out != "-0" => Json::Int(n),
            _ => Json::Number(out),
        })
    }

    /// A value, with the blanks around it; `depth` is how many lists and
    /// objects it may still open.
    fn value(&mut self, depth: usize) -> Result<Json, String> {
        self.blanks();
        let value = match self.rest.peek() {
            Some('{' | '[') if depth == 0 => {
                return Err(format!(
                    "it nests deeper than {DEPTH} levels at character {}",
                    self.read + 1
                ));
            }
            Some('{') => {
                self.next();
                self.blanks();
                let mut members = Vec::new();
                let mut more = !self.takes('}');
                while more {
                    self.blanks();
                    self.word("\"")?;
                    let key = self.text()?;
                    self.blanks();
                    self.word(":")?;
                    // A repeated one is as it is last.
                    set(&mut members, key, self.value(depth - 1)?);
                    more = self.takes(',');
                    if !more {
                        self.word("}")?;
                    }
                }
                Json::Object(members)
            }
            Some('[') => {
                self.next();
                self.blanks();
                let mut items = Vec::new();
                let mut more = !self.takes(']');
                while more {
                    items.push(self.value(depth - 1)?);
                    more = self.takes(',');
                    if !more {
                        self.word("]")?;
                    }
                }
                Json::List(items)
            }
            Some('"') => {
                self.next();
                Json::Text(self.text()?)
            }
            Some('t') => self.word("true").map(|()| Json::Bool(true))?,
            Some('f') => self.word("false").map(|()| Json::Bool(false))?,
            Some('n') => self.word("null").map(|()| Json::Null)?,
            Some(_) => self.number()?,
            None => return self.wrong(),
        };
        self.blanks();
        Ok(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn again(text: &str) -> Option<String> {
        Json::parse(text.as_bytes()).ok().map(|j| j.to_string())
    }

    #[test]
    fn what_is_read_is_written_as_it_was() {
        for text in [
            "[1,-2,1.50,1e+3,1E400,-0,9223372036854775808,-9223372036854775808]",
            "{\"b\":[],\"a\":{},\"\\u0008\\u000c\\n\\\"\":null}",
        ] {
            assert_eq!(again(text).as_deref(), Some(text));
        }
        assert_eq!(
            again(" {\"b\":[1 ], \"a\":\"x\\u0041\\/\\ud83d\\ude00\",\"b\":[true , false]}"),
            Some("{\"b\":[true,false],\"a\":\"xA/😀\"}".to_string())
        );
        let pretty = Json::parse(b"{\"a\":[1,{}],\"b\":[]}").unwrap().pretty();
        assert_eq!(
            pretty,
            "{\n  \"a\": [\n    1,\n    {}\n  ],\n  \"b\": []\n}"
        );
    }

    #[test]
    fn what_is_not_json_is_refused_where_it_stops() {
        for (text, at) in [
            ("", 1),
            ("{", 2),
            ("[1,]", 4),
            ("01", 3),
            ("1.", 3),
            ("-", 2),
            ("nul", 4),
            ("\u{feff}{}", 1),
            ("{\"a\" 1}", 6),
            ("\"\\ud800\"", 8),
            ("\"\n\"", 2),
        ] {
            let error = Json::parse(text.as_bytes()).unwrap_err();
            assert_eq!(error, format!("it stops being JSON at character {at}"));
        }
        let error = Json::parse(b"[1] 2").unwrap_err();
        assert_eq!(error, "it goes on after the JSON at character 5");
        assert_eq!(Json::parse(b"\"\xff\"").unwrap_err(), "it is not UTF-8");
        let nested = |n: usize| "[".repeat(n) + &"]".repeat(n);
        assert!(Json::parse(nested(DEPTH).as_bytes()).is_ok());
        assert!(Json::parse(nested(DEPTH + 1).as_bytes()).is_err());
    }
}
