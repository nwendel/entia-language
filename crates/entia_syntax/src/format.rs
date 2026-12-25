//! Canonical formatter (SPEC.md §8). Works on the lossless tree of a file
//! without lexical or syntax diagnostics; comments are kept (§8.3).

use crate::syntax_kind::{SyntaxElement, SyntaxKind, SyntaxNode, SyntaxToken};

const INDENT: &str = "    ";

/// The widest a line may be before its first parameter or argument list is
/// laid out one item per line (SPEC.md §8.2). Indentation counts; comments
/// after a line do not.
const WIDTH: usize = 100;

/// Formats a file. The caller guarantees the tree has no lexical or syntax
/// errors.
pub fn format(root: &SyntaxNode) -> String {
    let mut out = Writer::default();
    let mut leading = Vec::new();
    let mut after_decl = false;
    let mut newline_seen = true;
    let mut trailing: Option<String> = None;
    let mut rest = Vec::new();
    let imports: Vec<SyntaxNode> = root
        .children()
        .filter(|n| n.kind() == SyntaxKind::ImportDecl)
        .collect();
    let mut imports_written = false;
    for element in root.children_with_tokens() {
        match element {
            SyntaxElement::Node(node) if node.kind() == SyntaxKind::ImportDecl => {
                // All `import` lines are written once, merged per folder and
                // sorted (SPEC.md §8.2); their comments go before them.
                leading.extend(comments_in(&node));
                if !imports_written {
                    for comment in leading.drain(..) {
                        out.line(0, comment);
                    }
                    write_imports(&mut out, &imports);
                    imports_written = true;
                }
            }
            SyntaxElement::Node(node) => {
                if imports_written && !out.lines.is_empty() {
                    out.blank();
                }
                for comment in leading.drain(..) {
                    out.line(0, comment);
                }
                if node.kind() == SyntaxKind::ConstantDecl {
                    // A constant is one line, its `Name { }` and `with { }`
                    // written open as in a function (SPEC.md §7.42.1).
                    let tokens = significant_with_comments(&node);
                    for (depth, line) in literal_lines(&tokens, 0, 0) {
                        out.line(depth, line);
                    }
                } else if node
                    .children_with_tokens()
                    .any(|e| e.kind() == SyntaxKind::LeftBrace)
                {
                    block(&mut out, &node, 0, "", None);
                } else {
                    // A `delete` action has no body: one line (SPEC.md §8.2).
                    for comment in comments_in(&node) {
                        out.line(0, comment);
                    }
                    let tokens = significant(&SyntaxElement::Node(node.clone()));
                    write_wrapped(&mut out, &tokens, 0, "");
                }
                after_decl = true;
                newline_seen = false;
            }
            SyntaxElement::Token(token) => {
                if token.kind() == SyntaxKind::Whitespace && token.text().contains('\n') {
                    newline_seen = true;
                } else if token.kind().is_comment() {
                    let text = comment_text(&token);
                    if !after_decl {
                        leading.push(text);
                    } else if !newline_seen && trailing.is_none() {
                        trailing = Some(text);
                    } else {
                        rest.push(text);
                    }
                }
            }
        }
    }
    if let Some(comment) = trailing {
        out.append_to_last(&comment);
    }
    for comment in leading.into_iter().chain(rest) {
        out.line(0, comment);
    }
    out.finish()
}

#[derive(Default)]
struct Writer {
    lines: Vec<String>,
}

impl Writer {
    fn line(&mut self, indent: usize, text: impl AsRef<str>) {
        self.lines
            .push(format!("{}{}", INDENT.repeat(indent), text.as_ref()));
    }

    fn blank(&mut self) {
        self.lines.push(String::new());
    }

    fn append_to_last(&mut self, comment: &str) {
        if let Some(last) = self.lines.last_mut() {
            last.push(' ');
            last.push_str(comment);
        }
    }

    fn finish(self) -> String {
        let mut text = self.lines.join("\n");
        text.push('\n');
        text
    }
}

/// The `import` lines of a file: one block per folder, also for a single
/// entry; folders and entries sorted, each entry once (SPEC.md §8.2).
fn write_imports(out: &mut Writer, imports: &[SyntaxNode]) {
    use std::collections::{BTreeMap, BTreeSet};
    let mut groups: BTreeMap<String, BTreeSet<(usize, String, String)>> = BTreeMap::new();
    for node in imports {
        let folder: Vec<String> = node
            .children_with_tokens()
            .filter_map(|e| e.into_token())
            .filter(|t| t.kind() == SyntaxKind::LowerName)
            .map(|t| t.text().to_string())
            .collect();
        let entry = groups.entry(folder.join(".")).or_default();
        for item in node
            .children()
            .filter(|n| n.kind() == SyntaxKind::ImportEntry)
        {
            let tokens: Vec<SyntaxToken> = item
                .children_with_tokens()
                .filter_map(|e| e.into_token())
                .filter(|t| !t.kind().is_trivia())
                .collect();
            let Some((concept, rest)) = tokens.split_first() else {
                continue;
            };
            let Some((name, params)) = rest.split_first() else {
                continue;
            };
            let params: Vec<&str> = params
                .iter()
                .filter(|t| {
                    t.kind() == SyntaxKind::UpperName
                        || (t.kind() == SyntaxKind::Keyword && t.text() == "function")
                })
                .map(|t| t.text())
                .collect();
            // `constant Int.zero` (SPEC.md §7.42.4).
            let text = if concept.text() == "constant" {
                let joined: String = rest.iter().map(|t| t.text()).collect();
                entry.insert((
                    concept_rank(concept.text()),
                    joined.clone(),
                    format!("constant {joined}"),
                ));
                continue;
            } else if rest.len() > 1 {
                format!("{} {}({})", concept.text(), name.text(), params.join(", "))
            } else {
                format!("{} {}", concept.text(), name.text())
            };
            entry.insert((concept_rank(concept.text()), name.text().to_string(), text));
        }
    }
    let mut first = true;
    for (folder, entries) in groups {
        if entries.is_empty() {
            continue;
        }
        if !first {
            out.blank();
        }
        first = false;
        out.line(0, format!("import {folder} {{"));
        for (_, _, text) in entries {
            out.line(1, text);
        }
        out.line(0, "}");
    }
}

/// The order of the concepts in an `import` block: the types, from the most
/// general, then functions and operators.
fn concept_rank(concept: &str) -> usize {
    [
        "type",
        "value",
        "shape",
        "state",
        "entity",
        "aggregate",
        "function",
        "operator",
        "constant",
        "effect",
    ]
    .iter()
    .position(|c| *c == concept)
    .unwrap_or(usize::MAX)
}

fn comment_text(token: &SyntaxToken) -> String {
    token.text().trim_end().to_string()
}

/// All comments inside a node, in order.
fn comments_in(node: &SyntaxNode) -> Vec<String> {
    node.descendants_with_tokens()
        .filter_map(|e| e.into_token())
        .filter(|t| t.kind().is_comment())
        .map(|t| comment_text(&t))
        .collect()
}

fn element_comments(element: &SyntaxElement) -> Vec<String> {
    match element {
        SyntaxElement::Node(node) => comments_in(node),
        SyntaxElement::Token(token) if token.kind().is_comment() => vec![comment_text(token)],
        SyntaxElement::Token(_) => Vec::new(),
    }
}

/// A significant token to write: from the tree, or a `,` the formatter adds
/// to mark the end of a member (never written at a line end, SPEC.md §3).
#[derive(Clone)]
struct Tok {
    kind: SyntaxKind,
    text: String,
    /// A binary operator of an expression (SPEC.md §7.17.3): spaced on
    /// both sides, also when it is `<` or `>`.
    operator: bool,
    /// The `-` of a negation: no space after it.
    negation: bool,
    /// The `(` of a parameter or argument list, or the `[` of a list: one
    /// item per line when the line is too wide (SPEC.md §8.2).
    list: bool,
    /// A `(` that does not group an expression: no space before it after a
    /// name. A grouping `(` after a name follows a marker word used as a
    /// keyword (`if (a) = b`, `a else (b)`) and keeps its space.
    call: bool,
    /// A comment that starts its own line (not after code on its line).
    own_line: bool,
    /// The `,` that ends a member between `{ }`: a line break when the
    /// members are written open. Any other `,` (the parameters of a
    /// lambda, the arguments of a type) stays in its line.
    ends_member: bool,
}

impl Tok {
    fn end_of_member() -> Tok {
        Tok {
            ends_member: true,
            ..Tok::plain(SyntaxKind::Comma, ",")
        }
    }

    fn plain(kind: SyntaxKind, text: &str) -> Tok {
        Tok {
            kind,
            text: text.to_string(),
            operator: false,
            negation: false,
            list: false,
            call: false,
            own_line: false,
            ends_member: false,
        }
    }
}

/// Significant tokens of a node or token, in order. A member inside a `{ }`
/// gets a `,` after it, to mark where it ends; that `,` is never written at
/// the end of a line (SPEC.md §3, §8.1).
fn significant(element: &SyntaxElement) -> Vec<Tok> {
    let mut out = Vec::new();
    push_tokens(element, false, &mut out);
    out
}

/// An expression as it is written on one line.
pub(crate) fn on_one_line(expression: &SyntaxNode) -> String {
    let mut tokens = significant(&SyntaxElement::Node(expression.clone()));
    // Nothing ends a member before a `}`.
    let ends = |i: usize| {
        tokens
            .get(i + 1)
            .is_some_and(|t| t.kind == SyntaxKind::RightBrace)
    };
    let last: Vec<bool> = (0..tokens.len())
        .map(|i| tokens[i].ends_member && ends(i))
        .collect();
    let mut last = last.into_iter();
    tokens.retain(|_| !last.next().expect("one for each"));
    join(&tokens)
}

fn push_tokens(element: &SyntaxElement, comments: bool, out: &mut Vec<Tok>) {
    match element {
        // A text stays on its line (SPEC.md §7.30.1).
        SyntaxElement::Node(node) if node.kind() == SyntaxKind::TextExpr => {
            let mut text = String::new();
            for part in node.children_with_tokens() {
                match part {
                    SyntaxElement::Node(value) => text.push_str(&on_one_line(&value)),
                    SyntaxElement::Token(piece) if !piece.kind().is_trivia() => {
                        text.push_str(piece.text());
                    }
                    SyntaxElement::Token(_) => {}
                }
            }
            out.push(Tok::plain(SyntaxKind::String, &text));
        }
        SyntaxElement::Node(node) => {
            let children: Vec<SyntaxElement> = node.children_with_tokens().collect();
            let mut inside = false;
            for (i, child) in children.iter().enumerate() {
                match child.kind() {
                    SyntaxKind::LeftBrace => inside = true,
                    SyntaxKind::RightBrace => inside = false,
                    SyntaxKind::Comma if inside => {
                        out.push(Tok::end_of_member());
                        continue;
                    }
                    _ => {}
                }
                push_tokens(child, comments, out);
                if !inside || child.as_node().is_none() {
                    continue;
                }
                let next = children[i + 1..]
                    .iter()
                    .find(|e| !e.kind().is_trivia())
                    .map(|e| e.kind());
                match out.last_mut() {
                    // The `,` is part of some members.
                    Some(last) if last.kind == SyntaxKind::Comma => last.ends_member = true,
                    _ if next != Some(SyntaxKind::Comma) => out.push(Tok::end_of_member()),
                    _ => {}
                }
            }
        }
        SyntaxElement::Token(token) if comments && token.kind().is_comment() => {
            let mut comment = Tok::plain(SyntaxKind::Comment, &comment_text(token));
            comment.own_line = starts_line(token);
            out.push(comment);
        }
        SyntaxElement::Token(token) if !token.kind().is_trivia() => {
            // The trailing `,` of a list is dropped (SPEC.md §3.2.1).
            if matches!(
                token.kind(),
                SyntaxKind::RightParen | SyntaxKind::RightBracket
            ) && let Some(last) = out.iter().rposition(|t| t.kind != SyntaxKind::Comment)
                && out[last].kind == SyntaxKind::Comma
            {
                out.remove(last);
            }
            out.push(tok(token));
        }
        SyntaxElement::Token(_) => {}
    }
}

fn tok(token: &SyntaxToken) -> Tok {
    let parent = token.parent().map(|n| n.kind());
    Tok {
        // The word of `function(Item): Bool` is spaced as a name is: no
        // space before its `(` (SPEC.md §7.39.1).
        kind: match token.kind() {
            SyntaxKind::Keyword if parent == Some(SyntaxKind::Type) => SyntaxKind::LowerName,
            kind => kind,
        },
        text: token.text().to_string(),
        operator: parent == Some(SyntaxKind::BinaryExpr)
            || matches!(token.kind(), SyntaxKind::PipeArrow | SyntaxKind::FatArrow),
        negation: parent == Some(SyntaxKind::UnaryExpr) && token.kind() == SyntaxKind::Minus,
        list: token.kind() == SyntaxKind::LeftBracket
            && matches!(parent, Some(SyntaxKind::ListExpr))
            || token.kind() == SyntaxKind::LeftParen
                && matches!(
                    parent,
                    Some(
                        SyntaxKind::ParamList
                            | SyntaxKind::CallExpr
                            | SyntaxKind::OperationCallExpr
                    )
                ),
        call: token.kind() == SyntaxKind::LeftParen
            && !matches!(parent, Some(SyntaxKind::GroupExpr)),
        own_line: false,
        ends_member: false,
    }
}

/// Significant tokens of a node, as [`significant`], with its comments in
/// their places: [`literal_lines`] keeps a comment where it is when it
/// stands between lines, and moves it before the construct otherwise
/// (SPEC.md §8.3).
fn significant_with_comments(node: &SyntaxNode) -> Vec<Tok> {
    let mut out = Vec::new();
    push_tokens(&SyntaxElement::Node(node.clone()), true, &mut out);
    out
}

/// Whether only whitespace stands between the start of `token`'s line and
/// `token`.
fn starts_line(token: &SyntaxToken) -> bool {
    let mut previous = token.prev_token();
    while let Some(t) = previous {
        if t.kind() == SyntaxKind::Whitespace {
            if t.text().contains('\n') {
                return true;
            }
        } else {
            return false;
        }
        previous = t.prev_token();
    }
    true
}

fn ends_with_comma(tokens: &[Tok]) -> bool {
    tokens.last().is_some_and(|t| t.kind == SyntaxKind::Comma)
}

/// Joins tokens on one line with the spacing rules of SPEC.md §8.2.
fn join(tokens: &[Tok]) -> String {
    use SyntaxKind::{
        Colon, ColonEquals, Comma, Dot, LeftAngle, LeftBrace, LeftBracket, LeftParen, LowerName,
        RightAngle, RightBrace, RightBracket, RightParen, UpperName,
    };
    let mut out = String::new();
    let mut previous: Option<SyntaxKind> = None;
    let mut after_operator = false;
    let mut after_negation = false;
    for token in tokens {
        let kind = token.kind;
        let space = match previous {
            None => false,
            Some(_) if after_negation => false,
            Some(_) if after_operator || token.operator => true,
            Some(LeftParen | LeftAngle | LeftBracket | Dot) => false,
            Some(LeftBrace) if kind == RightBrace => false,
            // `1 .name`: without the space it is one, broken, number.
            Some(SyntaxKind::Integer) if kind == Dot => true,
            Some(LowerName | UpperName) if kind == LeftParen && token.call => false,
            // `operator "+"(a: Money, b: Money)` (SPEC.md §7.20.2).
            Some(SyntaxKind::String) if kind == LeftParen => false,
            // `function pick<Item: Type>(...)` (SPEC.md §7.22.1).
            Some(RightAngle) if kind == LeftParen => false,
            Some(Comma | ColonEquals | SyntaxKind::Keyword) if kind == LeftBracket => true,
            // A list after a marker word used as a keyword (`if [a] = b`);
            // the `[` of `lines[key]` is no list (SPEC.md §8.2).
            Some(LowerName | UpperName) if kind == LeftBracket && token.list => true,
            Some(_) => !matches!(
                kind,
                Comma
                    | Colon
                    | RightParen
                    | LeftAngle
                    | RightAngle
                    | LeftBracket
                    | RightBracket
                    | Dot
            ),
        };
        if space {
            out.push(' ');
        }
        out.push_str(&token.text);
        previous = Some(kind);
        after_operator = token.operator;
        after_negation = token.negation;
    }
    out
}

/// Lays out the tokens of one line at `indent` (SPEC.md §8.2): on one line
/// when it fits in [`WIDTH`]. Otherwise the first parameter or argument
/// list, outside any brackets, that makes the line too wide (the line fits
/// once its items are taken out) is written one item per line, one level
/// deeper, with `)` starting the line after the last item; each item is laid
/// out the same way. A line that is too wide for another reason (a long
/// expression) stays as it is. `lead` is the width of text the caller
/// writes before the first line. Each line comes with its depth below
/// `indent`.
fn wrap(tokens: &[Tok], indent: usize, lead: usize) -> Vec<(usize, String)> {
    let line = join(tokens);
    let fits = |text: &str| indent * INDENT.len() + lead + text.chars().count() <= WIDTH;
    if fits(&line) {
        return vec![(0, line)];
    }
    // A chain that is too wide has each `|>` start a line of its own, one
    // level deeper (SPEC.md §8.2).
    // Not where the chain is an operand: then the line is not one chain.
    let pipes: Vec<usize> = top_pipes(tokens).into_iter().filter(|&p| p > 0).collect();
    let chain = !pipes.is_empty() && !top_operator(tokens);
    // A line that ends in a lambda, the last argument of a call, breaks
    // after the lambda's `=>`: its body goes on the next line, one level
    // deeper, followed by the `)` that close it (SPEC.md §8.2). A chain of
    // several steps is first cut by step.
    if !(chain && pipes.len() > 1)
        && let Some(arrow) = trailing_lambda(tokens)
        && fits(&join(&tokens[..=arrow]))
    {
        let mut lines = vec![(0, join(&tokens[..=arrow]))];
        lines.extend(
            wrap(&tokens[arrow + 1..], indent + 1, 0)
                .into_iter()
                .map(|(depth, text)| (depth + 1, text)),
        );
        return lines;
    }
    if chain {
        let mut lines = wrap(&tokens[..pipes[0]], indent, lead);
        for (k, &start) in pipes.iter().enumerate() {
            let end = pipes.get(k + 1).copied().unwrap_or(tokens.len());
            lines.extend(
                wrap(&tokens[start..end], indent + 1, 0)
                    .into_iter()
                    .map(|(depth, text)| (depth + 1, text)),
            );
        }
        return lines;
    }
    let breakable = top_lists(tokens).into_iter().find(|&(open, close)| {
        let mut without = tokens[..=open].to_vec();
        without.extend_from_slice(&tokens[close..]);
        fits(&join(&without))
    });
    let Some((open, close)) = breakable else {
        return vec![(0, line)];
    };
    let mut lines = vec![(0, join(&tokens[..=open]))];
    let items = list_items(&tokens[open + 1..close]);
    let count = items.len();
    for (i, mut item) in items.into_iter().enumerate() {
        if i + 1 < count {
            item.push(Tok::plain(SyntaxKind::Comma, ","));
        }
        lines.extend(
            wrap(&item, indent + 1, 0)
                .into_iter()
                .map(|(depth, text)| (depth + 1, text)),
        );
    }
    lines.push((0, join(&tokens[close..])));
    lines
}

/// The parameter and argument lists outside any brackets that have items
/// and close on this line: the positions of their `(` and `)`.
fn top_lists(tokens: &[Tok]) -> Vec<(usize, usize)> {
    let mut lists = Vec::new();
    let mut depth = 0usize;
    let mut candidate: Option<usize> = None;
    for (i, token) in tokens.iter().enumerate() {
        if opens(token) {
            if depth == 0 && token.list {
                candidate = Some(i);
            }
            depth += 1;
        } else if closes(token) {
            depth = depth.saturating_sub(1);
            if depth == 0
                && let Some(open) = candidate.take()
                && i > open + 1
            {
                lists.push((open, i));
            }
        }
    }
    lists
}

/// The position of the first `=>` of a lambda that is the last argument of
/// a call whose `)` is followed only by closing brackets, up to the end of
/// the line or the `{` of a block header: the lambda's body then runs to
/// the end of the line.
fn trailing_lambda(tokens: &[Tok]) -> Option<usize> {
    tokens.iter().enumerate().find_map(|(arrow, token)| {
        if token.kind != SyntaxKind::FatArrow {
            return None;
        }
        // The bracket the lambda is in.
        let mut depth = 0usize;
        let open = tokens[..arrow].iter().rposition(|t| {
            if closes(t) {
                depth += 1;
            } else if opens(t) {
                if depth == 0 {
                    return true;
                }
                depth -= 1;
            }
            false
        })?;
        if !tokens[open].list || tokens[open].kind != SyntaxKind::LeftParen {
            return None;
        }
        // Its `)`, with no `,` of this list between the `=>` and it.
        let mut depth = 0usize;
        let mut close = None;
        for (i, t) in tokens.iter().enumerate().skip(arrow + 1) {
            if opens(t) {
                depth += 1;
            } else if closes(t) {
                if depth == 0 {
                    close = Some(i);
                    break;
                }
                depth -= 1;
            } else if depth == 0 && t.kind == SyntaxKind::Comma {
                return None;
            }
        }
        let close = close?;
        // A block header ends with the `{` of its block.
        let tail = match tokens.last() {
            Some(t) if t.kind == SyntaxKind::LeftBrace && tokens.len() > close + 1 => {
                &tokens[close + 1..tokens.len() - 1]
            }
            _ => &tokens[close + 1..],
        };
        (close > arrow + 1 && tail.iter().all(closes)).then_some(arrow)
    })
}

/// The positions of the `|>` outside any brackets.
fn top_pipes(tokens: &[Tok]) -> Vec<usize> {
    let mut pipes = Vec::new();
    let mut depth = 0usize;
    for (i, token) in tokens.iter().enumerate() {
        if opens(token) {
            depth += 1;
        } else if closes(token) {
            depth = depth.saturating_sub(1);
        } else if depth == 0 && token.kind == SyntaxKind::PipeArrow {
            pipes.push(i);
        }
    }
    pipes
}

/// Whether an operator (`+`, `=`, `and`, ...) is outside any brackets.
fn top_operator(tokens: &[Tok]) -> bool {
    let mut depth = 0usize;
    for token in tokens {
        if opens(token) {
            depth += 1;
        } else if closes(token) {
            depth = depth.saturating_sub(1);
        } else if depth == 0
            && token.kind != SyntaxKind::PipeArrow
            && token.kind != SyntaxKind::ColonEquals
            && (token.operator
                || (token.kind == SyntaxKind::Keyword
                    && matches!(token.text.as_str(), "and" | "or" | "implies" | "not")))
        {
            return true;
        }
    }
    false
}

fn opens(token: &Tok) -> bool {
    use SyntaxKind::{LeftAngle, LeftBrace, LeftBracket, LeftParen};
    matches!(token.kind, LeftParen | LeftBracket | LeftBrace)
        || token.kind == LeftAngle && !token.operator
}

fn closes(token: &Tok) -> bool {
    use SyntaxKind::{RightAngle, RightBrace, RightBracket, RightParen};
    matches!(token.kind, RightParen | RightBracket | RightBrace)
        || token.kind == RightAngle && !token.operator
}

/// The items of a list, split at its own `,`; a trailing `,` is dropped.
fn list_items(tokens: &[Tok]) -> Vec<Vec<Tok>> {
    let mut items = vec![Vec::new()];
    let mut depth = 0usize;
    for token in tokens {
        if opens(token) {
            depth += 1;
        } else if closes(token) {
            depth = depth.saturating_sub(1);
        }
        if depth == 0 && token.kind == SyntaxKind::Comma {
            items.push(Vec::new());
        } else if let Some(item) = items.last_mut() {
            item.push(token.clone());
        }
    }
    if items.last().is_some_and(Vec::is_empty) {
        items.pop();
    }
    items
}

/// Writes `tokens` as wrapped lines at `indent` (see [`wrap`]), with
/// `suffix` after the last line.
fn write_wrapped(out: &mut Writer, tokens: &[Tok], indent: usize, suffix: &str) {
    let mut lines = wrap(tokens, indent, 0);
    if let Some((_, last)) = lines.last_mut() {
        last.push_str(suffix);
    }
    for (depth, line) in lines {
        out.line(indent + depth, line);
    }
}

/// Writes a block header that ends with its `{`, after `prefix` (`} else `)
/// on its first line and with `suffix` after the `{`. A `Name { }` or
/// `with { }` in the header is written open (SPEC.md §8.2), and the
/// block's `{` follows its last line.
fn write_header(out: &mut Writer, header: &[Tok], indent: usize, prefix: &str, suffix: &str) {
    let inner = &header[..header.len() - 1];
    let mut lines = if inner.iter().any(|t| t.kind == SyntaxKind::LeftBrace) {
        line_lines(inner, indent, prefix.len(), " {")
    } else {
        wrap(header, indent, prefix.len())
    };
    if let Some((_, first)) = lines.first_mut() {
        first.insert_str(0, prefix);
    }
    if let Some((_, last)) = lines.last_mut() {
        last.push_str(suffix);
    }
    for (depth, line) in lines {
        out.line(indent + depth, line);
    }
}

/// One member of a braced body with the comments that travel with it.
struct Item {
    node: SyntaxNode,
    leading: Vec<String>,
    trailing: Option<String>,
}

fn group(kind: SyntaxKind) -> usize {
    match kind {
        SyntaxKind::Field => 0,
        SyntaxKind::StateDim => 1,
        SyntaxKind::Transitions => 3,
        _ => 2,
    }
}

fn is_multi_line(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::ValueDecl
            | SyntaxKind::ShapeDecl
            | SyntaxKind::TypeDecl
            | SyntaxKind::AggregateDecl
            | SyntaxKind::EntityDecl
            | SyntaxKind::StateDecl
            | SyntaxKind::Transitions
            | SyntaxKind::ActionDecl
            | SyntaxKind::ConstructorDecl
            | SyntaxKind::DeletionDecl
            | SyntaxKind::FunctionDecl
            | SyntaxKind::StateDim
            | SyntaxKind::StateCase
            | SyntaxKind::Requires
            | SyntaxKind::Ensures
            | SyntaxKind::FunctionFor
            | SyntaxKind::FunctionRepeat
            | SyntaxKind::IfMember
            | SyntaxKind::EffectDecl
            | SyntaxKind::Supports
            | SyntaxKind::Commit
            | SyntaxKind::OperationDecl
            | SyntaxKind::Uses
            | SyntaxKind::Fails
            | SyntaxKind::WhenStmt
            | SyntaxKind::WhenArm
    )
}

/// The members between a `{` and its `}`, with the comments that travel
/// with them (SPEC.md §8.3).
struct Body {
    items: Vec<Item>,
    /// Comments after the last member.
    pending: Vec<String>,
    /// The comment right after `{` on the same line.
    open_comment: Option<String>,
}

fn body(elements: &[SyntaxElement]) -> Body {
    let mut items: Vec<Item> = Vec::new();
    let mut pending = Vec::new();
    let mut open_comment: Option<String> = None;
    let mut newline_seen = false;
    let mut after_open = true;
    for element in elements {
        match element {
            SyntaxElement::Node(node) => {
                items.push(Item {
                    node: node.clone(),
                    leading: std::mem::take(&mut pending),
                    trailing: None,
                });
                newline_seen = false;
                after_open = false;
            }
            SyntaxElement::Token(token) => {
                if token.kind() == SyntaxKind::Whitespace && token.text().contains('\n') {
                    newline_seen = true;
                } else if token.kind().is_comment() {
                    let text = comment_text(token);
                    match items.last_mut() {
                        _ if newline_seen => pending.push(text),
                        _ if after_open && open_comment.is_none() => open_comment = Some(text),
                        Some(item) if item.trailing.is_none() && !after_open => {
                            item.trailing = Some(text)
                        }
                        _ => pending.push(text),
                    }
                }
            }
        }
    }
    Body {
        items,
        pending,
        open_comment,
    }
}

/// Writes the members of a body, one per line; aggregates and values put
/// fields before state dimensions (SPEC.md §8.2).
fn members(
    out: &mut Writer,
    mut items: Vec<Item>,
    pending: Vec<String>,
    indent: usize,
    reorder: bool,
) {
    if reorder {
        items.sort_by_key(|item| group(item.node.kind()));
    }
    // Every invariant of a body is written in its one `invariants` block
    // (SPEC.md §8.1).
    let mut rules = Vec::new();
    let mut rules_at = None;
    let mut rest = Vec::new();
    for item in items {
        match item.node.kind() {
            SyntaxKind::Invariants => {
                rules_at.get_or_insert(rest.len());
                let children: Vec<SyntaxElement> = item.node.children_with_tokens().collect();
                let (open, close) = braces(&children);
                let Body {
                    items: inner,
                    pending: inner_pending,
                    open_comment,
                } = body(&children[open + 1..close]);
                let mut leading = item.leading;
                leading.extend(open_comment);
                for mut rule in inner {
                    leading.append(&mut rule.leading);
                    leading.extend(comments_in(&rule.node));
                    rule.leading = std::mem::take(&mut leading);
                    rules.push(rule);
                }
                leading.extend(inner_pending);
                leading.extend(item.trailing);
                if let Some(last) = rules.last_mut().filter(|_| !leading.is_empty()) {
                    // Comments after the last rule stay with it.
                    let node = last.node.clone();
                    rules.push(Item {
                        node,
                        leading,
                        trailing: Some(String::new()),
                    });
                }
            }
            _ => rest.push(item),
        }
    }
    let rules_at = match rules_at {
        Some(_) if reorder => Some(rest.len()),
        at => at,
    };
    let mut rules = Some(rules);
    let mut previous_group = None;
    let mut after_block = false;
    for (i, item) in rest.into_iter().enumerate() {
        if rules_at == Some(i) {
            invariants_block(out, rules.take().unwrap_or_default(), indent);
            // A blank line follows the invariants of a loop (SPEC.md §8.2).
            after_block = true;
        }
        let g = group(item.node.kind());
        let kind = item.node.kind();
        // A blank line follows a `requires` block (SPEC.md §8.2), a
        // `uses` block (§7.26.3) and a `supports` block (§7.32.2).
        if after_block || reorder && previous_group.is_some_and(|p| p != g) {
            out.blank();
        }
        after_block = matches!(
            kind,
            SyntaxKind::Requires | SyntaxKind::Ensures | SyntaxKind::Uses | SyntaxKind::Supports
        );
        previous_group = Some(g);
        member(out, item, indent);
    }
    if let Some(rules) = rules.filter(|_| rules_at.is_some()) {
        if after_block || previous_group.is_some() && reorder {
            out.blank();
        }
        invariants_block(out, rules, indent);
    }
    for comment in pending {
        out.line(indent, comment);
    }
}

/// Writes `invariants {`, one `name: expression` per line, `}`.
fn invariants_block(out: &mut Writer, rules: Vec<Item>, indent: usize) {
    out.line(indent, "invariants {");
    for rule in rules {
        for comment in &rule.leading {
            out.line(indent + 1, comment);
        }
        if rule.trailing.as_deref() == Some("") {
            // Only comments: see `members`.
            continue;
        }
        let mut tokens: Vec<Tok> = rule
            .node
            .children_with_tokens()
            .filter(|e| e.kind() == SyntaxKind::LowerName)
            .take(1)
            .flat_map(|e| significant(&e))
            .collect();
        tokens.push(Tok::plain(SyntaxKind::Colon, ":"));
        if let Some(condition) = rule
            .node
            .children()
            .find(|n| n.kind() == SyntaxKind::Condition)
        {
            tokens.extend(significant(&SyntaxElement::Node(condition)));
        }
        while ends_with_comma(&tokens) {
            tokens.pop();
        }
        let comment = rule.trailing.map(|c| format!(" {c}")).unwrap_or_default();
        for (depth, line) in line_lines(&tokens, indent + 1, 0, &comment) {
            out.line(indent + 1 + depth, line);
        }
    }
    out.line(indent, "}");
}

/// The positions of a node's own `{` and `}` among its children.
fn braces(children: &[SyntaxElement]) -> (usize, usize) {
    let open = children
        .iter()
        .position(|e| e.kind() == SyntaxKind::LeftBrace)
        .expect("a block has `{`");
    let close = children
        .iter()
        .rposition(|e| e.kind() == SyntaxKind::RightBrace)
        .expect("a block has `}`");
    (open, close)
}

/// Writes a multi-line construct: header, `{`, members, `}` + `suffix`.
/// `trailing` is the comment after the construct's `,` in its parent.
fn block(
    out: &mut Writer,
    node: &SyntaxNode,
    indent: usize,
    suffix: &str,
    trailing: Option<String>,
) {
    if node.kind() == SyntaxKind::IfMember {
        return if_chain(out, node, indent, suffix, trailing);
    }
    let children: Vec<SyntaxElement> = node.children_with_tokens().collect();
    // A value without fields and a choice have no body (SPEC.md §7.29.1).
    if !children.iter().any(|e| e.kind() == SyntaxKind::LeftBrace) {
        let mut header = Vec::new();
        for element in &children {
            for comment in element_comments(element) {
                out.line(indent, comment);
            }
            header.extend(significant(element));
        }
        write_wrapped(out, &header, indent, suffix);
        if let Some(comment) = trailing {
            out.append_to_last(&comment);
        }
        return;
    }
    let (open, close) = braces(&children);

    // Comments in the header or after `}` move before the construct (§8.3).
    let mut hoisted = Vec::new();
    let mut header = Vec::new();
    for element in children[..open].iter() {
        hoisted.extend(element_comments(element));
        header.extend(significant(element));
    }
    for element in children[close + 1..].iter() {
        hoisted.extend(element_comments(element));
    }
    for comment in hoisted {
        out.line(indent, comment);
    }
    header.push(Tok::plain(SyntaxKind::LeftBrace, "{"));

    let Body {
        items,
        pending,
        open_comment,
    } = body(&children[open + 1..close]);
    let open_suffix = open_comment.map(|c| format!(" {c}")).unwrap_or_default();
    if items.is_empty()
        && pending.is_empty()
        && open_suffix.is_empty()
        && node.kind() == SyntaxKind::ValueDecl
        && !header.iter().any(|t| t.text == "intrinsic")
        && !children.iter().any(|e| e.kind() == SyntaxKind::ChoiceCases)
    {
        // `value Name { }` is `value Name` (SPEC.md §7.29.1): written
        // without its braces; an intrinsic one keeps them (SPEC.md §7.21),
        // and so does a choice, whose body is an error to report (§7.29.2).
        header.pop();
        write_wrapped(out, &header, indent, suffix);
        if let Some(comment) = trailing {
            out.append_to_last(&comment);
        }
        return;
    }
    write_header(out, &header, indent, "", &open_suffix);
    if items.is_empty() && pending.is_empty() && open_suffix.is_empty() {
        // An empty body is open, ready to be filled in (SPEC.md §8.2).
        out.line(indent, format!("}}{suffix}"));
    } else {
        let reorder = matches!(
            node.kind(),
            SyntaxKind::AggregateDecl
                | SyntaxKind::EntityDecl
                | SyntaxKind::ValueDecl
                | SyntaxKind::ShapeDecl
                | SyntaxKind::StateDecl
        );
        members(out, items, pending, indent + 1, reorder);
        out.line(indent, format!("}}{suffix}"));
    }
    if let Some(comment) = trailing {
        out.append_to_last(&comment);
    }
}

/// Writes `if c { ... } else if d { ... } else { ... }`: every `{` ends a
/// line, every `}` starts one, and `else` stays on the line of the `}` it
/// follows (SPEC.md §8.2).
fn if_chain(
    out: &mut Writer,
    node: &SyntaxNode,
    indent: usize,
    suffix: &str,
    trailing: Option<String>,
) {
    let mut node = node.clone();
    let mut prefix = "";
    loop {
        let children: Vec<SyntaxElement> = node.children_with_tokens().collect();
        let (open, close) = braces(&children);
        let mut header = Vec::new();
        for element in children[..open].iter() {
            // Comments in a header move to the line before it (§8.3).
            for comment in element_comments(element) {
                out.line(indent + usize::from(!prefix.is_empty()), comment);
            }
            header.extend(significant(element));
        }
        let Body {
            items,
            mut pending,
            open_comment,
        } = body(&children[open + 1..close]);
        let clause = children[close + 1..].iter().find_map(|e| match e {
            SyntaxElement::Node(n) if n.kind() == SyntaxKind::ElseClause => Some(n.clone()),
            _ => None,
        });
        // Comments between `}` and what follows stay at the end of the body.
        for element in children[close + 1..].iter() {
            if element.kind() != SyntaxKind::ElseClause {
                pending.extend(element_comments(element));
            }
        }
        let open_suffix = open_comment.map(|c| format!(" {c}")).unwrap_or_default();
        header.push(Tok::plain(SyntaxKind::LeftBrace, "{"));
        if prefix.is_empty()
            && clause.is_none()
            && items.is_empty()
            && pending.is_empty()
            && open_suffix.is_empty()
        {
            // An empty body is open, ready to be filled in (SPEC.md §8.2).
            write_header(out, &header, indent, "", "");
            out.line(indent, format!("}}{suffix}"));
            if let Some(comment) = trailing {
                out.append_to_last(&comment);
            }
            return;
        }
        write_header(out, &header, indent, prefix, &open_suffix);
        members(out, items, pending, indent + 1, false);
        let Some(clause) = clause else {
            break;
        };
        let parts: Vec<SyntaxElement> = clause.children_with_tokens().collect();
        // `else if ...` has no braces of its own; an `if` inside the braces
        // of an `else` is a statement of that block like any other.
        let braced = parts.iter().any(|e| e.kind() == SyntaxKind::LeftBrace);
        let nested = parts
            .iter()
            .find_map(|e| match e {
                SyntaxElement::Node(n) if n.kind() == SyntaxKind::IfMember => Some(n.clone()),
                _ => None,
            })
            .filter(|_| !braced);
        if let Some(nested) = nested {
            for element in &parts {
                if element.kind() != SyntaxKind::IfMember {
                    for comment in element_comments(element) {
                        out.line(indent + 1, comment);
                    }
                }
            }
            node = nested;
            prefix = "} else ";
            continue;
        }
        let (open, close) = braces(&parts);
        for element in parts[..open].iter().chain(&parts[close + 1..]) {
            for comment in element_comments(element) {
                out.line(indent + 1, comment);
            }
        }
        let Body {
            items,
            pending,
            open_comment,
        } = body(&parts[open + 1..close]);
        let open_suffix = open_comment.map(|c| format!(" {c}")).unwrap_or_default();
        out.line(indent, format!("}} else {{{open_suffix}"));
        members(out, items, pending, indent + 1, false);
        break;
    }
    out.line(indent, format!("}}{suffix}"));
    if let Some(comment) = trailing {
        out.append_to_last(&comment);
    }
}

/// Writes a member that supplies fields (a move, a start state, a `fail`):
/// the part before the `{` is the header line, and each supplied field is on
/// its own line (SPEC.md §8.2).
fn supplies_block(
    out: &mut Writer,
    node: &SyntaxNode,
    supplies: &SyntaxNode,
    indent: usize,
    trailing: Option<String>,
) {
    // The supplied fields are the last braces of the member: what stands
    // before them is the header, and comments outside them move before it.
    let mut hoisted = Vec::new();
    let mut header = Vec::new();
    let mut before = true;
    for element in node.children_with_tokens() {
        if element.as_node() == Some(supplies) {
            before = false;
            continue;
        }
        hoisted.extend(element_comments(&element));
        if before {
            header.extend(significant(&element));
        }
    }
    let children: Vec<SyntaxElement> = supplies.children_with_tokens().collect();
    let (open, close) = braces(&children);
    for element in children[..open].iter().chain(&children[close + 1..]) {
        hoisted.extend(element_comments(element));
    }
    for comment in hoisted {
        out.line(indent, comment);
    }
    let Body {
        items,
        pending,
        open_comment,
    } = body(&children[open + 1..close]);
    let open_suffix = open_comment.map(|c| format!(" {c}")).unwrap_or_default();
    header.push(Tok::plain(SyntaxKind::LeftBrace, "{"));
    write_header(out, &header, indent, "", &open_suffix);
    members(out, items, pending, indent + 1, false);
    out.line(indent, "}");
    if let Some(comment) = trailing {
        out.append_to_last(&comment);
    }
}

fn member(out: &mut Writer, item: Item, indent: usize) {
    for comment in &item.leading {
        out.line(indent, comment);
    }
    if is_multi_line(item.node.kind()) {
        block(out, &item.node, indent, "", item.trailing);
    } else if let Some(supplies) = item
        .node
        .children()
        .find(|n| n.kind() == SyntaxKind::Supplies)
    {
        supplies_block(out, &item.node, &supplies, indent, item.trailing);
    } else {
        // A member ends at the end of its line: the `,` that closes each
        // member inside the formatter's token stream is not written (§3).
        // Its `Name { }` and `with { }` are written open, in a function,
        // a command and an action alike (SPEC.md §8.2).
        let mut tokens = significant_with_comments(&item.node);
        while ends_with_comma(&tokens) {
            tokens.pop();
        }
        let mut lines = literal_lines(&tokens, indent, 0);
        if let (Some(comment), Some((_, last))) = (item.trailing, lines.last_mut()) {
            last.push(' ');
            last.push_str(&comment);
        }
        for (depth, line) in lines {
            out.line(indent + depth, line);
        }
    }
}

/// The lines of a member of a function or command: every `Name { }` and
/// `with { }` in it is written open, each field on its own line (SPEC.md
/// §8.2). Each line comes with its depth inside those braces.
/// Each piece between the braces is laid out by width (see [`wrap`]); the
/// `,` that ends a field is not written. A comment (from
/// [`significant_with_comments`]) between two lines stays there, at the
/// depth of the line after it, or at the end of the line before it when it
/// followed code on its line; any other comment moves before the first line
/// (SPEC.md §8.3).
/// `lead` is the width of text the caller writes before the first line.
fn literal_lines(tokens: &[Tok], indent: usize, lead: usize) -> Vec<(usize, String)> {
    use SyntaxKind::{
        Comma, Comment, LeftBrace, LeftBracket, LeftParen, RightBrace, RightBracket, RightParen,
    };
    let mut hoisted = Vec::new();
    let mut lines: Vec<(usize, String)> = Vec::new();
    let mut current: Vec<Tok> = Vec::new();
    // The open brackets around the current token, each with whether it is
    // written open: a `{`, and a `[ ]` list whose items hold a `{` (one
    // item per line, SPEC.md §8.2). The depth of a line is the number of
    // open ones among those open where it starts.
    let mut open: Vec<(SyntaxKind, bool)> = Vec::new();
    let mut depth = 0;
    let level = |open: &[(SyntaxKind, bool)]| open.iter().filter(|(_, o)| *o).count();
    let piece = |lines: &mut Vec<(usize, String)>, depth: usize, tokens: &[Tok]| {
        let lead = if lines.is_empty() { lead } else { 0 };
        lines.extend(
            wrap(tokens, indent + depth, lead)
                .into_iter()
                .map(|(inner, text)| (depth + inner, text)),
        );
    };
    for (i, token) in tokens.iter().enumerate() {
        match token.kind {
            Comment => match lines.last_mut() {
                Some((_, last)) if current.is_empty() && !token.own_line => {
                    last.push(' ');
                    last.push_str(&token.text);
                }
                _ if current.is_empty() && token.own_line => {
                    lines.push((depth, token.text.clone()));
                }
                _ => hoisted.push((0, token.text.clone())),
            },
            LeftBrace => {
                current.push(token.clone());
                piece(&mut lines, depth, &current);
                current.clear();
                open.push((LeftBrace, true));
                depth = level(&open);
            }
            RightBrace => {
                if !current.is_empty() {
                    piece(&mut lines, depth, &current);
                    current.clear();
                }
                open.pop();
                depth = level(&open);
                current.push(token.clone());
            }
            LeftBracket if token.list && holds_brace(&tokens[i..]) => {
                current.push(token.clone());
                piece(&mut lines, depth, &current);
                current.clear();
                open.push((LeftBracket, true));
                depth = level(&open);
            }
            RightBracket if open.last() == Some(&(LeftBracket, true)) => {
                if !current.is_empty() {
                    piece(&mut lines, depth, &current);
                    current.clear();
                }
                open.pop();
                depth = level(&open);
                current.push(token.clone());
            }
            Comma if token.ends_member => {
                piece(&mut lines, depth, &current);
                current.clear();
            }
            // Each item of an open list ends its line with `,`, but the
            // last (SPEC.md §8.2).
            Comma if open.last() == Some(&(LeftBracket, true)) => {
                if tokens.get(i + 1).is_some_and(|t| t.kind != RightBracket) {
                    current.push(token.clone());
                }
                if !current.is_empty() {
                    piece(&mut lines, depth, &current);
                    current.clear();
                }
            }
            kind => {
                match kind {
                    LeftParen | LeftBracket => open.push((kind, false)),
                    RightParen | RightBracket => {
                        open.pop();
                    }
                    _ => {}
                }
                current.push(token.clone());
            }
        }
    }
    if !current.is_empty() {
        piece(&mut lines, depth, &current);
    }
    hoisted.extend(lines);
    hoisted
}

/// Lays out a line that is part of a header or a rule (with `suffix` after
/// it): by width, or, when it holds a `Name { }` or `with { }`, with those
/// written open as in a member (SPEC.md §8.2).
fn line_lines(tokens: &[Tok], indent: usize, lead: usize, suffix: &str) -> Vec<(usize, String)> {
    let mut lines = if tokens.iter().any(|t| t.kind == SyntaxKind::LeftBrace) {
        literal_lines(tokens, indent, lead)
    } else {
        wrap(tokens, indent, lead)
    };
    if let Some((_, last)) = lines.last_mut() {
        last.push_str(suffix);
    }
    lines
}

/// Whether the bracket that opens `tokens` holds a `{`, or a comment, before
/// it closes: such a list is written one item per line, so that the comment
/// stays where it is (SPEC.md §8.2, §8.3).
fn holds_brace(tokens: &[Tok]) -> bool {
    let mut depth = 0usize;
    for token in tokens {
        if matches!(token.kind, SyntaxKind::LeftBrace | SyntaxKind::Comment) {
            return true;
        }
        if opens(token) {
            depth += 1;
        } else if closes(token) {
            depth -= 1;
            if depth == 0 {
                return false;
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse_source;

    /// Formats `text`, which has no diagnostics, and so has the result.
    fn fmt(text: &str) -> String {
        let parsed = parse_source("T.entia", text.as_bytes());
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let out = format(&parsed.syntax());
        let reparsed = parse_source("T.entia", out.as_bytes());
        assert!(
            reparsed.diagnostics.is_empty(),
            "{out}\n{:?}",
            reparsed.diagnostics
        );
        out
    }

    #[test]
    fn canonical_layout() {
        let input = "aggregate  Order{invariants{ab:not(s is A or B)}\ns :S,n:String\nt: T}";
        let expected = "\
aggregate Order {
    s: S
    n: String
    t: T

    invariants {
        ab: not (s is A or B)
    }
}
";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
    }

    #[test]
    fn states() {
        let input = "state  S{transitions{A  or B to B,B to A},start A{},B{x:List< Int >,y:Int}}";
        let expected = "\
state S {
    start A {
    }
    B {
        x: List<Int>
        y: Int
    }

    transitions {
        A or B to B
        B to A
    }
}
";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
    }

    #[test]
    fn functions_and_expressions() {
        let input = "function  demo ( a:Int,b : Money ,) :Money{let x:=a+2*-3-( 1 )\n\
            let ok := not x=1 and a<=3 or b . amount/=2 implies x<a,let l:=[ 1,2, ] = []\n\
            return add (b,Money{amount:=1,currency:=\"SEK\"})with{amount:=-12.50}}";
        let expected = "\
function demo(a: Int, b: Money): Money {
    let x := a + 2 * -3 - (1)
    let ok := not x = 1 and a <= 3 or b.amount /= 2 implies x < a
    let l := [1, 2] = []
    return add(b, Money {
        amount := 1
        currency := \"SEK\"
    }) with {
        amount := -12.50
    }
}
";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
    }

    #[test]
    fn effects_layout() {
        let input = "command play(seed:Int,name : String){uses{Console\nConsole}\nlet secret:=f(seed)\n\
            Console.write( \"a\" )\nfor each i in 1 to 3{let g:Guess:=Console.ask(\"b\",)\nif g<secret{return}}}";
        let expected = "\
command play(seed: Int, name: String) {
    uses {
        Console
        Console
    }

    let secret := f(seed)
    Console.write(\"a\")
    for each i in 1 to 3 {
        let g: Guess := Console.ask(\"b\")
        if g < secret {
            return
        }
    }
}
";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
        let effect = "intrinsic  effect Console{supports{console}}";
        assert_eq!(
            fmt(effect),
            "intrinsic effect Console {\n    supports {\n        console\n    }\n}\n"
        );
        let operation = "intrinsic operation Console.ask< Answer:Type >(question:String):Answer{}";
        assert_eq!(
            fmt(operation),
            "intrinsic operation Console.ask<Answer: Type>(question: String): Answer {\n}\n"
        );
    }

    #[test]
    fn operation_kinds_commit_and_defer() {
        // SPEC.md §7.32.
        let operation = "intrinsic  atomic   operation FileDb.insert(stored:Aggregate){}";
        assert_eq!(
            fmt(operation),
            "intrinsic atomic operation FileDb.insert(stored: Aggregate) {\n}\n"
        );
        let effect = "intrinsic effect FileDb{supports{console}\ncommit{}}";
        assert_eq!(
            fmt(effect),
            "intrinsic effect FileDb {\n    supports {\n        console\n    }\n\n    commit {\n    }\n}\n"
        );
        let command = "command hello() {\n    uses {\n        Console\n    }\n\n    defer   Console.write( \"Bye.\" )\n}\n";
        assert_eq!(
            fmt(command),
            "command hello() {\n    uses {\n        Console\n    }\n\n    defer Console.write(\"Bye.\")\n}\n"
        );
    }

    #[test]
    fn if_in_functions() {
        let expected = "\
function f(n: Int): Int {
    if n < 0 {
        return 0
    } else if n = 0 {
        let one := 1
        return one
    } else {
        return Money {
            amount := 1
        }.amount
    }
}
";
        let input = "function f(n:Int):Int{if n<0{return 0}else if n=0{let one:=1,return one}\
            else{return Money{amount:=1}.amount}}";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
    }

    #[test]
    fn a_comma_inside_a_field_does_not_end_it() {
        assert_eq!(
            fmt(
                "function f(): Rule {\n    return Rule { limit := lambda a, b => a + b, pair := Pair<A, B> { }, open: Open { }, last: Done { } }\n}\n"
            ),
            "\
function f(): Rule {
    return Rule {
        limit := lambda a, b => a + b
        pair := Pair<A, B> {
        }
        open: Open {
        }
        last: Done {
        }
    }
}
"
        );
        // In the header of a move that gives fields too.
        assert_eq!(
            fmt(
                "action A.f() {\n    lines[Key { a := 1, less := lambda a, b => a < b }].status: Open to Done { by := 1 }\n}\n"
            ),
            "\
action A.f() {
    lines[Key {
        a := 1
        less := lambda a, b => a < b
    }].status: Open to Done {
        by := 1
    }
}
"
        );
    }

    #[test]
    fn several_names_get_values() {
        assert_eq!(
            fmt("function f():Int{var a,b:=1,2,let c,d:=a,b,a,b:=b,a+b,return a}"),
            "function f(): Int {\n    var a, b := 1, 2\n    let c, d := a, b\n    a, b := b, a + b\n    return a\n}\n"
        );
    }

    #[test]
    fn loops_in_functions() {
        let expected = "\
function f(n: Int): Int {
    var x := 0
    for each k in 1 to n {
        invariants {
            fine: x >= 0
            more: true
        }

        x := x + k
    }
    for each k in 1 to 2 {
    }
    return x
}
";
        let input = "function f(n:Int):Int{var x:=0,for each k in 1 to n{invariants{fine:x>=0,more:true},x:=x+k},for each k in 1 to 2{},return x}";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
    }

    #[test]
    fn invariants_and_requires() {
        let expected = "\
value Money {
    amount: Decimal

    invariants {
        notNegative: amount >= 0
    }
}
";
        assert_eq!(
            fmt("value Money{invariants{notNegative:amount>=0},amount:Decimal}"),
            expected
        );
        let function = "function f(a: Int): Int {\n    requires {\n        low: a > 0\n        high: a < 9\n    }\n\n    return a\n}\n";
        // `ensures` is laid out as `requires` is (SPEC.md §7.43.1).
        assert_eq!(
            fmt("function f(a:Int):Int{requires{low:a>0},ensures{same:result=a},return a}"),
            "function f(a: Int): Int {\n    requires {\n        low: a > 0\n    }\n\n    ensures {\n        same: result = a\n    }\n\n    return a\n}\n"
        );
        assert_eq!(
            fmt("function f(a:Int):Int{requires{low:a>0,high:a<9},return a}"),
            function
        );
        // A command's `ensures` follows its `uses` block as a function's
        // follows `requires`: a blank line after each block (SPEC.md §7.52.2).
        let command = "command ask(q: String): String {\n    uses {\n        Console\n    }\n\n    ensures {\n        some: result = result\n    }\n\n    let text := Console.ask(q)\n    return text\n}\n";
        assert_eq!(
            fmt(
                "command ask(q:String):String{uses{Console}\nensures{some:result=result}\nlet text:=Console.ask(q)\nreturn text}"
            ),
            command
        );
        assert_eq!(fmt(command), command);
        assert_eq!(
            fmt("function f(a:Int):Int{requires{low:a>0\nhigh:a<9\n}\nreturn a}"),
            function
        );
    }

    #[test]
    fn shapes() {
        let expected = "shape Named {\n    name: String\n}\n";
        assert_eq!(fmt("shape  Named{name:String}"), expected);
        assert_eq!(fmt("shape Nothing {}"), "shape Nothing {\n}\n");
        assert_eq!(
            fmt("shape Ordered <Item:Type>{operator \"<\"(a:Item,b:Item):Bool}"),
            "shape Ordered<Item: Type> {\n    operator \"<\"(a: Item, b: Item): Bool\n}\n"
        );
    }

    #[test]
    fn empty_bodies() {
        assert_eq!(fmt("value A{}"), "value A\n");
        assert_eq!(fmt("aggregate A{}"), "aggregate A {\n}\n");
    }

    #[test]
    fn choices_and_when() {
        assert_eq!(fmt("value  TooLow"), "value TooLow\n");
        assert_eq!(
            fmt("value Hint is TooLow  or TooHigh or Correct"),
            "value Hint is TooLow or TooHigh or Correct\n"
        );
        let expected = "\
function f(hint: Hint): Int {
    when hint {
        is TooLow {
            return 1
        }
        is TooHigh {
            return 2
        }
        is Correct {
            return 3
        }
    }
}
";
        assert_eq!(
            fmt(
                "function f(hint:Hint):Int{when hint{is TooLow{return 1}\nis TooHigh{return 2}\nis Correct{return 3}}}"
            ),
            expected
        );
        assert_eq!(fmt(expected), expected);
    }

    #[test]
    fn comments_are_kept() {
        let input = "\
// file comment
/// doc
value Tag { // open
    // leading
    name: String // trailing
    other: // inside
        Int
    // dangling
} // after
// end
";
        let expected = "\
// file comment
/// doc
value Tag { // open
    // leading
    name: String // trailing
    // inside
    other: Int
    // dangling
} // after
// end
";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
    }

    #[test]
    fn comments_move_with_reordered_members() {
        let input = "aggregate T {\n    // about i\n    invariants {\n        a: true\n    }\n    // about n\n    n: Int\n}\n";
        let expected = "aggregate T {\n    // about n\n    n: Int\n\n    invariants {\n        // about i\n        a: true\n    }\n}\n";
        assert_eq!(fmt(input), expected);
    }

    #[test]
    fn header_comments_are_hoisted() {
        let input = "state T {\n    start A // why\n    { } // after A\n}\n";
        let expected = "state T {\n    // why\n    start A {\n    } // after A\n}\n";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
    }

    #[test]
    fn actions() {
        let input = "action  Order.confirm ( by :User , n:List< Int >, ) {requires{ok:s is A  or  B},s:A to C{f:=by},n:=m,lines . append ( line )}";
        let expected = "\
action Order.confirm(by: User, n: List<Int>) {
    requires {
        ok: s is A or B
    }

    s: A to C {
        f := by
    }
    n := m
    lines.append(line)
}
";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
        assert_eq!(
            fmt("deletion O.purge( ){requires{gone:not(s is A)}}"),
            "deletion O.purge() {\n    requires {\n        gone: not (s is A)\n    }\n}\n"
        );
        assert_eq!(
            fmt("constructor O.place(c:C){return O{c:=c,s:A{x:=c},t:B}}"),
            "constructor O.place(c: C) {
    return O {
        c := c
        s: A {
            x := c
        }
        t: B
    }
}
"
        );
        assert_eq!(fmt("action O.touch() {}"), "action O.touch() {\n}\n");
        assert_eq!(fmt("deletion O.d() {}"), "deletion O.d() {\n}\n");
        assert_eq!(
            fmt("// c\ndeletion O.d() { // after\n}\n"),
            "// c\ndeletion O.d() { // after\n}\n"
        );
    }

    #[test]
    fn lines_and_logic() {
        let input = "action  Order.ship( id:String ){requires{gone:not(lines|>any(lambda line=>line . status is Open))}\nlines [ id ] . status:Open to Picked{by:=id},lines[id].n:=id,for each line in lines where line.status is Picked{line.status:Picked  or  Open to Shipped,if line.status is Open{line.n:=id}},if lines |> all(lambda line=>line.status is Shipped){s:A to B}else if s is C{t:A to B}else{},if s is A{},lines.remove(id)}";
        let expected = "\
action Order.ship(id: String) {
    requires {
        gone: not (lines |> any(lambda line => line.status is Open))
    }

    lines[id].status: Open to Picked {
        by := id
    }
    lines[id].n := id
    for each line in lines where line.status is Picked {
        line.status: Picked or Open to Shipped
        if line.status is Open {
            line.n := id
        }
    }
    if lines |> all(lambda line => line.status is Shipped) {
        s: A to B
    } else if s is C {
        t: A to B
    } else {
    }
    if s is A {
    }
    lines.remove(id)
}
";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
        assert_eq!(
            fmt("value L{s:S,identity id:String}"),
            "value L {\n    s: S\n    identity id: String\n}\n"
        );
    }

    #[test]
    fn comments_in_if_chains_are_kept() {
        let input = "action O.a() {\n    // before\n    if s is A { // open\n        // inner\n        t: A to B // why\n    } // after then\n    else // dangling\n    if s is B {\n    } else { // last\n        t: A to B\n        // end\n    } // done\n}\n";
        let once = fmt(input);
        assert_eq!(fmt(&once), once);
        for comment in [
            "// before",
            "// open",
            "// inner",
            "// why",
            "// after then",
            "// dangling",
            "// last",
            "// end",
            "// done",
        ] {
            assert!(once.contains(comment), "{comment} lost in:\n{once}");
        }
    }

    /// Regression: an `if` inside the braces of an `else` was written as
    /// `else if`, and the other statements of that block were lost.
    #[test]
    fn an_if_inside_an_else_block_stays_a_statement_of_it() {
        let text = "function f(a: Int): Int {\n    if a < 0 {\n        return 0\n    } else {\n        let b := a\n        if b < 1 {\n            return 1\n        }\n        return b\n    }\n}\n";
        assert_eq!(fmt(text), text);
        let action = "action O.a() {\n    if s is A {\n    } else {\n        t: A to B\n        if s is B {\n            u: A to B\n        }\n    }\n}\n";
        assert_eq!(fmt(action), action);
    }

    #[test]
    fn is_none_is_spaced_as_words() {
        assert_eq!(
            fmt(
                "function f(a: Option<Int>): Bool {\n    return not  (a  is  none) or a is none\n}\n"
            ),
            "function f(a: Option<Int>): Bool {\n    return not (a is none) or a is none\n}\n"
        );
    }

    #[test]
    fn list_literal_after_assignment_keeps_its_space() {
        let text = "command demo() {\n    let o := O.create([\n        L {\n            id := \"a\"\n            notes := [\"x\"]\n        },\n        L {\n            id := \"b\"\n            notes := []\n        }\n    ])\n}\n";
        assert_eq!(fmt(text), text);
    }

    /// Regression (Niklas, 2026-12-14): the items of a list of `Name { }`
    /// literals were written `}, OptionQuestion {` on one line. Each item
    /// now starts on its own line, `}` and its `,` end it, and `]` has a
    /// line of its own.
    #[test]
    fn list_items_with_braces_are_one_per_line() {
        let input = "constant Q.audit := Q {\n    name := \"AUDIT\"\n    questions := [O {\n        key := \"1\"\n        options := A.often\n    }, O {\n        key := \"2\"\n        options := [1, 2]\n    },]\n}\n";
        let expected = "\
constant Q.audit := Q {
    name := \"AUDIT\"
    questions := [
        O {
            key := \"1\"
            options := A.often
        },
        O {
            key := \"2\"
            options := [1, 2]
        }
    ]
}
";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
        // One item, an item without braces, and a list in a function.
        let mixed = "function f(): List<O> {\n    return [O {\n        key := \"1\"\n    }, O.empty, O {\n        key := \"2\"\n    }]\n}\n";
        assert_eq!(
            fmt(mixed),
            "function f(): List<O> {\n    return [\n        O {\n            key := \"1\"\n        },\n        O.empty,\n        O {\n            key := \"2\"\n        }\n    ]\n}\n"
        );
        let one = "constant Q.one := [O {\n    key := \"1\"\n}]\n";
        assert_eq!(
            fmt(one),
            "constant Q.one := [\n    O {\n        key := \"1\"\n    }\n]\n"
        );
        // A list of plain items stays on its line while it fits.
        let short = "constant Q.keys := [\"1\", \"2\", \"3\"]\n";
        assert_eq!(fmt(short), short);
    }

    /// A `[ ]` list that makes its line too wide is laid out like an
    /// argument list: one item per line (SPEC.md §8.2).
    #[test]
    fn wide_lists_are_one_item_per_line() {
        let wide = "function f(): List<String> {\n    return [\"alpha-alpha-alpha\", \"beta-beta-beta-beta\", \"gamma-gamma-gamma\", \"delta-delta-delta\", \"epsilon\"]\n}\n";
        let expected = "\
function f(): List<String> {
    return [
        \"alpha-alpha-alpha\",
        \"beta-beta-beta-beta\",
        \"gamma-gamma-gamma\",
        \"delta-delta-delta\",
        \"epsilon\"
    ]
}
";
        assert_eq!(fmt(wide), expected);
        assert_eq!(fmt(expected), expected);
    }

    #[test]
    fn operator_declaration_has_no_space_before_its_parameters() {
        let text = "operator \"+\"(a: Money, b: Money): Money {\n    requires {\n        same: a.currency = b.currency\n    }\n\n    return a\n}\n";
        assert_eq!(fmt(text), text);
        assert_eq!(
            fmt("operator  \"-\" (a: Money): Money { return a }\n"),
            "operator \"-\"(a: Money): Money {\n    return a\n}\n"
        );
    }

    #[test]
    fn parameter_lists_are_laid_out_by_width() {
        // Fits in 100 characters: one line, also when written spread out.
        let short = "function make(name: String, amount: Int): Int {\n    return amount\n}\n";
        assert_eq!(fmt(short), short);
        assert_eq!(
            fmt(
                "function make(\n    name: String,\n    amount: Int,\n): Int {\n    return amount\n}\n"
            ),
            short
        );
        // Too wide: one parameter per line, `)` and what follows on the
        // line after the last one.
        let long = "\
function makeAnOrderLine(customerName: String, shippingAddress: String, billingAddress: String): Int {
    return 1
}
";
        let expected = "\
function makeAnOrderLine(
    customerName: String,
    shippingAddress: String,
    billingAddress: String
): Int {
    return 1
}
";
        assert_eq!(fmt(long), expected);
        assert_eq!(fmt(expected), expected);
    }

    #[test]
    fn argument_lists_are_laid_out_by_width() {
        let short = "function f(a: Int): Int {\n    return add(a, add(a, 1))\n}\n";
        assert_eq!(fmt(short), short);
        // The outer list goes one per line first; an argument that is still
        // too wide is laid out the same way, one level deeper.
        let input = "function f(a: Int): Int {\n    return combine(firstQuiteLongArgumentName, secondQuiteLongArgumentName, add(thirdQuiteLongArgumentName, fourthQuiteLongArgumentName, fifthQuiteLongArgumentName, abcd))\n}\n";
        let expected = "\
function f(a: Int): Int {
    return combine(
        firstQuiteLongArgumentName,
        secondQuiteLongArgumentName,
        add(
            thirdQuiteLongArgumentName,
            fourthQuiteLongArgumentName,
            fifthQuiteLongArgumentName,
            abcd
        )
    )
}
";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
        // A line that is too wide because of its expression, not because
        // of one list, stays as it is.
        let wide = format!(
            "function f(a: Int): Bool {{\n    return {}\n}}\n",
            ["same(a) = a"; 12].join(" and ")
        );
        assert_eq!(fmt(&wide), wide);
        // Parentheses that group an expression are not a list.
        let group = format!(
            "function f(a: Int): Int {{\n    return ({})\n}}\n",
            ["a"; 60].join(" + ")
        );
        assert_eq!(fmt(&group), group);
    }

    #[test]
    fn chains_are_laid_out_by_width() {
        let short = "function f(a: Int): Int {\n    return a |> double() |> add(1)\n}\n";
        assert_eq!(fmt(short), short);
        assert_eq!(
            fmt("function f(a: Int): Int {\n    return a\n        |>double()|>  add(1)\n}\n"),
            short
        );
        let input = "function f(a: Int): Int {\n    return firstQuiteLongArgumentName |> combineWithAnother(secondQuiteLongArgumentName) |> addOneMore(thirdQuiteLongArgumentName)\n}\n";
        let expected = "\
function f(a: Int): Int {
    return firstQuiteLongArgumentName
        |> combineWithAnother(secondQuiteLongArgumentName)
        |> addOneMore(thirdQuiteLongArgumentName)
}
";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
        // A chain that is an operand stays in its line.
        let operand = "function f(a: Int): Bool {\n    return firstQuiteLongArgumentName |> combineWithAnother(secondQuiteLongArgumentName) > firstQuiteLongArgumentName |> addOneMore(thirdQuiteLongArgumentName)\n}\n";
        assert_eq!(fmt(&fmt(operand)), fmt(operand));
        assert!(!fmt(operand).contains("\n        |>"));
    }

    #[test]
    fn long_lambdas_break_after_their_arrow() {
        let expected = "\
value Localized {
    questionnaire: Questionnaire
    translation: Translation

    invariants {
        optionsHaveTexts: questionnaire.questions |> all(lambda question =>
            question.options |> all(lambda option =>
                translation.texts |> any(lambda entry => entry.key = option.textKey)))
        notOpen: not (questionnaire.questions |> any(lambda question =>
            question.options |> all(lambda option => option.textKey = questionnaire.titleKey)))
    }
}
";
        let input = "\
value Localized {
    questionnaire: Questionnaire
    translation: Translation

    invariants {
        optionsHaveTexts: questionnaire.questions
            |> all(
                lambda question => question.options |> all(
                    lambda option => translation.texts |> any(
                        lambda entry => entry.key = option.textKey
                    )
                )
            )
        notOpen: not (questionnaire.questions |> any(lambda question => question.options |> all(lambda option => option.textKey = questionnaire.titleKey)))
    }
}
";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
        // Short lambdas stay on their line; a chain of several steps is cut
        // by step first, then a step that is still too wide by its lambda.
        let chain = "function f(lines: List<Line>): Int {\n    return lines |> where(lambda line => line.quantity > 0 and line.price > 0 and line.isNotCancelled) |> sum(lambda line => line.price * line.quantity * line.someVeryLongFactorName + line.anotherAddedAmountName)\n}\n";
        let chain_expected = "\
function f(lines: List<Line>): Int {
    return lines
        |> where(lambda line => line.quantity > 0 and line.price > 0 and line.isNotCancelled)
        |> sum(lambda line =>
            line.price * line.quantity * line.someVeryLongFactorName + line.anotherAddedAmountName)
}
";
        assert_eq!(fmt(chain), chain_expected);
        assert_eq!(fmt(chain_expected), chain_expected);
        // In the condition of an `if` or an `else if`, the `{` follows. (A
        // `for each` header names a list or range, never a lambda.)
        let block = "function f(orders: List<Order>): Bool {\n    if orders |> any(lambda order => order.lines |> all(lambda line => line.quantity > 0 and line.price > 1000)) {\n        return true\n    } else if orders |> all(lambda order => order.lines |> any(lambda line => line.quantity > 0 and line.price > 1000)) {\n        return false\n    }\n    return false\n}\n";
        let block_expected = "\
function f(orders: List<Order>): Bool {
    if orders |> any(lambda order =>
        order.lines |> all(lambda line => line.quantity > 0 and line.price > 1000)) {
        return true
    } else if orders |> all(lambda order =>
        order.lines |> any(lambda line => line.quantity > 0 and line.price > 1000)) {
        return false
    }
    return false
}
";
        assert_eq!(fmt(block), block_expected);
        assert_eq!(fmt(block_expected), block_expected);
        // A lambda that is not the last argument keeps the list rule.
        let middle = "function f(lines: List<Line>): Int {\n    return fold(lines, lambda total, line => total + line.price * line.quantity * line.someFactor, initialTotalAmount)\n}\n";
        assert!(fmt(middle).contains("(\n        lines,\n"));
        assert_eq!(fmt(&fmt(middle)), fmt(middle));
    }

    #[test]
    fn if_keeps_its_space_before_a_paren() {
        let text = "function f(xs: List<Int>, p: Int): Bool {\n    if (xs |> at(p)) = 3 {\n        return true\n    } else if (p) = 2 {\n        return true\n    }\n    return false\n}\n";
        assert_eq!(fmt(text), text);
        // So does every other marker word used as a keyword before `(`.
        let words = "function g(a: Option<Int>, n: Int): Int {\n    for each i in (n - n) to (n) {\n        return i\n    }\n    return a else (n + 1)\n}\n";
        assert_eq!(fmt(words), words);
        assert_eq!(
            fmt(
                "function g(a: Option<Int>, n: Int): Int {\n    for each i in(n - n) to(n) {\n        return i\n    }\n    return a else(n + 1)\n}\n"
            ),
            words
        );
    }

    #[test]
    fn lambdas_and_function_types() {
        let text = "function f(a: Int, keep: function(Int, Int): Bool): Int {\n    return a |> g(lambda n, m: Int => n + m) |> h(lambda => 0)\n}\n";
        assert_eq!(fmt(text), text);
        assert_eq!(
            fmt(
                "function f(a: Int, keep: function ( Int,Int ) : Bool): Int {\n    return a |> g(lambda  n ,m:Int=>n + m) |> h(lambda=>0)\n}\n"
            ),
            text
        );
    }

    #[test]
    fn crlf_input_gives_lf_output() {
        assert_eq!(
            fmt("value A {\r\n    a: Int\r\n}\r\n"),
            "value A {\n    a: Int\n}\n"
        );
    }

    /// Regression (2026-12-19): a list holding a literal in an `if` header
    /// was written `if[O { key := "1", }]`, which does not parse.
    #[test]
    fn literal_in_if_header_is_open() {
        let input = "function f(): Bool {\n    if [O { key := \"1\" }] |> isEmpty() {\n        return true\n    } else if x = Money { amount := 2 } {\n        return false\n    }\n    return false\n}\n";
        let expected = "\
function f(): Bool {
    if [
        O {
            key := \"1\"
        }
    ] |> isEmpty() {
        return true
    } else if x = Money {
        amount := 2
    } {
        return false
    }
    return false
}
";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
        // A list without a literal keeps its space after `if`.
        let list = "function f(): Bool {\n    if [1, 2] = [] {\n        return true\n    }\n    return false\n}\n";
        assert_eq!(fmt(list), list);
    }

    /// Regression (PR 6 / 2026-12-19): a grouping `(` after `if` keeps its
    /// space.
    #[test]
    fn grouped_if_condition_keeps_space() {
        let text = "function f(xs: List<Int>, p: Int): Bool {\n    if (xs |> at(p)) = 3 {\n        return true\n    }\n    return false\n}\n";
        assert_eq!(fmt(text), text);
        assert_eq!(fmt(text.replace("if (", "if(").as_str()), text);
    }

    /// Regression (2026-12-19): comments between the items of a list in a
    /// constant moved above the whole constant.
    #[test]
    fn comments_in_constant_stay() {
        let text = "\
// before
constant Questionnaire.audit := Questionnaire { // opening
    questions := [
        // first
        OptionQuestion {
            key := \"1\" // one
        },
        // second
        OptionQuestion {
            key := \"2\"
        }
    ]
    // last
}
";
        assert_eq!(fmt(text), text);
        // A comment in the middle of a line still moves before the construct.
        assert_eq!(
            fmt("function f(): Int {\n    return g(1, // why\n        2)\n}\n"),
            "function f(): Int {\n    // why\n    return g(1, 2)\n}\n"
        );
        assert_eq!(
            fmt(
                "function f(): Money {\n    let z := Money {\n        // the amount\n        amount := 1 // one\n    }\n    return z\n}\n"
            ),
            "function f(): Money {\n    let z := Money {\n        // the amount\n        amount := 1 // one\n    }\n    return z\n}\n"
        );
    }

    /// Regression (2026-12-19): `with { }` and `Name { }` in an action
    /// member and an invariant rule stayed on one line with the
    /// formatter's `,` before `}`, which does not parse.
    #[test]
    fn literals_in_actions_and_rules_are_open() {
        let input = "action Account.move(city: String) {\n    address := address with { city := city }\n    owner := Person { name := \"x\", age := 3 }\n}\n";
        let expected = "\
action Account.move(city: String) {
    address := address with {
        city := city
    }
    owner := Person {
        name := \"x\"
        age := 3
    }
}
";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
        let value = "value V {\n    m: Money\n\n    invariants {\n        notOne: m /= Money { amount := 1 }\n    }\n}\n";
        assert_eq!(
            fmt(value),
            "value V {\n    m: Money\n\n    invariants {\n        notOne: m /= Money {\n            amount := 1\n        }\n    }\n}\n"
        );
    }

    /// Regression (review of PR 25): a comment between the items of a list
    /// of plain values moved above the whole constant; the list is now
    /// written one item per line so the comment stays.
    #[test]
    fn comment_in_plain_list_stays() {
        let input = "constant Numbers.small := Numbers {\n    small := [\n        1, // one\n        // two\n        2\n    ]\n}\n";
        assert_eq!(fmt(input), input);
        // Without comments the list is still laid out by width.
        assert_eq!(
            fmt(
                "constant Numbers.small := Numbers {\n    small := [\n        1,\n        2\n    ]\n}\n"
            ),
            "constant Numbers.small := Numbers {\n    small := [1, 2]\n}\n"
        );
    }

    /// Regression (review of PR 25): the `} else ` before an `else if`
    /// header holding a literal was not counted in its width.
    #[test]
    fn else_if_header_with_literal_counts_prefix() {
        let input = "function f(x: Money): Bool {\n    if x = Money { amount := 1 } {\n        return true\n    } else if someLongFunctionName(argumentNumberOne, argumentNumberTwo, argumentThree, ab) = Money { amount := 1 } {\n        return false\n    }\n    return false\n}\n";
        let out = fmt(input);
        assert!(out.lines().all(|l| l.chars().count() <= WIDTH), "{out}");
        assert!(
            out.contains("    } else if someLongFunctionName(\n"),
            "{out}"
        );
        assert_eq!(fmt(&out), out);
    }
}
