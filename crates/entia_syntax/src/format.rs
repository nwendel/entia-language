//! Canonical formatter (SPEC.md §8). Works on the lossless tree of a file
//! without lexical or syntax diagnostics other than `E0103` (it drops the
//! commas after members); comments are kept (§8.3).

use crate::syntax_kind::{SyntaxElement, SyntaxKind, SyntaxNode, SyntaxToken};

const INDENT: &str = "    ";

/// Formats a file. The caller guarantees the tree has no errors other than
/// `E0103 comma-after-member` and `E0102 old-invariant-form`.
pub fn format(root: &SyntaxNode) -> String {
    let mut out = Writer::default();
    let mut leading = Vec::new();
    let mut after_decl = false;
    let mut newline_seen = true;
    let mut trailing: Option<String> = None;
    let mut rest = Vec::new();
    let uses: Vec<SyntaxNode> = root
        .children()
        .filter(|n| n.kind() == SyntaxKind::UseDecl)
        .collect();
    let mut uses_written = false;
    for element in root.children_with_tokens() {
        match element {
            SyntaxElement::Node(node) if node.kind() == SyntaxKind::UseDecl => {
                // All `use` lines are written once, merged per folder and
                // sorted (SPEC.md §8.2); their comments go before them.
                leading.extend(comments_in(&node));
                if !uses_written {
                    for comment in leading.drain(..) {
                        out.line(0, comment);
                    }
                    write_uses(&mut out, &uses);
                    uses_written = true;
                }
            }
            SyntaxElement::Node(node) => {
                if uses_written && !out.lines.is_empty() {
                    out.blank();
                }
                for comment in leading.drain(..) {
                    out.line(0, comment);
                }
                if node
                    .children_with_tokens()
                    .any(|e| e.kind() == SyntaxKind::LeftBrace)
                {
                    block(&mut out, &node, 0, "", None);
                } else {
                    // A `delete` action has no body: one line (SPEC.md §8.2).
                    for comment in comments_in(&node) {
                        out.line(0, comment);
                    }
                    out.line(0, join(&significant(&SyntaxElement::Node(node.clone()))));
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

/// The `use` lines of a file: one line for a single name of a folder, a
/// block for several; folders and names sorted, each name once.
fn write_uses(out: &mut Writer, uses: &[SyntaxNode]) {
    use std::collections::{BTreeMap, BTreeSet};
    let mut groups: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for node in uses {
        let tokens: Vec<SyntaxToken> = node
            .descendants_with_tokens()
            .filter_map(|e| e.into_token())
            .filter(|t| {
                matches!(
                    t.kind(),
                    SyntaxKind::UpperName
                        | SyntaxKind::LowerName
                        | SyntaxKind::String
                        | SyntaxKind::LeftBrace
                )
            })
            .collect();
        let (folder, names): (Vec<&SyntaxToken>, Vec<&SyntaxToken>) = match tokens
            .iter()
            .position(|t| t.kind() == SyntaxKind::LeftBrace)
        {
            Some(open) => (
                tokens[..open].iter().collect(),
                tokens[open + 1..].iter().collect(),
            ),
            None => match tokens.split_last() {
                Some((last, folder)) => (folder.iter().collect(), vec![last]),
                None => continue,
            },
        };
        let folder: Vec<&str> = folder.iter().map(|t| t.text()).collect();
        let entry = groups.entry(folder.join(".")).or_default();
        entry.extend(names.iter().map(|t| t.text().to_string()));
    }
    let mut previous_block: Option<bool> = None;
    for (folder, names) in groups {
        if names.is_empty() {
            continue;
        }
        let block = names.len() > 1;
        if previous_block.is_some_and(|p| p || block) {
            out.blank();
        }
        if block {
            out.line(0, format!("use {folder} {{"));
            for name in names {
                out.line(1, name);
            }
            out.line(0, "}");
        } else {
            let name = names.into_iter().next().expect("one name");
            out.line(0, format!("use {folder}.{name}"));
        }
        previous_block = Some(block);
    }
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
}

impl Tok {
    fn comma() -> Tok {
        Tok {
            kind: SyntaxKind::Comma,
            text: ",".to_string(),
            operator: false,
            negation: false,
        }
    }
}

/// Significant tokens of a node or token, in order. A member inside a `{ }`
/// gets a `,` after it, to mark where it ends; that `,` is never written at
/// the end of a line (SPEC.md §3, §8.1).
fn significant(element: &SyntaxElement) -> Vec<Tok> {
    let mut out = Vec::new();
    push_significant(element, &mut out);
    out
}

fn push_significant(element: &SyntaxElement, out: &mut Vec<Tok>) {
    match element {
        SyntaxElement::Node(node) => {
            let children: Vec<SyntaxElement> = node.children_with_tokens().collect();
            let mut inside = false;
            for (i, child) in children.iter().enumerate() {
                match child.kind() {
                    SyntaxKind::LeftBrace => inside = true,
                    SyntaxKind::RightBrace => inside = false,
                    _ => {}
                }
                push_significant(child, out);
                if inside && child.as_node().is_some() && !ends_with_comma(out) {
                    let next = children[i + 1..]
                        .iter()
                        .find(|e| !e.kind().is_trivia())
                        .map(|e| e.kind());
                    if next != Some(SyntaxKind::Comma) {
                        out.push(Tok::comma());
                    }
                }
            }
        }
        SyntaxElement::Token(token) if !token.kind().is_trivia() => out.push(tok(token)),
        SyntaxElement::Token(_) => {}
    }
}

fn tok(token: &SyntaxToken) -> Tok {
    let parent = token.parent().map(|n| n.kind());
    Tok {
        kind: token.kind(),
        text: token.text().to_string(),
        operator: parent == Some(SyntaxKind::BinaryExpr),
        negation: parent == Some(SyntaxKind::UnaryExpr) && token.kind() == SyntaxKind::Minus,
    }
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
    for (i, token) in tokens.iter().enumerate() {
        let kind = token.kind;
        // The trailing comma of a parameter list is dropped (§3.2.1).
        // So is the one of a `[ ]` list literal (§7.16.3).
        if kind == Comma
            && tokens
                .get(i + 1)
                .is_some_and(|t| matches!(t.kind, RightParen | RightBracket))
        {
            continue;
        }
        let space = match previous {
            None => false,
            Some(_) if after_negation => false,
            Some(_) if after_operator || token.operator => true,
            Some(LeftParen | LeftAngle | LeftBracket | Dot) => false,
            Some(LeftBrace) if kind == RightBrace => false,
            Some(LowerName | UpperName) if kind == LeftParen => false,
            // `operator "+"(a: Money, b: Money)` (SPEC.md §7.20.2).
            Some(SyntaxKind::String) if kind == LeftParen => false,
            // `function pick<Item: Type>(...)` (SPEC.md §7.22.1).
            Some(RightAngle) if kind == LeftParen => false,
            Some(Comma | ColonEquals | SyntaxKind::Keyword) if kind == LeftBracket => true,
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
        SyntaxKind::Transitions => 2,
        _ => 3,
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
            | SyntaxKind::ActionDecl
            | SyntaxKind::FunctionDecl
            | SyntaxKind::StateDim
            | SyntaxKind::StateCase
            | SyntaxKind::Transitions
            | SyntaxKind::Requires
            | SyntaxKind::FunctionFor
            | SyntaxKind::ForEach
            | SyntaxKind::IfMember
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
    // Every invariant of a body is written in its one `invariants` block,
    // also those in the old form `invariant name { }` (SPEC.md §8.1).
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
            SyntaxKind::Invariant | SyntaxKind::ValueInvariant => {
                rules_at.get_or_insert(rest.len());
                let mut item = item;
                item.leading.extend(comments_in(&item.node));
                rules.push(item);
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
        // A blank line follows a `requires` block (SPEC.md §8.2).
        if after_block || reorder && previous_group.is_some_and(|p| p != g) {
            out.blank();
        }
        after_block = kind == SyntaxKind::Requires;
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
        tokens.push(Tok {
            kind: SyntaxKind::Colon,
            text: ":".to_string(),
            operator: false,
            negation: false,
        });
        if let Some(condition) = rule
            .node
            .children()
            .find(|n| matches!(n.kind(), SyntaxKind::Condition | SyntaxKind::ValueCondition))
        {
            tokens.extend(significant(&SyntaxElement::Node(condition)));
        }
        while ends_with_comma(&tokens) {
            tokens.pop();
        }
        let mut line = join(&tokens);
        if let Some(comment) = rule.trailing {
            line.push(' ');
            line.push_str(&comment);
        }
        out.line(indent + 1, line);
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
    let header = format!("{} ", join(&header));

    let Body {
        items,
        pending,
        open_comment,
    } = body(&children[open + 1..close]);
    let open_suffix = open_comment.map(|c| format!(" {c}")).unwrap_or_default();
    if items.is_empty() && pending.is_empty() && open_suffix.is_empty() {
        // An empty body is open, ready to be filled in (SPEC.md §8.2).
        out.line(indent, format!("{header}{{"));
        out.line(indent, format!("}}{suffix}"));
    } else {
        out.line(indent, format!("{header}{{{open_suffix}"));
        let reorder = matches!(
            node.kind(),
            SyntaxKind::AggregateDecl
                | SyntaxKind::EntityDecl
                | SyntaxKind::ValueDecl
                | SyntaxKind::ShapeDecl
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
        let header = join(&header);
        if prefix.is_empty()
            && clause.is_none()
            && items.is_empty()
            && pending.is_empty()
            && open_suffix.is_empty()
        {
            // An empty body is open, ready to be filled in (SPEC.md §8.2).
            out.line(indent, format!("{header} {{"));
            out.line(indent, format!("}}{suffix}"));
            if let Some(comment) = trailing {
                out.append_to_last(&comment);
            }
            return;
        }
        out.line(indent, format!("{prefix}{header} {{{open_suffix}"));
        members(out, items, pending, indent + 1, false);
        let Some(clause) = clause else {
            break;
        };
        let parts: Vec<SyntaxElement> = clause.children_with_tokens().collect();
        let nested = parts.iter().find_map(|e| match e {
            SyntaxElement::Node(n) if n.kind() == SyntaxKind::IfMember => Some(n.clone()),
            _ => None,
        });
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
    // The supplied fields are the last braces of the member: every token
    // before them is the header, and comments outside them move before it.
    let range = supplies.text_range();
    let mut hoisted = Vec::new();
    let mut header = Vec::new();
    for token in node
        .descendants_with_tokens()
        .filter_map(|e| e.into_token())
    {
        let at = token.text_range();
        if range.contains_range(at) {
            continue;
        }
        if token.kind().is_comment() {
            hoisted.push(comment_text(&token));
        } else if !token.kind().is_trivia() && at.end() <= range.start() {
            header.push(tok(&token));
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
    out.line(indent, format!("{} {{{open_suffix}", join(&header)));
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
        .descendants()
        .find(|n| n.kind() == SyntaxKind::Supplies)
    {
        supplies_block(out, &item.node, &supplies, indent, item.trailing);
    } else {
        for comment in comments_in(&item.node) {
            out.line(indent, comment);
        }
        let mut tokens = significant(&SyntaxElement::Node(item.node.clone()));
        if !ends_with_comma(&tokens) {
            tokens.push(Tok::comma());
        }
        let open_literals = matches!(
            item.node.kind(),
            SyntaxKind::FunctionLet
                | SyntaxKind::FunctionVar
                | SyntaxKind::FunctionAssign
                | SyntaxKind::FunctionResult
                | SyntaxKind::LetMember
                | SyntaxKind::CallMember
        );
        let mut lines = if open_literals {
            literal_lines(&tokens)
        } else {
            vec![(0, join(&tokens))]
        };
        // A member ends at the end of its line: the `,` that closes each
        // member inside the formatter's token stream is not written (§3).
        for (_, line) in &mut lines {
            if line.ends_with(',') {
                line.pop();
            }
        }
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
fn literal_lines(tokens: &[Tok]) -> Vec<(usize, String)> {
    use SyntaxKind::{
        Comma, LeftBrace, LeftBracket, LeftParen, RightBrace, RightBracket, RightParen,
    };
    let mut lines = Vec::new();
    let mut current: Vec<Tok> = Vec::new();
    // The open brackets around the current token; the depth of a line is
    // the number of `{` among those open where it starts.
    let mut open: Vec<SyntaxKind> = Vec::new();
    let mut depth = 0;
    let braces = |open: &[SyntaxKind]| open.iter().filter(|k| **k == LeftBrace).count();
    for token in tokens {
        match token.kind {
            LeftBrace => {
                current.push(token.clone());
                lines.push((depth, join(&current)));
                current.clear();
                open.push(LeftBrace);
                depth = braces(&open);
            }
            RightBrace => {
                if !current.is_empty() {
                    lines.push((depth, join(&current)));
                    current.clear();
                }
                open.pop();
                depth = braces(&open);
                current.push(token.clone());
            }
            Comma if open.last() == Some(&LeftBrace) => {
                current.push(token.clone());
                lines.push((depth, join(&current)));
                current.clear();
            }
            kind => {
                match kind {
                    LeftParen | LeftBracket => open.push(kind),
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
        lines.push((depth, join(&current)));
    }
    lines
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse_source;

    fn fmt_dropping_commas(text: &str) -> String {
        parse_source("T.entia", text.as_bytes())
            .formatted()
            .expect("only commas after members")
    }

    /// Formats `text`; commas after members (`E0103`, the old syntax) are
    /// the only diagnostics allowed in it, and the result has none.
    fn fmt(text: &str) -> String {
        let parsed = parse_source("T.entia", text.as_bytes());
        assert!(
            parsed.diagnostics.iter().all(|d| d.code == "E0103"),
            "{:?}",
            parsed.diagnostics
        );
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
        let input = "aggregate  Order{invariants{ab:not(s is A|B),},transitions{s:A->B when t is C,}\ns :state{A{},B{x:List< Int >,y:Int,},},n:String unique\nt: state {C{},},}";
        let expected = "\
aggregate Order {
    n: String unique

    s: state {
        A {
        }
        B {
            x: List<Int>
            y: Int
        }
    }
    t: state {
        C {
        }
    }

    transitions {
        s: A -> B when t is C
    }

    invariants {
        ab: not (s is A | B)
    }
}
";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
    }

    #[test]
    fn functions_and_expressions() {
        let input = "function  demo ( a:Int,b : Money ,) :Money{let x:=a+2*-3-( 1 )\n\
            let ok := not x=1 and a<=3 or b . amount<>2 implies x<a,let l:=[ 1,2, ] = []\n\
            return add (b,Money{amount:=1,currency:=\"SEK\"})with{amount:=-12.50}}";
        let expected = "\
function demo(a: Int, b: Money): Money {
    let x := a + 2 * -3 - (1)
    let ok := not x = 1 and a <= 3 or b.amount <> 2 implies x < a
    let l := [1, 2] = []
    return add(b, Money {
        amount := 1
        currency := \"SEK\"
    }) with {
        amount := -12.50
    }
}
";
        assert_eq!(fmt_dropping_commas(input), expected);
        assert_eq!(fmt(expected), expected);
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
        let input = "function f(n:Int):Int{if n<0{return 0,}else if n=0{let one:=1,return one,}\
            else{return Money{amount:=1,}.amount,},}";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
    }

    #[test]
    fn several_names_get_values() {
        assert_eq!(
            fmt("function f():Int{var a,b:=1,2,let c,d:=a,b,a,b:=b,a+b,return a,}"),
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
        let input = "function f(n:Int):Int{var x:=0,for each k in 1 to n{invariants{fine:x>=0,more:true,},x:=x+k,},for each k in 1 to 2{},return x,}";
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
            fmt("value Money{invariants{notNegative:amount>=0,},amount:Decimal,}"),
            expected
        );
        // The old form is rewritten, and the rules of a body share one
        // block (SPEC.md §8.1).
        assert_eq!(
            fmt_rewritten("value Money{invariant notNegative{amount>=0,},amount:Decimal,}"),
            expected
        );
        assert_eq!(
            fmt_rewritten(
                "aggregate T {\n    invariant one { s is A, } // why\n    s: state { A {}, }\n    \
                 // two\n    invariants {\n        two: s is A\n    }\n}\n"
            ),
            "aggregate T {\n    s: state {\n        A {\n        }\n    }\n\n    invariants {\n        \
             one: s is A // why\n        // two\n        two: s is A\n    }\n}\n"
        );
        assert_eq!(
            fmt_rewritten(
                "function f(n: Int): Int {\n    for each k in 1 to n {\n        invariant fine { true, }\n    \
                 }\n    return n\n}\n"
            ),
            "function f(n: Int): Int {\n    for each k in 1 to n {\n        invariants {\n            \
             fine: true\n        }\n    }\n    return n\n}\n"
        );
        let function = "function f(a: Int): Int {\n    requires {\n        low: a > 0\n        high: a < 9\n    }\n\n    return a\n}\n";
        assert_eq!(
            fmt("function f(a:Int):Int{requires{low:a>0,high:a<9,},return a,}"),
            function
        );
        assert_eq!(
            fmt_dropping_commas("function f(a:Int):Int{requires{low:a>0\nhigh:a<9\n}\nreturn a,}"),
            function
        );
    }

    #[test]
    fn shapes() {
        let expected = "shape Named {\n    name: String\n}\n";
        assert_eq!(fmt("shape  Named{name:String,}"), expected);
        assert_eq!(fmt("shape Nothing {}"), "shape Nothing {\n}\n");
    }

    #[test]
    fn empty_bodies() {
        assert_eq!(fmt("value A{}"), "value A {\n}\n");
        assert_eq!(
            fmt("aggregate A{transitions{},}"),
            "aggregate A {\n    transitions {\n    }\n}\n"
        );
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
        let input = "aggregate T {\n    // about s\n    s: state { A {}, }\n    // about n\n    n: Int\n}\n";
        let expected = "aggregate T {\n    // about n\n    n: Int\n\n    // about s\n    s: state {\n        A {\n        }\n    }\n}\n";
        assert_eq!(fmt(input), expected);
    }

    #[test]
    fn header_comments_are_hoisted() {
        let input = "aggregate T {\n    s: // why\n    state { A {}, } // after s\n}\n";
        let expected = "aggregate T {\n    // why\n    s: state {\n        A {\n        }\n    } // after s\n}\n";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
    }

    #[test]
    fn actions() {
        let input = "action  Order.confirm ( by :User , n:List< Int >, ) when s is A|B{s:A->C{f:=by,},n:=m,lines . append ( line ),}";
        let expected = "\
action Order.confirm(by: User, n: List<Int>) when s is A | B {
    s: A -> C {
        f := by
    }
    n := m
    lines.append(line)
}
";
        assert_eq!(fmt(input), expected);
        assert_eq!(fmt(expected), expected);
        assert_eq!(
            fmt("action O.purge( )delete when not(s is A)"),
            "action O.purge() delete when not (s is A)\n"
        );
        assert_eq!(
            fmt("action O.place(c:C)new{c:=c,s:A{x:=c,},t:B,}"),
            "action O.place(c: C) new {\n    c := c\n    s: A {\n        x := c\n    }\n    t: B\n}\n"
        );
        assert_eq!(fmt("action O.touch() {}"), "action O.touch() {\n}\n");
        assert_eq!(
            fmt("// c\naction O.d() delete // after\n"),
            "// c\naction O.d() delete // after\n"
        );
    }

    #[test]
    fn lines_logic_and_failure() {
        let input = "action  Order.ship( id:String )fails A|B when no lines . status is Open{lines [ id ] . status:Open->Picked{by:=id,},lines[id].n:=id,for each line in lines where line.status is Picked{line.status:Picked->Shipped,if line.status is Open{fail A{lineId:=line . lineId,by:=id,},},},if all lines.status is Shipped{s:A->B,}else if s is C{fail B,}else{},if s is A{},lines.remove(id),}";
        let expected = "\
action Order.ship(id: String) fails A | B when no lines.status is Open {
    lines[id].status: Open -> Picked {
        by := id
    }
    lines[id].n := id
    for each line in lines where line.status is Picked {
        line.status: Picked -> Shipped
        if line.status is Open {
            fail A {
                lineId := line.lineId
                by := id
            }
        }
    }
    if all lines.status is Shipped {
        s: A -> B
    } else if s is C {
        fail B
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
            fmt("value L{s:state{A{},},id:String key,}"),
            "value L {\n    id: String key\n\n    s: state {\n        A {\n        }\n    }\n}\n"
        );
    }

    #[test]
    fn comments_in_if_chains_are_kept() {
        let input = "action O.a() {\n    // before\n    if s is A { // open\n        // inner\n        fail X // why\n    } // after then\n    else // dangling\n    if s is B {\n    } else { // last\n        t: A -> B\n        // end\n    } // done\n}\n";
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

    /// Formats a text whose only errors are old invariant forms.
    fn fmt_rewritten(text: &str) -> String {
        let parsed = parse_source("T.entia", text.as_bytes());
        assert!(
            parsed.diagnostics.iter().any(|d| d.code == "E0102")
                && parsed
                    .diagnostics
                    .iter()
                    .all(|d| d.code == "E0102" || d.code == "E0103"),
            "{:?}",
            parsed.diagnostics
        );
        let once = parsed.formatted().expect("E0102 only");
        let reparsed = parse_source("T.entia", once.as_bytes());
        assert!(reparsed.diagnostics.is_empty(), "{once}");
        assert_eq!(fmt(&once), once);
        once
    }

    fn fmt_missing_commas(text: &str) -> String {
        let parsed = parse_source("T.entia", text.as_bytes());
        assert!(!parsed.diagnostics.is_empty(), "expected E0103");
        assert!(
            parsed.diagnostics.iter().all(|d| d.code == "E0103"),
            "{:?}",
            parsed.diagnostics
        );
        let once = parsed.formatted().expect("E0103 only");
        let reparsed = parse_source("T.entia", once.as_bytes());
        assert!(reparsed.diagnostics.is_empty(), "{once}");
        once
    }

    #[test]
    fn commas_after_members_are_dropped() {
        assert_eq!(
            fmt_missing_commas("value Money { amount: Int, currency: String, }\n"),
            "value Money {\n    amount: Int\n    currency: String\n}\n"
        );
        assert_eq!(
            fmt_missing_commas(
                "entity Parcel {\n    parcelId: Int key,\n    status: state {\n        Packed {\n            weight: Int,\n            size: Int,\n        },\n        Sent {},\n    },\n}\n"
            ),
            "entity Parcel {\n    parcelId: Int key\n\n    status: state {\n        Packed {\n            weight: Int\n            size: Int\n        }\n        Sent {\n        }\n    }\n}\n"
        );
        assert_eq!(
            fmt_missing_commas(
                "aggregate Order {\n    s: state { A {}, B { x: Int } },\n    invariants { i: s is A }\n}\n"
            ),
            "aggregate Order {\n    s: state {\n        A {\n        }\n        B {\n            x: Int\n        }\n    }\n\n    invariants {\n        i: s is A\n    }\n}\n"
        );
        assert_eq!(
            fmt_missing_commas(
                "action Order.ship(at: String) {\n    if all lines.status is Picked { s: A -> B { at := at } },\n    for each l in lines { l.status: Picked -> Shipped },\n}\n"
            ),
            "action Order.ship(at: String) {\n    if all lines.status is Picked {\n        s: A -> B {\n            at := at\n        }\n    }\n    for each l in lines {\n        l.status: Picked -> Shipped\n    }\n}\n"
        );
    }

    #[test]
    fn list_literal_after_assignment_keeps_its_space() {
        let text = "command demo() {\n    let o := O.create([L {\n        id := \"a\"\n        notes := [\"x\"]\n    }, L {\n        id := \"b\"\n        notes := []\n    }])\n}\n";
        assert_eq!(fmt(text), text);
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
    fn crlf_input_gives_lf_output() {
        assert_eq!(
            fmt("value A {\r\n    a: Int,\r\n}\r\n"),
            "value A {\n    a: Int\n}\n"
        );
    }
}
