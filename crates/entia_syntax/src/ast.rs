//! Lowering from the lossless syntax tree to a small owned AST for the
//! checker. `Error` nodes (members with a syntax error) are dropped here, and
//! the places where something was dropped are recorded so the checker can
//! collapse cascades (SPEC.md §10.1).

use crate::syntax_kind::{SyntaxKind, SyntaxNode, SyntaxToken};
use entia_diagnostics::{Position, Span};
use rowan::TextSize;

/// Byte offset to line/column (columns count Unicode scalar values).
pub struct LineIndex<'a> {
    text: &'a str,
    line_starts: Vec<usize>,
}

impl<'a> LineIndex<'a> {
    pub fn new(text: &'a str) -> Self {
        let mut line_starts = vec![0];
        line_starts.extend(text.match_indices('\n').map(|(i, _)| i + 1));
        LineIndex { text, line_starts }
    }

    pub fn position(&self, offset: TextSize) -> Position {
        let offset = usize::from(offset);
        let line = self.line_starts.partition_point(|&s| s <= offset) - 1;
        let column = self.text[self.line_starts[line]..offset].chars().count();
        Position {
            line: line as u32 + 1,
            column: column as u32 + 1,
        }
    }

    pub fn span(&self, range: rowan::TextRange) -> Span {
        Span {
            start: self.position(range.start()),
            end: self.position(range.end()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Name {
    pub text: String,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DeclKind {
    Value,
    Entity,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeRef {
    pub name: Name,
    /// `Some` when `<...>` was written, even if empty.
    pub args: Option<Vec<TypeRef>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Field {
    pub name: Name,
    pub ty: TypeRef,
    /// The span of the `unique` keyword, when present.
    pub unique: Option<Span>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateCase {
    pub name: Name,
    pub fields: Vec<Field>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dimension {
    pub name: Name,
    pub states: Vec<StateCase>,
    /// A state of this dimension had a syntax error and was dropped.
    pub has_broken_states: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    Is { dimension: Name, states: Vec<Name> },
    Literal(bool),
    Not(Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    Implies(Box<Expr>, Box<Expr>),
}

impl Expr {
    /// Every `is` atom, in source order.
    pub fn atoms(&self) -> Vec<(&Name, &[Name])> {
        let mut out = Vec::new();
        self.collect_atoms(&mut out);
        out
    }

    fn collect_atoms<'a>(&'a self, out: &mut Vec<(&'a Name, &'a [Name])>) {
        match self {
            Expr::Is { dimension, states } => out.push((dimension, states)),
            Expr::Literal(_) => {}
            Expr::Not(e) => e.collect_atoms(out),
            Expr::And(a, b) | Expr::Or(a, b) | Expr::Implies(a, b) => {
                a.collect_atoms(out);
                b.collect_atoms(out);
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Transition {
    pub dimension: Name,
    pub sources: Vec<Name>,
    pub target: Name,
    pub guard: Option<Expr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TransitionsBlock {
    pub keyword: Span,
    /// The whole member, its trailing comma included.
    pub span: Span,
    pub transitions: Vec<Transition>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Invariant {
    pub name: Name,
    pub expr: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Decl {
    pub kind: DeclKind,
    /// `None` when the name had a syntax error (the declaration is then not
    /// declared, SPEC.md §3.4).
    pub name: Option<Name>,
    pub fields: Vec<Field>,
    pub dimensions: Vec<Dimension>,
    pub transitions: Vec<TransitionsBlock>,
    pub invariants: Vec<Invariant>,
    /// Some member had a syntax error and was dropped.
    pub has_broken_members: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ActionKind {
    Change,
    New,
    Delete,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    pub name: Name,
    pub ty: TypeRef,
}

/// `field: param`: a supplied state field, or a field set by a `new` action.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldInit {
    pub field: Name,
    pub param: Name,
}

/// `d: A | B -> C { field: param, }` (SPEC.md §7.12.3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Move {
    pub dimension: Name,
    pub sources: Vec<Name>,
    pub target: Name,
    pub supplies: Vec<FieldInit>,
    /// A supplied field had a syntax error and was dropped.
    pub has_broken_supplies: bool,
}

/// A field edit of a change action (SPEC.md §7.12.2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FieldEdit {
    /// `field = param`
    Assign { field: Name, param: Name },
    /// `field.operation(param)`
    List {
        field: Name,
        operation: Name,
        param: Name,
    },
}

impl FieldEdit {
    pub fn field(&self) -> &Name {
        match self {
            FieldEdit::Assign { field, .. } | FieldEdit::List { field, .. } => field,
        }
    }
}

/// `name(arg, ...)`: a call of a private action (SPEC.md §7.13.2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Call {
    pub name: Name,
    pub args: Vec<Name>,
    /// The whole call, from the name to `)`.
    pub span: Span,
}

/// A member of a change action's body, as an index into `Action::moves`,
/// `edits` or `calls`. `Action::members` keeps the body order, which is the
/// expansion order of SPEC.md §7.13.3.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Member {
    Move(usize),
    Edit(usize),
    Call(usize),
}

/// `d: State { field: param, }` in a `new` action (SPEC.md §7.12.4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StartState {
    pub dimension: Name,
    pub state: Name,
    pub supplies: Vec<FieldInit>,
    pub has_broken_supplies: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Action {
    pub entity: Name,
    pub name: Name,
    /// The span of `Entity.name`.
    pub dotted: Span,
    /// The `private` marker of a helper action (SPEC.md §7.13).
    pub private: Option<Span>,
    pub params: Vec<Param>,
    pub kind: ActionKind,
    pub guard: Option<Expr>,
    pub moves: Vec<Move>,
    pub edits: Vec<FieldEdit>,
    /// Calls of private actions (change actions only).
    pub calls: Vec<Call>,
    /// The moves, edits and calls in body order.
    pub members: Vec<Member>,
    /// Fields set by a `new` action.
    pub inits: Vec<FieldInit>,
    pub starts: Vec<StartState>,
    /// A body member had a syntax error and was dropped.
    pub has_broken_members: bool,
}

impl Action {
    pub fn dotted_name(&self) -> String {
        format!("{}.{}", self.entity.text, self.name.text)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SourceFile {
    pub decl: Option<Decl>,
    /// An action whose header parsed (SPEC.md §3.3).
    pub action: Option<Action>,
    /// The name of a reserved-kind declaration (SPEC.md §9), if any.
    pub unsupported_name: Option<String>,
}

pub fn lower(root: &SyntaxNode, text: &str) -> SourceFile {
    let index = LineIndex::new(text);
    let lower = Lower { index: &index };
    let mut file = SourceFile::default();
    for node in root.children() {
        match node.kind() {
            SyntaxKind::ValueDecl if file.decl.is_none() => {
                file.decl = Some(lower.decl(&node, DeclKind::Value))
            }
            SyntaxKind::EntityDecl if file.decl.is_none() => {
                file.decl = Some(lower.decl(&node, DeclKind::Entity))
            }
            SyntaxKind::ActionDecl if file.decl.is_none() && file.action.is_none() => {
                file.action = lower.action(&node)
            }
            SyntaxKind::UnsupportedDecl => {
                file.unsupported_name = tokens(&node)
                    .find(|t| matches!(t.kind(), SyntaxKind::UpperName | SyntaxKind::LowerName))
                    .map(|t| t.text().to_string());
            }
            _ => {}
        }
    }
    file
}

fn tokens(node: &SyntaxNode) -> impl Iterator<Item = SyntaxToken> {
    node.children_with_tokens()
        .filter_map(|element| element.into_token())
}

struct Lower<'a> {
    index: &'a LineIndex<'a>,
}

impl Lower<'_> {
    fn name(&self, node: &SyntaxNode, kind: SyntaxKind) -> Option<Name> {
        tokens(node)
            .find(|t| t.kind() == kind)
            .map(|t| self.token_name(&t))
    }

    fn token_name(&self, token: &SyntaxToken) -> Name {
        Name {
            text: token.text().to_string(),
            span: self.index.span(token.text_range()),
        }
    }

    fn decl(&self, node: &SyntaxNode, kind: DeclKind) -> Decl {
        let mut decl = Decl {
            kind,
            name: self.name(node, SyntaxKind::UpperName),
            fields: Vec::new(),
            dimensions: Vec::new(),
            transitions: Vec::new(),
            invariants: Vec::new(),
            has_broken_members: false,
        };
        for child in node.children() {
            match child.kind() {
                SyntaxKind::Field => decl.fields.extend(self.field(&child)),
                SyntaxKind::StateDim => decl.dimensions.extend(self.dimension(&child)),
                SyntaxKind::Transitions => decl.transitions.push(self.transitions(&child)),
                SyntaxKind::Invariant => decl.invariants.extend(self.invariant(&child)),
                SyntaxKind::Error => decl.has_broken_members = true,
                _ => {}
            }
        }
        decl
    }

    fn action(&self, node: &SyntaxNode) -> Option<Action> {
        if node.children().any(|n| n.kind() == SyntaxKind::Error)
            && !node.children().any(|n| n.kind() == SyntaxKind::ParamList)
        {
            return None;
        }
        let entity = self.name(node, SyntaxKind::UpperName)?;
        let name = self.name(node, SyntaxKind::LowerName)?;
        let params = node
            .children()
            .find(|n| n.kind() == SyntaxKind::ParamList)?
            .children()
            .filter(|n| n.kind() == SyntaxKind::Param)
            .map(|n| {
                Some(Param {
                    name: self.name(&n, SyntaxKind::LowerName)?,
                    ty: self.type_ref(&n.children().find(|c| c.kind() == SyntaxKind::Type)?)?,
                })
            })
            .collect::<Option<Vec<_>>>()?;
        let kind = match node
            .children()
            .find(|n| n.kind() == SyntaxKind::Marker)
            .and_then(|m| tokens(&m).next())
        {
            Some(t) if t.text() == "new" => ActionKind::New,
            Some(_) => ActionKind::Delete,
            None => ActionKind::Change,
        };
        let guard = match node.children().find(|n| n.kind() == SyntaxKind::Guard) {
            Some(guard) => Some(self.expr(&guard.children().find(|n| n.kind().is_expr())?)?),
            None => None,
        };
        let private = node
            .children()
            .find(|n| n.kind() == SyntaxKind::PrivateMarker)
            .map(|n| self.index.span(n.text_range()));
        let mut action = Action {
            dotted: Span {
                start: entity.span.start,
                end: name.span.end,
            },
            entity,
            name,
            private,
            params,
            kind,
            guard,
            moves: Vec::new(),
            edits: Vec::new(),
            calls: Vec::new(),
            members: Vec::new(),
            inits: Vec::new(),
            starts: Vec::new(),
            has_broken_members: false,
        };
        for child in node.children() {
            match child.kind() {
                SyntaxKind::Move => {
                    let names: Vec<SyntaxToken> = tokens(&child)
                        .filter(|t| t.kind() == SyntaxKind::UpperName)
                        .collect();
                    let (supplies, broken) = self.supplies(&child);
                    let before = action.moves.len();
                    action.moves.extend((|| {
                        Some(Move {
                            dimension: self.name(&child, SyntaxKind::LowerName)?,
                            sources: self.state_set(
                                &child
                                    .children()
                                    .find(|n| n.kind() == SyntaxKind::StateSet)?,
                            ),
                            target: self.token_name(names.last()?),
                            supplies,
                            has_broken_supplies: broken,
                        })
                    })());
                    if action.moves.len() > before {
                        action.members.push(Member::Move(before));
                    }
                }
                SyntaxKind::Call if kind == ActionKind::Change => {
                    let names: Vec<Name> = self.lower_names(&child);
                    let significant: Vec<SyntaxToken> =
                        tokens(&child).filter(|t| !t.kind().is_trivia()).collect();
                    if let (Some((name, args)), Some(first), Some(last)) =
                        (names.split_first(), significant.first(), significant.last())
                    {
                        action.members.push(Member::Call(action.calls.len()));
                        action.calls.push(Call {
                            name: name.clone(),
                            args: args.to_vec(),
                            span: Span {
                                start: self.index.span(first.text_range()).start,
                                end: self.index.span(last.text_range()).end,
                            },
                        });
                    }
                }
                SyntaxKind::Assign => {
                    let names: Vec<Name> = self.lower_names(&child);
                    if let [field, param] = names.as_slice() {
                        action.members.push(Member::Edit(action.edits.len()));
                        action.edits.push(FieldEdit::Assign {
                            field: field.clone(),
                            param: param.clone(),
                        });
                    }
                }
                SyntaxKind::ListEdit => {
                    let names: Vec<Name> = self.lower_names(&child);
                    if let [field, operation, param] = names.as_slice() {
                        action.members.push(Member::Edit(action.edits.len()));
                        action.edits.push(FieldEdit::List {
                            field: field.clone(),
                            operation: operation.clone(),
                            param: param.clone(),
                        });
                    }
                }
                SyntaxKind::FieldInit => action.inits.extend(self.field_init(&child)),
                SyntaxKind::StartState => {
                    let (supplies, broken) = self.supplies(&child);
                    action.starts.extend((|| {
                        Some(StartState {
                            dimension: self.name(&child, SyntaxKind::LowerName)?,
                            state: self.name(&child, SyntaxKind::UpperName)?,
                            supplies,
                            has_broken_supplies: broken,
                        })
                    })());
                }
                SyntaxKind::Error => action.has_broken_members = true,
                _ => {}
            }
        }
        Some(action)
    }

    fn lower_names(&self, node: &SyntaxNode) -> Vec<Name> {
        tokens(node)
            .filter(|t| t.kind() == SyntaxKind::LowerName)
            .map(|t| self.token_name(&t))
            .collect()
    }

    fn field_init(&self, node: &SyntaxNode) -> Option<FieldInit> {
        match self.lower_names(node).as_slice() {
            [field, param] => Some(FieldInit {
                field: field.clone(),
                param: param.clone(),
            }),
            _ => None,
        }
    }

    /// The supplied fields of a move or start state, and whether one broke.
    fn supplies(&self, node: &SyntaxNode) -> (Vec<FieldInit>, bool) {
        let Some(supplies) = node.children().find(|n| n.kind() == SyntaxKind::Supplies) else {
            return (Vec::new(), false);
        };
        let mut out = Vec::new();
        let mut broken = false;
        for child in supplies.children() {
            match child.kind() {
                SyntaxKind::FieldInit => out.extend(self.field_init(&child)),
                SyntaxKind::Error => broken = true,
                _ => {}
            }
        }
        (out, broken)
    }

    fn field(&self, node: &SyntaxNode) -> Option<Field> {
        let unique = tokens(node)
            .find(|t| t.kind() == SyntaxKind::Keyword && t.text() == "unique")
            .map(|t| self.index.span(t.text_range()));
        Some(Field {
            name: self.name(node, SyntaxKind::LowerName)?,
            ty: self.type_ref(&node.children().find(|n| n.kind() == SyntaxKind::Type)?)?,
            unique,
        })
    }

    fn type_ref(&self, node: &SyntaxNode) -> Option<TypeRef> {
        let args = node
            .children()
            .find(|n| n.kind() == SyntaxKind::TypeArgs)
            .map(|args| {
                args.children()
                    .filter(|n| n.kind() == SyntaxKind::Type)
                    .filter_map(|n| self.type_ref(&n))
                    .collect()
            });
        Some(TypeRef {
            name: self.name(node, SyntaxKind::UpperName)?,
            args,
        })
    }

    fn dimension(&self, node: &SyntaxNode) -> Option<Dimension> {
        let mut dimension = Dimension {
            name: self.name(node, SyntaxKind::LowerName)?,
            states: Vec::new(),
            has_broken_states: false,
        };
        for child in node.children() {
            match child.kind() {
                SyntaxKind::StateCase => {
                    if let Some(name) = self.name(&child, SyntaxKind::UpperName) {
                        let fields = child
                            .children()
                            .filter(|n| n.kind() == SyntaxKind::Field)
                            .filter_map(|n| self.field(&n))
                            .collect();
                        dimension.states.push(StateCase { name, fields });
                    }
                }
                SyntaxKind::Error => dimension.has_broken_states = true,
                _ => {}
            }
        }
        Some(dimension)
    }

    fn transitions(&self, node: &SyntaxNode) -> TransitionsBlock {
        let keyword = tokens(node)
            .find(|t| t.kind() == SyntaxKind::Keyword)
            .map(|t| self.index.span(t.text_range()))
            .unwrap_or_else(|| self.index.span(node.text_range()));
        TransitionsBlock {
            keyword,
            span: self.index.span(node.text_range()),
            transitions: node
                .children()
                .filter(|n| n.kind() == SyntaxKind::Transition)
                .filter_map(|n| self.transition(&n))
                .collect(),
        }
    }

    fn state_set(&self, node: &SyntaxNode) -> Vec<Name> {
        tokens(node)
            .filter(|t| t.kind() == SyntaxKind::UpperName)
            .map(|t| self.token_name(&t))
            .collect()
    }

    fn transition(&self, node: &SyntaxNode) -> Option<Transition> {
        let sources = self.state_set(&node.children().find(|n| n.kind() == SyntaxKind::StateSet)?);
        let guard = match node.children().find(|n| n.kind() == SyntaxKind::Guard) {
            Some(guard) => Some(self.expr(&guard.children().find(|n| n.kind().is_expr())?)?),
            None => None,
        };
        Some(Transition {
            dimension: self.name(node, SyntaxKind::LowerName)?,
            sources,
            target: self.name(node, SyntaxKind::UpperName)?,
            guard,
        })
    }

    fn invariant(&self, node: &SyntaxNode) -> Option<Invariant> {
        let condition = node
            .children()
            .find(|n| n.kind() == SyntaxKind::Condition)?;
        Some(Invariant {
            name: self.name(node, SyntaxKind::LowerName)?,
            expr: self.expr(&condition.children().find(|n| n.kind().is_expr())?)?,
        })
    }

    fn expr(&self, node: &SyntaxNode) -> Option<Expr> {
        let mut operands = node.children().filter(|n| n.kind().is_expr());
        let mut binary = |make: fn(Box<Expr>, Box<Expr>) -> Expr| -> Option<Expr> {
            let a = self.expr(&operands.next()?)?;
            let b = self.expr(&operands.next()?)?;
            Some(make(Box::new(a), Box::new(b)))
        };
        Some(match node.kind() {
            SyntaxKind::IsExpr => Expr::Is {
                dimension: self.name(node, SyntaxKind::LowerName)?,
                states: self
                    .state_set(&node.children().find(|n| n.kind() == SyntaxKind::StateSet)?),
            },
            SyntaxKind::LiteralExpr => Expr::Literal(tokens(node).any(|t| t.text() == "true")),
            SyntaxKind::ParenExpr => return self.expr(&operands.next()?),
            SyntaxKind::NotExpr => Expr::Not(Box::new(self.expr(&operands.next()?)?)),
            SyntaxKind::AndExpr => binary(Expr::And)?,
            SyntaxKind::OrExpr => binary(Expr::Or)?,
            SyntaxKind::ImpliesExpr => binary(Expr::Implies)?,
            _ => return None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse_source;

    fn lower_text(text: &str) -> SourceFile {
        let parsed = parse_source("T.entia", text.as_bytes());
        lower(&parsed.syntax(), &parsed.text)
    }

    #[test]
    fn line_index_counts_scalar_values() {
        let index = LineIndex::new("ab\nå x\n");
        assert_eq!(
            index.position(TextSize::from(6)),
            Position { line: 2, column: 3 }
        );
        assert_eq!(
            index.position(TextSize::from(8)),
            Position { line: 3, column: 1 }
        );
    }

    #[test]
    fn lowers_an_entity() {
        let file = lower_text(
            "entity Order {\n    n: List<Int> unique,\n    s: state { A {}, B { x: Int, }, },\n    transitions { s: A | B -> B when not (t is C) and true, },\n    invariant ij { s is A implies false, },\n}\n",
        );
        let decl = file.decl.unwrap();
        assert_eq!(decl.kind, DeclKind::Entity);
        assert_eq!(decl.name.unwrap().text, "Order");
        assert_eq!(decl.fields[0].ty.args.as_ref().unwrap()[0].name.text, "Int");
        assert!(decl.fields[0].unique.is_some());
        assert_eq!(decl.dimensions[0].states[1].fields[0].name.text, "x");
        let t = &decl.transitions[0].transitions[0];
        assert_eq!(t.sources.len(), 2);
        assert_eq!(t.target.text, "B");
        let guard = t.guard.as_ref().unwrap();
        assert!(matches!(guard, Expr::And(a, _) if matches!(**a, Expr::Not(_))));
        assert_eq!(guard.atoms()[0].0.text, "t");
        assert!(matches!(decl.invariants[0].expr, Expr::Implies(_, _)));
        assert!(!decl.has_broken_members);
    }

    #[test]
    fn broken_members_are_dropped_and_recorded() {
        let file =
            lower_text("entity T {\n    a Int,\n    s: state { A {}, b {}, },\n    c: Int,\n}");
        let decl = file.decl.unwrap();
        assert!(decl.has_broken_members);
        assert_eq!(decl.fields.len(), 1);
        assert!(decl.dimensions[0].has_broken_states);
        assert_eq!(decl.dimensions[0].states.len(), 1);
    }

    #[test]
    fn wrong_class_name_is_not_declared() {
        assert_eq!(
            lower_text("value money { a: Int, }").decl.unwrap().name,
            None
        );
    }

    #[test]
    fn lowers_actions() {
        let file = lower_text(
            "action Order.confirm(by: User) when p is A {\n    s: A | B -> C { f: by, },\n    n = by,\n    lines.append(by),\n}\n",
        );
        let a = file.action.unwrap();
        assert_eq!(a.dotted_name(), "Order.confirm");
        assert_eq!(a.kind, ActionKind::Change);
        assert_eq!(a.params[0].ty.name.text, "User");
        assert!(a.guard.is_some());
        assert_eq!(a.moves[0].sources.len(), 2);
        assert_eq!(a.moves[0].target.text, "C");
        assert_eq!(a.moves[0].supplies[0].param.text, "by");
        assert_eq!(a.edits.len(), 2);
        assert!(
            matches!(&a.edits[1], FieldEdit::List { operation, .. } if operation.text == "append")
        );
        let file = lower_text("action Order.place(c: C) new { c: c, s: A { x: c, }, }");
        let a = file.action.unwrap();
        assert_eq!(a.kind, ActionKind::New);
        assert_eq!(a.inits[0].field.text, "c");
        assert_eq!(a.starts[0].state.text, "A");
        let a = lower_text("action Order.purge() delete when s is A")
            .action
            .unwrap();
        assert_eq!(a.kind, ActionKind::Delete);
        assert!(lower_text("action Order.Purge() delete").action.is_none());
    }

    #[test]
    fn unsupported_declaration_name() {
        let file = lower_text("event OrderPlaced { }");
        assert_eq!(file.unsupported_name.as_deref(), Some("OrderPlaced"));
        assert!(file.decl.is_none());
    }
}
