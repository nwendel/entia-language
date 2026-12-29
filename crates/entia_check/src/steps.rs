//! What a command does, one step at a time, in the order it is written
//! (SPEC.md §7.26.4).
//!
//! A call of an operation or of a command, and `try`, stand in any
//! expression. Each is a step: here it gets a `let` of its own in front of
//! the statement it is in, with a name no program can write, and the
//! expression reads that name. So after this every such call is the whole
//! value of a `let` or a statement of its own, and nothing else knows that
//! it was written elsewhere. What is only computed is no step; where one is
//! read after it, it is computed in front of that one.
//!
//! The same is done with what a command hands to an operation that takes it
//! over (SPEC.md §7.16.3): the aggregate of a store's `insert`, what a
//! deletion gave to its `delete`, and the `Unidentified<...>` of
//! `withIdentity`. So is the aggregate an action is called on. Each is held
//! by a name, written or not.

use crate::standard;
use entia_diagnostics::Span;
use entia_syntax::ast::{
    BinaryOp, Command, MADE, Name, Pattern, Statement, UnaryOp, ValueExpr, ValueExprKind,
};
use std::collections::HashSet;

/// Whether nobody wrote the `let` called `name`.
pub(crate) fn is_made(name: &str) -> bool {
    name.starts_with(MADE)
}

/// How the name of what is only computed ends ([`Steps::compute_here`]).
const COMPUTED: char = '=';

/// Whether the `let` called `name` is no step of the run (SPEC.md §12.2):
/// nobody wrote it, and it holds what is only computed.
pub(crate) fn is_computed(name: &str) -> bool {
    is_made(name) && name.ends_with(COMPUTED)
}

/// How a message calls the `let` called `name`.
pub(crate) fn called(name: &str) -> String {
    match is_made(name) {
        true => "what is given here".to_string(),
        false => format!("`{name}`"),
    }
}

/// The command with those `let`s; `None` when it needs none. `commands` are
/// the names of the program's commands, and `identifies` says whether
/// `withIdentity` is the standard library's in the command's file.
pub(crate) fn named(
    command: &Command,
    commands: &HashSet<&str>,
    identifies: bool,
) -> Option<Command> {
    let mut steps = Steps {
        commands,
        identifies: identifies && standard::load().identifies(),
        made: 0,
    };
    let body = steps.block(&command.body.body);
    (steps.made > 0).then(|| {
        let mut command = command.clone();
        command.body.body = body;
        command
    })
}

struct Steps<'s> {
    commands: &'s HashSet<&'s str>,
    identifies: bool,
    /// How many names were made.
    made: usize,
}

impl Steps<'_> {
    fn block(&mut self, statements: &[Statement]) -> Vec<Statement> {
        let mut out = Vec::new();
        for statement in statements {
            self.statement(statement.clone(), &mut out);
        }
        out
    }

    /// The statement, after the steps in its expressions.
    fn statement(&mut self, mut statement: Statement, out: &mut Vec<Statement>) {
        self.steps(&mut statement, out);
        match &mut statement {
            Statement::Do(e)
            | Statement::Let { value: e, .. }
            | Statement::Var { value: e, .. }
            | Statement::Try { call: e, .. } => self.receiver(e, out),
            // What a deletion gives has a `let` of its own.
            Statement::Assign { value, .. } => self.deletion(value, out),
            Statement::AssignMany { values, .. } => values
                .iter_mut()
                .for_each(|value| self.deletion(value, out)),
            _ => {}
        }
        out.push(statement);
    }

    fn deletion(&mut self, e: &mut ValueExpr, out: &mut Vec<Statement>) {
        if matches!(e.ungrouped().kind, ValueExprKind::FieldCall { .. }) {
            self.keep(e, out);
        }
    }

    /// Of `value.name(...)` the value has a name (SPEC.md §7.28.2).
    fn receiver(&mut self, e: &mut ValueExpr, out: &mut Vec<Statement>) {
        match &mut e.kind {
            ValueExprKind::Group(inner) => self.receiver(inner, out),
            // A constant has one, and is what an error is about.
            ValueExprKind::FieldCall { of, .. }
                if of.ungrouped().path_text().is_none() && of.constant().is_none() =>
            {
                self.keep(of, out)
            }
            _ => {}
        }
    }

    /// Puts the steps of the statement in front of it.
    fn steps(&mut self, statement: &mut Statement, out: &mut Vec<Statement>) {
        match statement {
            // The type of the `let` says which aggregates a store gives, and
            // that it holds one. An `Option` is not what a store gives, but
            // holds it, as anywhere (SPEC.md §7.27).
            Statement::Let { ty, value, .. }
                if ty.is_none() && self.is_step(value)
                    || ty.as_ref().is_none_or(|ty| ty.name.text != "Option")
                        && self.of_a_store(value) =>
            {
                self.inside(value, out)
            }
            Statement::Do(call) => self.inside(call, out),
            Statement::Defer { call, .. } => self.inside(call, out),
            Statement::Try { ty: None, call, .. } => self.inside(call, out),
            // `let opened: Opened := try openOrder(id)`.
            Statement::Try {
                span,
                name,
                ty: ty @ Some(_),
                call,
            } => {
                self.inside(call, out);
                let at = Span {
                    start: span.start,
                    end: call.span.end,
                };
                let kept = self.fresh(at);
                let value = read(&kept);
                let (ty, call) = (ty.take(), call.clone());
                let name = std::mem::replace(name, kept.clone());
                out.push(Statement::Try {
                    span: *span,
                    name: kept,
                    ty: None,
                    call,
                });
                *statement = Statement::Let { name, ty, value };
            }
            Statement::Let { value, .. }
            | Statement::Var { value, .. }
            | Statement::Assign { value, .. }
            | Statement::Return(value)
            | Statement::Fail { value, .. } => self.lift(value, out),
            // None of its names is there before the last value, but those
            // made here are.
            Statement::LetMany(lets) => {
                let mut all = Vec::new();
                for one in std::mem::take(lets) {
                    self.statement(one, &mut all);
                }
                *lets = all;
            }
            Statement::AssignMany { values, .. } => self.each(values.iter_mut().collect(), out),
            Statement::For { from, to, body, .. } => {
                self.each(vec![from, to], out);
                *body = self.block(body);
            }
            Statement::ForList { list, body, .. } => {
                self.lift(list, out);
                *body = self.block(body);
            }
            Statement::Repeat { body, .. } => *body = self.block(body),
            Statement::If {
                cond,
                then,
                otherwise,
                ..
            } => {
                self.lift(cond, out);
                *then = self.block(then);
                if let Some(otherwise) = otherwise {
                    *otherwise = self.block(otherwise);
                }
            }
            Statement::When { subject, arms, .. } => {
                self.lift(subject, out);
                for arm in arms {
                    arm.body = self.block(&arm.body);
                }
            }
            Statement::Stop(_) => {}
        }
    }

    fn of_a_store(&self, e: &ValueExpr) -> bool {
        let library = standard::load();
        match &e.ungrouped().kind {
            ValueExprKind::Operation { effect, .. } => library.is_store(&effect.text),
            ValueExprKind::Call { name, .. } => name.text == standard::IDENTIFY && self.identifies,
            _ => false,
        }
    }

    /// Whether `e` itself is a step.
    fn is_step(&self, e: &ValueExpr) -> bool {
        self.of_a_store(e)
            || match &e.ungrouped().kind {
                ValueExprKind::Operation { effect, .. } => standard::load().is_effect(&effect.text),
                ValueExprKind::Call { name, .. } => self.commands.contains(name.text.as_str()),
                ValueExprKind::Try { .. } => true,
                _ => false,
            }
    }

    /// Whether `e` is or has a step. A `lambda` is a function: it does
    /// nothing, and a call in it is reported there.
    fn has(&self, e: &ValueExpr) -> bool {
        self.is_step(e)
            || !matches!(e.kind, ValueExprKind::Lambda { .. })
                && e.parts().into_iter().any(|part| self.has(part))
    }

    /// Puts the steps of `e` in front, `e` itself too when it is one.
    fn lift(&mut self, e: &mut ValueExpr, out: &mut Vec<Statement>) {
        if !self.has(e) {
            return;
        }
        if let ValueExprKind::Group(inner) = &mut e.kind {
            return self.lift(inner, out);
        }
        self.inside(e, out);
        if self.is_step(e) {
            self.keep(e, out);
        }
    }

    /// Puts the steps of `parts`, which are read one after the other, in
    /// front. What a part computes before a later one's step is computed
    /// before that step: it may read what the step changes, and make an
    /// aggregate (SPEC.md §12.4.1).
    fn each(&mut self, parts: Vec<&mut ValueExpr>, out: &mut Vec<Statement>) {
        let last = parts.iter().rposition(|part| self.has(part));
        for (at, part) in parts.into_iter().enumerate() {
            self.lift(part, out);
            if last.is_some_and(|last| at < last) {
                self.compute_here(part, out);
            }
        }
    }

    /// Computes `e` in a `let` in front. A bare name is what it holds,
    /// wherever it stands.
    fn compute_here(&mut self, e: &mut ValueExpr, out: &mut Vec<Statement>) {
        /// Whether anything but literals is in it.
        fn computes(e: &ValueExpr) -> bool {
            matches!(
                e.kind,
                ValueExprKind::Name(_)
                    | ValueExprKind::Constant { .. }
                    | ValueExprKind::Call { .. }
                    | ValueExprKind::Operation { .. }
                    | ValueExprKind::FieldCall { .. }
                    | ValueExprKind::Apply { .. }
            ) || e.parts().into_iter().any(computes)
        }
        match &mut e.kind {
            ValueExprKind::Name(_) | ValueExprKind::Lambda { .. } => {}
            // What stands in these may get its type from its place.
            ValueExprKind::Group(_)
            | ValueExprKind::List(_)
            | ValueExprKind::Record { .. }
            | ValueExprKind::Template { .. } => {
                (e.parts_mut().into_iter()).for_each(|part| self.compute_here(part, out))
            }
            _ => {
                if computes(e) {
                    self.keep(e, out);
                    // The `let` that `keep` just made.
                    if let (Some(Statement::Let { name, .. }), ValueExprKind::Name(read)) =
                        (out.last_mut(), &mut e.kind)
                    {
                        name.text.push(COMPUTED);
                        read.clone_from(&name.text);
                    }
                }
            }
        }
    }

    /// Puts the steps of what is in `e` in front.
    fn inside(&mut self, e: &mut ValueExpr, out: &mut Vec<Statement>) {
        let lazy = |right: &ValueExpr| self.has(right);
        match &mut e.kind {
            ValueExprKind::Group(inner) => self.inside(inner, out),
            // What is given is worked out before the call that `try` is of.
            ValueExprKind::Try { call, .. } => self.inside(call, out),
            // The right side is done only when it is asked for.
            ValueExprKind::Binary {
                op: op @ (BinaryOp::And | BinaryOp::Or | BinaryOp::Implies),
                op_span,
                left,
                right,
            } if lazy(right) => {
                self.lift(left, out);
                self.name(left, out);
                let mut cond = (**left).clone();
                if *op == BinaryOp::Or {
                    cond = ValueExpr {
                        span: cond.span,
                        kind: ValueExprKind::Unary {
                            op: UnaryOp::Not,
                            op_span: *op_span,
                            of: Box::new(cond),
                        },
                    };
                }
                self.asked(cond, right, out);
            }
            ValueExprKind::Else { of, otherwise } if lazy(otherwise) => {
                self.lift(of, out);
                self.name(of, out);
                let cond = ValueExpr {
                    kind: ValueExprKind::Is {
                        of: of.clone(),
                        not: false,
                        cases: vec![Pattern::None(of.span)],
                    },
                    span: of.span,
                };
                self.asked(cond, otherwise, out);
            }
            ValueExprKind::Lambda { .. } => {}
            _ => {
                self.each(e.parts_mut(), out);
                if takes(e, self.identifies)
                    && let ValueExprKind::Operation { args, .. } | ValueExprKind::Call { args, .. } =
                        &mut e.kind
                    && let Some(given) = args.first_mut()
                {
                    self.name(given, out);
                }
            }
        }
    }

    /// Puts the steps of `e` in front, done only where `cond` is true. What
    /// they give is read nowhere else.
    fn asked(&mut self, cond: ValueExpr, e: &mut ValueExpr, out: &mut Vec<Statement>) {
        let mut then = Vec::new();
        self.lift(e, &mut then);
        out.push(Statement::If {
            span: cond.span,
            cond,
            then,
            otherwise: None,
        });
    }

    /// Puts `e` in a `let` of its own, unless it is a name.
    fn name(&mut self, e: &mut ValueExpr, out: &mut Vec<Statement>) {
        if !matches!(e.ungrouped().kind, ValueExprKind::Name(_)) {
            self.keep(e, out);
        }
    }

    fn keep(&mut self, e: &mut ValueExpr, out: &mut Vec<Statement>) {
        self.receiver(e, out);
        let name = self.fresh(e.span);
        let value = std::mem::replace(e, read(&name));
        out.push(match value.kind {
            ValueExprKind::Try { span, call } => Statement::Try {
                span,
                name,
                ty: None,
                call: *call,
            },
            _ => Statement::Let {
                name,
                ty: None,
                value,
            },
        });
    }

    fn fresh(&mut self, span: Span) -> Name {
        self.made += 1;
        Name {
            text: format!("{MADE}{}", self.made),
            span,
        }
    }
}

fn read(name: &Name) -> ValueExpr {
    ValueExpr {
        kind: ValueExprKind::Name(name.text.clone()),
        span: name.span,
    }
}

/// The name of what the call that `statement` is, or keeps, works on: the
/// aggregate of an action, or what an operation takes over.
pub(crate) fn worked_on(statement: &Statement, identifies: bool) -> Option<&str> {
    let (Statement::Do(e)
    | Statement::Let { value: e, .. }
    | Statement::Var { value: e, .. }
    | Statement::Try { call: e, .. }) = statement
    else {
        return None;
    };
    let of = match &e.ungrouped().kind {
        ValueExprKind::FieldCall { of, .. } => of,
        ValueExprKind::Operation { args, .. } | ValueExprKind::Call { args, .. }
            if takes(e.ungrouped(), identifies) =>
        {
            args.first()?
        }
        _ => return None,
    };
    match &of.ungrouped().kind {
        ValueExprKind::Name(name) => Some(name),
        _ => None,
    }
}

/// Whether the call `e` takes over what it is given first; `identifies` says
/// whether `withIdentity` is the standard library's.
fn takes(e: &ValueExpr, identifies: bool) -> bool {
    let library = standard::load();
    match &e.kind {
        ValueExprKind::Operation { effect, name, .. } => {
            library.is_store(&effect.text)
                && matches!(name.text.as_str(), "insert" | "save" | "delete")
        }
        ValueExprKind::Call { name, .. } => identifies && name.text == standard::IDENTIFY,
        _ => false,
    }
}
