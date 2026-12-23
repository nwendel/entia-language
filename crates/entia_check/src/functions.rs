//! Functions and their expressions (SPEC.md §7.17): names, types, and the
//! typed form the run form carries (SPEC.md §11.3). One pass does both, so
//! that what is checked is what is compiled.

use crate::core::Ty;
use crate::dates::{is_date, is_instant};
use crate::run::{
    ArithOp, Expr, FnStmt as Stmt, Function as RunFunction, LoopInvariant, Requires as RunRequires,
};
use crate::standard::Intrinsic;
use crate::{Checker, File, file_stem, strongly_connected, suggestion};
use entia_diagnostics::{Code, Diagnostic, Edit, Fix, Span};
use entia_syntax::ast::{
    BinaryOp, Command, CommandBody, DeclKind, Function, Name, OperationKind, Statement, TypeRef,
    UnaryOp, ValueExpr, ValueExprKind, WhenArm, called_name, operator_word,
};
use std::collections::{HashMap, HashSet};

mod action_data;
mod bodies;
pub(crate) use action_data::{EACH, drop_keys, each_values};
mod constants;
mod generic_values;
mod kept;
pub(crate) use kept::{KeptCase, KeptRun, KeptType};
pub(crate) mod rules;
mod shapes;
pub(crate) mod state_tests;
mod stores;

/// What is known of a function from its header.
struct Signature {
    /// Its index among the program's functions, in path order.
    index: usize,
    params: Vec<Option<Ty>>,
    result: Option<Ty>,
    /// Its type parameters (SPEC.md §7.22): in `params` and `result` each
    /// is the value type of its name. `true` for the limit `Value`.
    type_parameters: Vec<(String, bool)>,
    /// For each type parameter, the shape that limits it, if one does
    /// (SPEC.md §7.24.3).
    shapes: Vec<Option<String>>,
}

/// A generic function, or one with a parameter that takes a function,
/// as one use needs it (SPEC.md §7.22.5, §7.39.5).
#[derive(Debug, Clone)]
pub(crate) struct Instance {
    generic: String,
    types: Vec<Ty>,
    /// What each parameter that takes a function was given, in order.
    given: Vec<Given>,
    /// `pick<Int>`, `twice<Int>(demo.lambda1)`.
    name: String,
    /// A lambda (SPEC.md §7.39.5): the function it is, made where it is
    /// written.
    made: Option<Box<RunFunction>>,
}

/// What a parameter that takes a function was given in one use (SPEC.md
/// §7.39.5): a function of the run form, and what every call of it gets
/// after its own arguments (what a lambda reads of the function it is
/// written in), by name and type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Given {
    function: usize,
    /// `demo.lambda1`, `double`.
    name: String,
    captures: Vec<(String, Ty)>,
}

/// A parameter that takes a function, in a scope (SPEC.md §7.39.1).
#[derive(Debug, Clone)]
struct FunctionParameter<'s> {
    name: &'s str,
    params: Vec<Ty>,
    result: Ty,
    /// In a use: what was given, and the parameters of the scope that
    /// hold what its calls get after their own arguments.
    given: Option<(Given, Vec<usize>)>,
}

impl<'a> Checker<'a> {
    /// What the type parameters of `pattern` stand for when `found` is
    /// given where `pattern` is asked; a second type for the same type
    /// parameter is the error. A value made from a value with type
    /// parameters is matched by its types (SPEC.md §7.49.5).
    fn bind(
        &self,
        pattern: &Ty,
        found: &Ty,
        type_parameters: &[(String, bool)],
        bound: &mut HashMap<String, Ty>,
    ) -> Result<(), (String, Ty)> {
        match (pattern, found) {
            (Ty::ValueRef(name), _) if type_parameters.iter().any(|(n, _)| n == name) => {
                match bound.get(name) {
                    Some(first) if first != found => Err((name.clone(), first.clone())),
                    Some(_) => Ok(()),
                    None => {
                        bound.insert(name.clone(), found.clone());
                        Ok(())
                    }
                }
            }
            (Ty::ValueRef(pattern), Ty::ValueRef(found)) => {
                match (self.made_parts(pattern), self.made_parts(found)) {
                    (Some((generic, patterns)), Some((other, founds)))
                        if generic == other && patterns.len() == founds.len() =>
                    {
                        for (pattern, found) in patterns.iter().zip(&founds) {
                            self.bind(pattern, found, type_parameters, bound)?;
                        }
                        Ok(())
                    }
                    _ => Ok(()),
                }
            }
            (Ty::List(pattern), Ty::List(found)) | (Ty::Option(pattern), Ty::Option(found)) => {
                self.bind(pattern, found, type_parameters, bound)
            }
            (
                Ty::Function { params, result },
                Ty::Function {
                    params: found_params,
                    result: found_result,
                },
            ) => {
                for (pattern, found) in params.iter().zip(found_params) {
                    self.bind(pattern, found, type_parameters, bound)?;
                }
                self.bind(result, found_result, type_parameters, bound)
            }
            _ => Ok(()),
        }
    }

    /// `ty` with what its type parameters stand for; a value made with
    /// them becomes the value made with those types (SPEC.md §7.49.5).
    fn stands_for(&self, ty: &Ty, bound: &HashMap<String, Ty>) -> Ty {
        match ty {
            Ty::ValueRef(name) if bound.contains_key(name) => bound[name].clone(),
            Ty::ValueRef(name) => match self.made_parts(name) {
                Some((generic, args)) => {
                    let types: Vec<Ty> = args.iter().map(|a| self.stands_for(a, bound)).collect();
                    if types == args {
                        return ty.clone();
                    }
                    self.made_name(&generic, &types)
                        .map(Ty::ValueRef)
                        .unwrap_or_else(|| ty.clone())
                }
                None => ty.clone(),
            },
            Ty::List(inner) => Ty::List(Box::new(self.stands_for(inner, bound))),
            Ty::Option(inner) => Ty::Option(Box::new(self.stands_for(inner, bound))),
            Ty::Function { params, result } => Ty::Function {
                params: params.iter().map(|p| self.stands_for(p, bound)).collect(),
                result: Box::new(self.stands_for(result, bound)),
            },
            _ => ty.clone(),
        }
    }

    /// Whether every type parameter in `pattern` has what it stands for.
    fn all_bound(
        &self,
        pattern: &Ty,
        type_parameters: &[(String, bool)],
        bound: &HashMap<String, Ty>,
    ) -> bool {
        match pattern {
            Ty::ValueRef(name) if type_parameters.iter().any(|(n, _)| n == name) => {
                bound.contains_key(name)
            }
            Ty::ValueRef(name) => self.made_parts(name).is_none_or(|(_, args)| {
                args.iter()
                    .all(|a| self.all_bound(a, type_parameters, bound))
            }),
            Ty::List(inner) | Ty::Option(inner) => self.all_bound(inner, type_parameters, bound),
            Ty::Function { params, result } => {
                params
                    .iter()
                    .all(|p| self.all_bound(p, type_parameters, bound))
                    && self.all_bound(result, type_parameters, bound)
            }
            _ => true,
        }
    }
}

/// Whether the function is a constant, `Int.zero` (SPEC.md §7.42.6):
/// only a constant's name starts with a capital.
pub(crate) fn is_constant(function: &Function) -> bool {
    function.operator.is_none()
        && function
            .name
            .text
            .starts_with(|c: char| c.is_ascii_uppercase())
}

/// The names an expression reads and the functions it calls, by name, in
/// the order they are written; the names of its own lambdas included.
pub(crate) fn names_read<'e>(e: &'e ValueExpr, out: &mut Vec<&'e str>) {
    match &e.kind {
        ValueExprKind::Name(name) => out.push(name),
        ValueExprKind::Template(parts) | ValueExprKind::List(parts) => {
            parts.iter().for_each(|p| names_read(p, out))
        }
        ValueExprKind::Call { name, args, .. } => {
            out.push(&name.text);
            args.iter().for_each(|a| names_read(a, out));
        }
        ValueExprKind::Operation { args, .. } => args.iter().for_each(|a| names_read(a, out)),
        // A constant is a call of the function it is (SPEC.md §7.42.6).
        ValueExprKind::Constant { .. } => {}
        ValueExprKind::ActionCall { target, args, .. } => {
            out.push(&target.text);
            args.iter().for_each(|a| names_read(a, out));
        }
        ValueExprKind::FieldCall { of, args, .. } => {
            names_read(of, out);
            args.iter().for_each(|a| names_read(a, out));
        }
        ValueExprKind::Record { fields, .. } => fields.iter().for_each(|(_, v)| names_read(v, out)),
        ValueExprKind::New { fields, start, .. } => {
            ValueExpr::given(fields, start).for_each(|v| names_read(v, out))
        }
        ValueExprKind::With { base, fields } => {
            names_read(base, out);
            fields.iter().for_each(|(_, v)| names_read(v, out));
        }
        ValueExprKind::Field { of, .. }
        | ValueExprKind::Unary { of, .. }
        | ValueExprKind::Group(of)
        | ValueExprKind::IsNone(of)
        | ValueExprKind::IsStates { of, .. } => names_read(of, out),
        ValueExprKind::Lambda { body, .. } => names_read(body, out),
        ValueExprKind::Binary { left, right, .. } => {
            names_read(left, out);
            names_read(right, out);
        }
        ValueExprKind::Else { of, otherwise } => {
            names_read(of, out);
            names_read(otherwise, out);
        }
        ValueExprKind::Integer(_)
        | ValueExprKind::Decimal(_)
        | ValueExprKind::String(_)
        | ValueExprKind::Bool(_)
        | ValueExprKind::None => {}
    }
}

fn type_names<'t>(ty: &'t TypeRef, out: &mut Vec<&'t str>) {
    out.push(&ty.name.text);
    for arg in ty.args.iter().flatten() {
        type_names(arg, out);
    }
}

/// An operator of the program (SPEC.md §7.20): what a use is matched
/// against.
struct Operator<'a> {
    symbol: &'a str,
    params: Vec<Ty>,
    /// The name of its function among the signatures.
    name: &'a str,
    /// It states `requires`.
    requires: bool,
}

/// The operator an expression uses and its operands, when it is one that
/// a program can declare (SPEC.md §7.20.1).
fn operator_use(e: &ValueExpr) -> Option<(&'static str, Span, Vec<&ValueExpr>)> {
    match &e.kind {
        ValueExprKind::Unary { op, op_span, of } => {
            let symbol = match op {
                UnaryOp::Not => "not",
                UnaryOp::Neg => "-",
            };
            Some((symbol, *op_span, vec![of.as_ref()]))
        }
        ValueExprKind::Binary {
            op,
            op_span,
            left,
            right,
        } if !matches!(op, BinaryOp::Equal | BinaryOp::NotEqual) => {
            Some((op.text(), *op_span, vec![left.as_ref(), right.as_ref()]))
        }
        _ => None,
    }
}

/// How an operator is named in a message: `` `+` for `Money` and `Money` ``.
fn operator_text(symbol: &str, operands: &[String]) -> String {
    format!("`{symbol}` for {}", operands.join(" and "))
}

/// A function or an operator, as a message names it.
fn declared_text(function: &Function) -> String {
    match &function.operator {
        Some(operator) => {
            let operands: Vec<String> = function
                .params
                .iter()
                .map(|p| format!("`{}`", p.ty.name.text))
                .collect();
            format!("the operator {}", operator_text(&operator.text, &operands))
        }
        None => format!("the function `{}`", function.name.text),
    }
}

/// The functions a typed expression calls, by index.
fn typed_calls(e: &Expr, out: &mut Vec<usize>) {
    match e {
        Expr::Bool(_)
        | Expr::Int(_)
        | Expr::Text(_)
        | Expr::Dec(_)
        | Expr::None { .. }
        | Expr::Param(_)
        | Expr::Let(_) => {}
        Expr::Some(of)
        | Expr::Shape { of, .. }
        | Expr::At { of, .. }
        | Expr::Field { of, .. }
        | Expr::Neg { of, .. }
        | Expr::Not(of)
        | Expr::Length(of)
        | Expr::ListCount(of)
        | Expr::Trim(of)
        | Expr::IsInt(of)
        | Expr::ToInt(of)
        | Expr::IsNone(of)
        | Expr::Held(of)
        | Expr::Case { of, .. }
        | Expr::CaseOf { of, .. }
        | Expr::AggregateField { of, .. }
        | Expr::EntityField { of, .. }
        | Expr::EntityState { of, .. }
        | Expr::StateField { of, .. } => typed_calls(of, out),
        Expr::Entity { fields, start, .. } => {
            let held = start.iter().flat_map(|(_, held)| held);
            fields.iter().chain(held).for_each(|f| typed_calls(f, out));
        }
        Expr::EntityMove { of, fields, .. } => {
            typed_calls(of, out);
            fields.iter().for_each(|f| typed_calls(f, out));
        }
        Expr::EntityWith { of, fields, .. } => {
            typed_calls(of, out);
            fields.iter().for_each(|(_, f)| typed_calls(f, out));
        }
        Expr::ListFind { of, key: more, .. }
        | Expr::ListRemoveAt { of, position: more }
        | Expr::ListMap { of, item: more }
        | Expr::ListAll { of, item: more, .. } => {
            typed_calls(of, out);
            typed_calls(more, out);
        }
        Expr::ListUpdate { of, position, item } => {
            typed_calls(of, out);
            typed_calls(position, out);
            typed_calls(item, out);
        }
        Expr::Choose {
            cond,
            then,
            otherwise,
        } => {
            typed_calls(cond, out);
            typed_calls(then, out);
            typed_calls(otherwise, out);
        }
        Expr::ListAt {
            of, position: more, ..
        }
        | Expr::ListAppend { of, item: more, .. } => {
            typed_calls(of, out);
            typed_calls(more, out);
        }
        Expr::List { items, .. } | Expr::Join(items) => {
            items.iter().for_each(|i| typed_calls(i, out));
        }
        Expr::Record { fields, .. } => fields.iter().for_each(|f| typed_calls(f, out)),
        Expr::With { base, fields, .. } => {
            typed_calls(base, out);
            fields.iter().for_each(|(_, f)| typed_calls(f, out));
        }
        Expr::Call { function, args } => {
            out.push(*function);
            args.iter().for_each(|a| typed_calls(a, out));
        }
        Expr::Else { of, otherwise, .. } => {
            typed_calls(of, out);
            typed_calls(otherwise, out);
        }
        Expr::Arith { left, right, .. }
        | Expr::Order { left, right, .. }
        | Expr::Equal { left, right, .. }
        | Expr::And(left, right)
        | Expr::Or(left, right)
        | Expr::Implies(left, right)
        | Expr::Remainder(left, right) => {
            typed_calls(left, out);
            typed_calls(right, out);
        }
    }
}

fn typed_block_calls(block: &[Stmt], out: &mut Vec<usize>) {
    for statement in block {
        match statement {
            Stmt::Let { value, .. } => typed_calls(value, out),
            Stmt::For {
                from,
                to,
                invariants,
                body,
                ..
            } => {
                typed_calls(from, out);
                typed_calls(to, out);
                invariants.iter().for_each(|i| typed_calls(&i.expr, out));
                typed_block_calls(body, out);
            }
            Stmt::If {
                cond,
                then,
                otherwise,
            } => {
                typed_calls(cond, out);
                typed_block_calls(then, out);
                typed_block_calls(otherwise, out);
            }
            Stmt::Return(value) | Stmt::Write(value) => typed_calls(value, out),
            Stmt::Defer(call) => typed_block_calls(std::slice::from_ref(call), out),
            Stmt::Ask { question, .. } => typed_calls(question, out),
            Stmt::Stop => {}
            Stmt::Check { fields, rules, .. } => {
                fields.iter().for_each(|(_, e)| typed_calls(e, out));
                for rule in rules {
                    typed_calls(&rule.cond, out);
                    rule.names.iter().for_each(|(_, e)| typed_calls(e, out));
                }
            }
            Stmt::Repeat { body } => typed_block_calls(body, out),
            Stmt::Command { args, .. } => args.iter().for_each(|a| typed_calls(a, out)),
            Stmt::Create { args, .. } | Stmt::Make { args, .. } | Stmt::Act { args, .. } => {
                args.iter().for_each(|a| typed_calls(a, out));
            }
            Stmt::Store { id, .. } => id.iter().for_each(|i| typed_calls(i, out)),
            Stmt::Identify { identity, .. } => typed_calls(identity, out),
            Stmt::Match { of, arms } => {
                typed_calls(of, out);
                arms.iter().for_each(|arm| typed_block_calls(arm, out));
            }
        }
    }
}

/// The effects the body of a command may use (SPEC.md
/// §7.26.3, §7.26.4).
pub(crate) struct EffectScope {
    /// The effects its `uses` block names.
    uses: Vec<String>,
    /// Those a call of the body uses.
    used: HashSet<String>,
    /// Where a fix adds an effect to the `uses` block, and the text before
    /// and after the effect's name.
    add: Option<(Span, &'static str, &'static str)>,
}

/// What a call of a command needs and gives (SPEC.md §7.52).
#[derive(Debug, Clone)]
pub(crate) struct CommandSig {
    /// The types of its parameters; `None` for one that did not resolve.
    params: Vec<Option<Ty>>,
    /// It gives a value: `command name(...): Type`.
    gives: bool,
    /// The type of the value it gives, when it resolved.
    result: Option<Ty>,
    /// The effects its `uses` block names.
    uses: Vec<String>,
    /// Every run of it waits for something from outside before it ends
    /// (SPEC.md §7.51.2): a call of it counts as waiting.
    asks: bool,
}

/// How the runs of a block stand toward waiting for outside input
/// (SPEC.md §7.51.2), for a call of a command.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Asked {
    /// Every run through it has waited.
    Yes,
    /// Some run through it may end the command (`return`) without having
    /// waited.
    Escapes,
    /// Neither: a run may come out of it at its end without having waited.
    Not,
}

impl Asked {
    /// The branches of an `if` or a `when`.
    fn branches(all: impl IntoIterator<Item = Asked>) -> Asked {
        let mut out = Asked::Yes;
        for branch in all {
            match branch {
                Asked::Escapes => return Asked::Escapes,
                Asked::Not => out = Asked::Not,
                Asked::Yes => {}
            }
        }
        out
    }
}

/// The type inside any nesting of `List` and `Option`: where a function
/// may read a whole entity or aggregate (SPEC.md §7.58.1).
fn whole_inside(ty: &TypeRef) -> &TypeRef {
    let mut inner = ty;
    while matches!(inner.name.text.as_str(), "List" | "Option")
        && let Some([arg]) = inner.args.as_deref()
    {
        inner = arg;
    }
    inner
}

/// The aggregate a written type names as a whole (`Order`, SPEC.md
/// §7.58): what a `let` that holds an aggregate is written with.
pub(crate) fn whole_aggregate(ty: &Ty) -> Option<String> {
    match ty {
        Ty::Aggregate(name) => Some(name.clone()),
        _ => None,
    }
}

/// Whether a value of this type can be given to a command or given back
/// by one (SPEC.md §7.52.1): not an aggregate, an entity or a function.
fn passable(ty: &Ty) -> bool {
    match ty {
        Ty::Aggregate(_) | Ty::Unidentified(_) | Ty::EntityRef(_) | Ty::Function { .. } => false,
        Ty::List(inner) | Ty::Option(inner) => passable(inner),
        _ => true,
    }
}

/// Whether an argument of a command can be read as a value of this type
/// (SPEC.md §7.26.4): `Int`, `String`, `Bool` or a refinement of one of
/// them.
fn readable(ty: &Ty) -> bool {
    matches!(ty.plain(), Ty::Int | Ty::String | Ty::Bool)
}

const READABLE: &str =
    "`Int`, `String`, `Bool`, a refinement of one of them, or an `Identity` of an aggregate";

/// What the place of an expression says about its type (SPEC.md §7.17.5).
#[derive(Clone, Copy)]
enum Expect<'t> {
    /// It must have this type.
    Type(&'t Ty),
    /// Nothing.
    Free,
    /// It would say something, but that was reported already.
    Unknown,
}

/// A checked expression: its type and typed form, each `None` when a
/// diagnostic was reported for it or for a part of it.
struct Typed {
    ty: Option<Ty>,
    expr: Option<Expr>,
}

impl Typed {
    fn failed() -> Typed {
        Typed {
            ty: None,
            expr: None,
        }
    }

    fn of(ty: Ty, expr: Option<Expr>) -> Typed {
        Typed { ty: Some(ty), expr }
    }
}

/// The names an expression of one function can use.
/// What `ensures` calls the result of its function (SPEC.md §7.43.2).
const RESULT: &str = "result";

#[derive(Clone)]
struct Scope<'s> {
    path: &'s str,
    /// What a name can be here, for the message of an unknown one.
    names: &'static str,
    params: Vec<(&'s str, Option<Ty>)>,
    lets: Vec<(&'s str, Option<Ty>)>,
    /// The let slots that are a `var`.
    vars: HashSet<usize>,
    /// The options that a test told to hold something, where the
    /// expression is (SPEC.md §7.27.4): each is read as what it holds.
    known: HashSet<Place>,
    /// The choices that a `when` told to hold one case, where the
    /// expression is (SPEC.md §7.29.5): the index of the case and its
    /// type. Each is read as that case.
    cases: HashMap<Place, (usize, Ty)>,
    /// In an action: the aggregate whose fields, as they are before the
    /// step, are read by their names alone, from parameter 0 (SPEC.md
    /// §7.12.11).
    fields: Option<&'s str>,
    /// In a body read top to bottom: that aggregate as it is now.
    acting: Option<bodies::Acting>,
    /// The parameters that take a function (SPEC.md §7.39.1); they are not
    /// among `params`.
    functions: Vec<FunctionParameter<'s>>,
}

impl Scope<'_> {
    /// The parameter or let that `name` names here, with its type as
    /// declared.
    fn named(&self, name: &str) -> Option<(Place, Option<Ty>)> {
        if let Some(k) = self.lets.iter().rposition(|(n, _)| *n == name) {
            return Some((Place::Let(k), self.lets[k].1.clone()));
        }
        let k = self.params.iter().position(|(n, _)| *n == name)?;
        Some((Place::Param(k), self.params[k].1.clone()))
    }

    /// The parameter that takes a function and has this name, unless a
    /// let hides it.
    fn function(&self, name: &str) -> Option<&FunctionParameter<'_>> {
        if self.lets.iter().any(|(n, _)| *n == name) {
            return None;
        }
        self.functions.iter().find(|f| f.name == name)
    }
}

/// A parameter or a let slot of a scope.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Place {
    Param(usize),
    Let(usize),
}

impl Place {
    fn expr(self) -> Expr {
        match self {
            Place::Param(k) => Expr::Param(k),
            Place::Let(k) => Expr::Let(k),
        }
    }
}

/// Whether a block ends with a statement that returns (SPEC.md §7.17.2;
/// in a command, with a `return`).
fn returns(block: &[Statement]) -> bool {
    match block.last() {
        Some(Statement::Return(_) | Statement::Stop(_)) => true,
        Some(Statement::If {
            then,
            otherwise: Some(otherwise),
            ..
        }) => returns(then) && returns(otherwise),
        Some(Statement::When { arms, .. }) => {
            !arms.is_empty() && arms.iter().all(|a| returns(&a.body))
        }
        _ => false,
    }
}

pub(crate) fn ty_text(ty: &Ty) -> String {
    ty.text()
}

/// A literal, `none`, a `[ ]` list, or arithmetic on only such: its type
/// is said by its place (SPEC.md §7.17.5).
/// Whether `found` fits `target` as it is: they are the same, or `found`
/// is a refinement of it, also inside a `List` or an `Option` (SPEC.md
/// §7.23.3).
fn widens(found: &Ty, target: &Ty) -> bool {
    found == target
        || match (found, target) {
            // An identity fits only where an identity of its own entity
            // does (SPEC.md §7.14.9).
            (Ty::Refined { base, .. }, _) => widens(base, target),
            (Ty::List(a), Ty::List(b)) | (Ty::Option(a), Ty::Option(b)) => widens(a, b),
            _ => false,
        }
}

/// Two refinements of one base where neither refines the other
/// (siblings, SPEC.md §7.23.3), also inside a `List` or an `Option`.
struct Siblings {
    found: Ty,
    expected: Ty,
    base: Ty,
}

/// `Some` when `found` and `expected` are siblings: they and the nearest
/// base they share.
fn siblings(found: &Ty, expected: &Ty) -> Option<Siblings> {
    match (found, expected) {
        (Ty::List(a), Ty::List(b)) | (Ty::Option(a), Ty::Option(b)) => siblings(a, b),
        // An identity has no siblings: it never mixes with anything but
        // itself (SPEC.md §7.14.9; `identity_note`).
        (Ty::Identity { .. }, _) | (_, Ty::Identity { .. }) => None,
        (a, b) if widens(a, b) || widens(b, a) || a.erased() != b.erased() => None,
        (a, b) => {
            let mut up = a;
            while let Ty::Refined { base, .. } = up {
                if widens(b, base) {
                    return Some(Siblings {
                        found: a.clone(),
                        expected: b.clone(),
                        base: (**base).clone(),
                    });
                }
                up = base;
            }
            None
        }
    }
}

/// The type the other operand of an operator or a comparison is read as:
/// the base (SPEC.md §7.23.4), except that an identity is compared only
/// with itself or a literal (SPEC.md §7.14.9).
fn read_as(ty: &Ty) -> Ty {
    match ty {
        Ty::Identity { .. } => ty.clone(),
        other => other.erased(),
    }
}

/// The one field of an identity: the value it holds (SPEC.md §7.14.9).
const IDENTITY_VALUE: &str = "value";

/// What an identity holds, its `.value`: the base of the identity of an
/// entity or an aggregate (SPEC.md §7.14.9, §7.33.2). `None`
/// for a type that is not an identity.
fn identity_base(ty: &Ty) -> Option<Ty> {
    match ty {
        Ty::Identity { base, .. } => Some((**base).clone()),
        _ => None,
    }
}

/// What a diagnostic adds when an identity meets another type: it mixes
/// only with an identity of its own entity (SPEC.md §7.14.9).
fn identity_note(found: &Ty, expected: &Ty) -> Option<String> {
    match (found, expected) {
        (Ty::List(a), Ty::List(b)) | (Ty::Option(a), Ty::Option(b)) => identity_note(a, b),
        (Ty::Identity { entity: a, .. }, Ty::Identity { entity: b, .. }) if a != b => {
            Some(format!(
                "; `{}` and `{}` are the identities of different entities and never mix",
                ty_text(found),
                ty_text(expected),
            ))
        }
        (Ty::Identity { .. }, _) => Some(format!(
            "; an identity is never a `{}`; `.value` is the `{}` it holds",
            ty_text(expected),
            ty_text(&identity_base(found)?),
        )),
        (_, Ty::Identity { .. }) if widens(found, &identity_base(expected)?) => Some(format!(
            "; a `{}` never becomes an `{}`: make one with `{} {{ value := ... }}`, \
             or write a literal",
            ty_text(found),
            ty_text(expected),
            ty_text(expected),
        )),
        _ => None,
    }
}

/// What a diagnostic adds for siblings: they do not mix, and how to mix
/// them on purpose.
fn sibling_note(s: &Siblings) -> String {
    let base = ty_text(&s.base);
    format!(
        "; `{}` and `{}` are different refinements of `{base}`, and neither refines the \
         other; to use one as the other, view it as `{base}` first: `let name: {base} := ...`",
        ty_text(&s.found),
        ty_text(&s.expected),
    )
}

fn flexible(e: &ValueExpr) -> bool {
    match &e.kind {
        ValueExprKind::Integer(_)
        | ValueExprKind::Decimal(_)
        | ValueExprKind::String(_)
        | ValueExprKind::None
        | ValueExprKind::List(_) => true,
        ValueExprKind::Group(inner) => flexible(inner),
        ValueExprKind::Unary {
            op: UnaryOp::Neg,
            of,
            ..
        } => flexible(of),
        ValueExprKind::Binary {
            op: BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul,
            left,
            right,
            ..
        } => flexible(left) && flexible(right),
        _ => false,
    }
}

/// The type a number or a string has where its place says nothing
/// (SPEC.md §7.17.5), also for arithmetic on only numbers.
fn natural(e: &ValueExpr) -> Option<Ty> {
    match &e.kind {
        ValueExprKind::Integer(_) => Some(Ty::Int),
        ValueExprKind::Decimal(_) => Some(Ty::Decimal),
        ValueExprKind::String(_) | ValueExprKind::Template(_) => Some(Ty::String),
        ValueExprKind::Group(inner) => natural(inner),
        ValueExprKind::Unary {
            op: UnaryOp::Neg,
            of,
            ..
        } => natural(of),
        ValueExprKind::Binary {
            op: BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul,
            left,
            ..
        } => natural(left),
        _ => None,
    }
}

fn describe(e: &ValueExpr) -> &'static str {
    match &e.ungrouped().kind {
        ValueExprKind::Integer(_) => "an integer",
        ValueExprKind::Decimal(_) => "a decimal",
        ValueExprKind::String(_) | ValueExprKind::Template(_) => "a string",
        ValueExprKind::Bool(_) => "a `Bool`",
        ValueExprKind::None => "`none`",
        ValueExprKind::List(_) => "a list",
        _ => "an expression",
    }
}

/// The functions called in an expression, by name.
/// The lengths and copies `Checker::save` keeps.
struct Saved {
    out: usize,
    instances: usize,
    lambdas: usize,
    kept_types: usize,
    kept_cases: usize,
    agreements: usize,
    invariants: usize,
    unusable: HashSet<String>,
    choices: crate::Choices,
}

/// The constants without their type written (SPEC.md §7.42.1), by
/// index, each after the ones its value uses. A cycle (`E0248`, reported
/// on its own) is taken in any order.
fn inferred_order(declared: &[(&str, &Function)]) -> Vec<usize> {
    let index: HashMap<&str, usize> = declared
        .iter()
        .enumerate()
        .filter(|(_, (_, f))| f.result_inferred)
        .map(|(i, (_, f))| (f.name.text.as_str(), i))
        .collect();
    fn visit(
        i: usize,
        declared: &[(&str, &Function)],
        index: &HashMap<&str, usize>,
        seen: &mut HashSet<usize>,
        order: &mut Vec<usize>,
    ) {
        if !seen.insert(i) {
            return;
        }
        let mut exprs = Vec::new();
        Statement::exprs(&declared[i].1.body, &mut exprs);
        let mut names = Vec::new();
        for e in exprs {
            calls(e, &mut names);
        }
        for name in names {
            if let Some(&used) = index.get(name.as_str()) {
                visit(used, declared, index, seen, order);
            }
        }
        order.push(i);
    }
    let mut seen = HashSet::new();
    let mut order = Vec::new();
    let mut all: Vec<usize> = index.values().copied().collect();
    all.sort();
    for i in all {
        visit(i, declared, &index, &mut seen, &mut order);
    }
    order
}

fn calls(e: &ValueExpr, out: &mut Vec<String>) {
    match &e.kind {
        ValueExprKind::Call { name, args, .. } => {
            out.push(name.text.clone());
            args.iter().for_each(|a| calls(a, out));
        }
        // A constant is a call of the function it is (SPEC.md §7.42.6).
        ValueExprKind::Constant { owner, name } => {
            out.push(format!("{}.{}", owner.text, name.text))
        }
        ValueExprKind::Template(parts) => parts.iter().for_each(|p| calls(p, out)),
        ValueExprKind::IsNone(of) | ValueExprKind::IsStates { of, .. } => calls(of, out),
        // What the field holds is called through the function of its type
        // (SPEC.md §7.50.6); its own calls are counted where it is made.
        ValueExprKind::FieldCall { of, args, .. } => {
            calls(of, out);
            args.iter().for_each(|a| calls(a, out));
        }
        ValueExprKind::Record { fields, .. } => fields.iter().for_each(|(_, v)| calls(v, out)),
        ValueExprKind::New { fields, start, .. } => {
            ValueExpr::given(fields, start).for_each(|v| calls(v, out))
        }
        ValueExprKind::With { base, fields } => {
            calls(base, out);
            fields.iter().for_each(|(_, v)| calls(v, out));
        }
        ValueExprKind::Field { of, .. }
        | ValueExprKind::Unary { of, .. }
        | ValueExprKind::Group(of) => calls(of, out),
        ValueExprKind::List(items) => items.iter().for_each(|i| calls(i, out)),
        ValueExprKind::Binary { left, right, .. } => {
            calls(left, out);
            calls(right, out);
        }
        ValueExprKind::Else { of, otherwise } => {
            calls(of, out);
            calls(otherwise, out);
        }
        // What a lambda calls, the function it is written in calls
        // (SPEC.md §7.39.7).
        ValueExprKind::Lambda { body, .. } => calls(body, out),
        _ => {}
    }
}

impl<'a> Checker<'a> {
    /// A type as Core has it; `None` when it does not resolve (reported
    /// where it is written, SPEC.md §5.2).
    pub(crate) fn resolve(&self, t: &TypeRef) -> Option<Ty> {
        let arg = || match t.args.as_deref() {
            Some([one]) => self.resolve(one).map(Box::new),
            _ => None,
        };
        let plain = |ty: Ty| t.args.is_none().then_some(ty);
        if let Some(ty) = self.type_parameters.get(&t.name.text) {
            return plain(ty.clone());
        }
        match t.name.text.as_str() {
            // `function(Item): Bool` (SPEC.md §7.39.1): the last argument
            // is the result.
            "function" => {
                let mut types = t
                    .args
                    .as_deref()?
                    .iter()
                    .map(|a| self.resolve(a))
                    .collect::<Option<Vec<Ty>>>()?;
                let result = Box::new(types.pop()?);
                Some(Ty::Function {
                    params: types,
                    result,
                })
            }
            // `Identity<OrderLine>` is a type of its own over the type of
            // the entity's `identity` field (SPEC.md §7.14.9).
            "Identity"
                if let Some([one]) = t.args.as_deref()
                    && one.args.is_none()
                    && let Some(declared) = self.declared.get(one.name.text.as_str())
                    && (declared.kind == DeclKind::Entity
                        || self.declared_identity(&one.name.text).is_some()) =>
            {
                let field = declared.decl.fields.iter().find(|f| f.identity.is_some())?;
                Some(Ty::Identity {
                    entity: one.name.text.clone(),
                    base: Box::new(self.resolve(&field.ty)?),
                })
            }
            name if self.library.is_type(name) => match &t.args {
                None => self.library.ty(name, None),
                Some(_) => self.library.ty(name, Some(*arg()?)),
            },
            name => {
                let declared = self.declared.get(name)?;
                // `Counted<String>`: the value made for those types
                // (SPEC.md §7.49.3).
                if declared.kind == DeclKind::Value && !declared.decl.type_parameters.is_empty() {
                    return self.instance_type(t, declared.decl);
                }
                if declared.kind == DeclKind::Value && !declared.decl.cases.is_empty() {
                    return plain(Ty::Choice(name.to_string()));
                }
                if declared.kind == DeclKind::Value && declared.decl.refines.is_some() {
                    return plain(Ty::Refined {
                        name: name.to_string(),
                        base: Box::new(self.refined_base(name)?),
                    });
                }
                let kind = declared.kind;
                // Only a dimension has a `state` as its type (SPEC.md §7.1).
                if kind == DeclKind::State {
                    return None;
                }
                plain(match kind {
                    DeclKind::State => unreachable!(),
                    DeclKind::Value | DeclKind::Shape => Ty::ValueRef(name.to_string()),
                    DeclKind::Entity => Ty::EntityRef(name.to_string()),
                    // The name of an aggregate means the whole aggregate;
                    // a reference to one is `Identity<Order>` (SPEC.md
                    // §7.58). Where a whole one may stand is checked at
                    // the type (`E0298`).
                    DeclKind::Aggregate => Ty::Aggregate(name.to_string()),
                })
            }
        }
    }

    /// The field an aggregate declares as its identity (SPEC.md §7.33.1);
    /// `None` for a name that is not an aggregate, and for one that
    /// declares none (`E0233`, §7.36).
    pub(crate) fn declared_identity(
        &self,
        aggregate: &str,
    ) -> Option<&'a entia_syntax::ast::Field> {
        let declared = self.declared.get(aggregate)?;
        (declared.kind == DeclKind::Aggregate)
            .then(|| declared.decl.fields.iter().find(|f| f.identity.is_some()))?
    }

    /// The aggregate whose identity `ty` is: a reference to one, as a
    /// store takes it (SPEC.md §7.28.2, §7.33.2).
    pub(crate) fn identity_of_aggregate(&self, ty: &Ty) -> Option<String> {
        match ty {
            Ty::Identity { entity, .. } if self.is_aggregate(entity) => Some(entity.clone()),
            _ => None,
        }
    }

    /// The index of a choice in the run form (SPEC.md §7.29.8).
    pub(crate) fn choice_index(&self, name: &str) -> usize {
        self.choice_order
            .iter()
            .position(|c| *c == name)
            .expect("a declared choice")
    }

    /// The cases of a choice, as types, in the order declared; `None` for
    /// one that does not resolve (reported where it is declared).
    pub(crate) fn choice_cases(&self, name: &str) -> Vec<Option<Ty>> {
        let Some(declared) = self.declared.get(name) else {
            return Vec::new();
        };
        declared
            .decl
            .cases
            .iter()
            .map(|case| self.resolve(case))
            .collect()
    }

    /// The case of the choice `choice` that a value of type `found` is:
    /// its index (SPEC.md §7.29.4).
    fn case_of(&self, found: &Ty, choice: &str) -> Option<usize> {
        self.choice_cases(choice)
            .iter()
            .position(|case| case.as_ref().is_some_and(|case| widens(found, case)))
    }

    /// The base of a refinement, as a type (SPEC.md §7.23.1); `None` when
    /// it is not a value or the refinements refine each other in a cycle
    /// (reported where they are declared).
    pub(crate) fn refined_base(&self, name: &str) -> Option<Ty> {
        let base = self.declared.get(name)?.decl.refines.as_ref()?;
        let mut seen = vec![name];
        let mut next = base;
        while let Some(declared) = self.declared.get(next.name.text.as_str())
            && let Some(further) = &declared.decl.refines
        {
            if seen.contains(&next.name.text.as_str()) {
                return None;
            }
            seen.push(&next.name.text);
            next = further;
        }
        match self.resolve(base)? {
            Ty::List(_) | Ty::Option(_) | Ty::EntityRef(_) => None,
            Ty::ValueRef(name) if self.is_shape(&name) => None,
            ty => Some(ty),
        }
    }

    /// The index of a refinement among the program's refinements.
    fn refinement_index(&self, name: &str) -> usize {
        self.refinement_order
            .iter()
            .position(|r| *r == name)
            .unwrap_or(0)
    }

    /// The refinements an expression of type `found` must be proved to
    /// meet to have the type `target`, outermost last; `None` when it
    /// cannot have that type (SPEC.md §7.23.3). A refinement fits where
    /// its base does, also inside a `List` or an `Option`; a base becomes
    /// a refinement where its rules are proved.
    fn narrowing(&self, found: &Ty, target: &Ty) -> Option<Vec<usize>> {
        if widens(found, target) {
            return Some(Vec::new());
        }
        let Ty::Refined { name, base } = target else {
            return None;
        };
        // A refinement becomes another only along one chain: a sibling
        // does not fit through the base they share (SPEC.md §7.23.3).
        if matches!(found, Ty::Refined { .. }) && !widens(target, found) {
            return None;
        }
        let mut steps = self.narrowing(found, base)?;
        steps.push(self.refinement_index(name));
        Some(steps)
    }

    /// The declaration of a combination with its fields (SPEC.md §7.31),
    /// when `ty` is one or a refinement of one.
    fn combination(&self, ty: &Ty) -> Option<(&'a str, &'a entia_syntax::ast::Decl)> {
        let Ty::ValueRef(name) = ty.plain() else {
            return None;
        };
        let declared = self.declared.get(name.as_str())?;
        let decl = declared.decl;
        (decl.expanded && !decl.has_broken_members)
            .then_some((decl.name.as_ref()?.text.as_str(), decl))
    }

    /// How a combination of type `found` fits where `target` is expected
    /// (SPEC.md §7.31.4): the sides to take, outermost first, and the
    /// refinements the last of them must then be proved to meet; `None`
    /// when no side fits.
    fn through_sides(&self, found: &Ty, target: &Ty) -> Option<(Vec<Take>, Vec<usize>)> {
        let (name, decl) = self.combination(found)?;
        for side in &decl.sides {
            let Some(side_ty) = self.resolve(side) else {
                continue;
            };
            let take = match side_ty.plain() {
                Ty::ValueRef(own) => {
                    let Some(own_decl) = self.declared.get(own.as_str()).map(|d| d.decl) else {
                        continue;
                    };
                    let fields: Option<Vec<usize>> = own_decl
                        .fields
                        .iter()
                        .map(|f| decl.fields.iter().position(|g| g.name.text == f.name.text))
                        .collect();
                    let Some(fields) = fields else {
                        continue;
                    };
                    Take::Shape {
                        shape: self.value_index(own),
                        fields,
                    }
                }
                _ => {
                    let Some(field) = decl
                        .fields
                        .iter()
                        .position(|f| f.name.text == crate::combination::VALUE_FIELD)
                    else {
                        continue;
                    };
                    Take::Field {
                        value: self.value_index(name),
                        field,
                    }
                }
            };
            if let Some(steps) = self.narrowing(&side_ty, target) {
                return Some((vec![take], steps));
            }
            if let Some((rest, steps)) = self.through_sides(&side_ty, target) {
                let mut takes = vec![take];
                takes.extend(rest);
                return Some((takes, steps));
            }
        }
        None
    }

    /// The type of the side without fields of a combination, at any
    /// depth: the type of its field `value` (SPEC.md §7.31.2).
    fn plain_side(&self, ty: &Ty) -> Option<Ty> {
        let (_, decl) = self.combination(ty)?;
        let field = decl
            .fields
            .iter()
            .find(|f| f.name.text == crate::combination::VALUE_FIELD)?;
        self.resolve(&field.ty)
    }

    /// `typed`, a combination, as the side `target` (SPEC.md §7.31.4);
    /// as it is when no side fits.
    fn as_side(&mut self, span: Span, typed: Typed, target: &Ty) -> Typed {
        let Some(found) = &typed.ty else {
            return typed;
        };
        let Some((takes, steps)) = self.through_sides(found, target) else {
            return typed;
        };
        let expr = typed.expr.map(|of| {
            let of = take_sides(of, takes);
            self.refine(span, of, steps)
        });
        Typed::of(target.clone(), expr)
    }

    /// `StructuredString`, when the program has it (SPEC.md §7.31.7): the
    /// standard library declares it in Entia.
    fn structured_string(&self) -> Option<Ty> {
        let ty = Ty::ValueRef(STRUCTURED_STRING.to_string());
        self.combination(&ty)?;
        Some(ty)
    }

    /// A text with names inside as a `StructuredString` (SPEC.md
    /// §7.31.7): the finished text `joined`, the text as written, the
    /// names, and their values as `Primitive`s. A `String` when the
    /// program has no `StructuredString`.
    fn structured(
        &self,
        joined: Expr,
        written: String,
        names: Vec<Expr>,
        values: Vec<(Ty, Expr)>,
    ) -> Typed {
        let Some(ty) = self.structured_string() else {
            return Typed::of(Ty::String, Some(joined));
        };
        let (_, decl) = self.combination(&ty).expect("a combination");
        let placeholder = Ty::ValueRef(PLACEHOLDER.to_string());
        let Some(placeholder_decl) = self.declared.get(PLACEHOLDER).map(|d| d.decl) else {
            return Typed::of(Ty::String, Some(joined));
        };
        let mut placeholders = Vec::new();
        for (name, (ty, expr)) in names.into_iter().zip(values) {
            let ty = ty.plain().clone();
            let Some(case) = self.case_of(&ty, TEXT_VALUE) else {
                return Typed::of(Ty::String, Some(joined));
            };
            let content = Expr::Case {
                choice: self.choice_index(TEXT_VALUE),
                case,
                of: Box::new(expr),
            };
            let mut parts = [("name", Some(name)), ("content", Some(content))];
            let fields: Option<Vec<Expr>> = placeholder_decl
                .fields
                .iter()
                .map(|f| {
                    parts
                        .iter_mut()
                        .find(|(n, _)| *n == f.name.text)
                        .and_then(|(_, e)| e.take())
                })
                .collect();
            let Some(fields) = fields else {
                return Typed::of(Ty::String, Some(joined));
            };
            placeholders.push(Expr::Record {
                value: self.value_index(PLACEHOLDER),
                fields,
            });
        }
        let mut given = vec![
            (crate::combination::VALUE_FIELD, joined),
            ("pattern", Expr::Text(written)),
            (
                "placeholders",
                Expr::List {
                    element: placeholder,
                    items: placeholders,
                },
            ),
        ];
        let mut fields = Vec::new();
        for field in &decl.fields {
            let Some(at) = given.iter().position(|(name, _)| *name == field.name.text) else {
                return Typed::of(Ty::String, Some(given.swap_remove(0).1));
            };
            fields.push(given[at].1.clone());
        }
        Typed::of(
            ty,
            Some(Expr::Record {
                value: self.value_index(STRUCTURED_STRING),
                fields,
            }),
        )
    }

    /// Marks `of` as the places where it is proved to meet each of these
    /// refinements (SPEC.md §7.23.3).
    fn refine(&mut self, span: Span, mut of: Expr, steps: Vec<usize>) -> Expr {
        for refinement in steps {
            of = self.at(span, of);
            let Expr::At { site, .. } = &of else {
                unreachable!("`at` marks a place");
            };
            self.refine_sites.push((*site, refinement));
        }
        of
    }

    /// The index of a value among the program's values, in path order.
    fn value_index(&self, name: &str) -> usize {
        let shape = self.shape_order.iter().position(|s| *s == name);
        match shape {
            Some(index) => self.value_order.len() + index,
            None => self
                .value_order
                .iter()
                .position(|v| *v == name)
                .unwrap_or(0),
        }
    }

    /// Why `=` and `/=` are not for this type, when they are not: it has
    /// a shape in it (SPEC.md §7.18.4), or a type parameter that stands
    /// for any type (§7.22.3).
    fn not_compared(&self, ty: &Ty) -> Option<String> {
        match ty {
            Ty::ValueRef(name) => match self.limits.get(name) {
                Some(true) => None,
                Some(false) => Some(format!(
                    "`{name}` stands for any type; give it the limit `Value` to compare it"
                )),
                None if self.is_shape(name) => {
                    Some("a shape is not compared, compare its fields".to_string())
                }
                // A value that keeps a function is compared too: two
                // kept functions are equal when they are the same written
                // function (SPEC.md §7.50.8).
                None => None,
            },
            Ty::List(inner) | Ty::Option(inner) => self.not_compared(inner),
            // Compare their ids or fields (SPEC.md §7.28.2).
            Ty::Aggregate(_) | Ty::Unidentified(_) => {
                Some("an aggregate is not compared, compare its fields".to_string())
            }
            // Like an aggregate (SPEC.md §7.54): an entity is not a value.
            Ty::EntityRef(_) => {
                Some("an entity is not compared, compare its identity or fields".to_string())
            }
            _ => None,
        }
    }

    /// An argument for a parameter whose type is the shape `shape`: a
    /// value, or another shape, that has every field of the shape with the
    /// same type (SPEC.md §7.18.3). The function receives those fields.
    fn fit(&mut self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, arg: &ValueExpr, shape: &str) -> Typed {
        let typed = self.infer(cx, scope, arg, false);
        let Some(found) = &typed.ty else {
            return Typed::failed();
        };
        let wanted = Ty::ValueRef(shape.to_string());
        if *found.plain() == wanted {
            return typed;
        }
        let expected = format!("a value that fits the shape `{shape}`");
        // A refinement of a value fits as its base (SPEC.md §7.23.3).
        let Ty::ValueRef(name) = found.plain() else {
            let found = format!("`{}`", ty_text(found));
            self.type_mismatch(scope, arg, &expected, &found);
            return Typed::failed();
        };
        let (Some(from), Some(to)) = (
            self.declared.get(name.as_str()).map(|d| d.decl),
            self.declared.get(shape).map(|d| d.decl),
        ) else {
            return Typed::failed();
        };
        let mut fields = Vec::new();
        let mut problems = Vec::new();
        for field in &to.fields {
            let own = from
                .fields
                .iter()
                .position(|f| f.name.text == field.name.text);
            match own {
                None => problems.push(format!(
                    "it has no field `{}: {}`",
                    field.name.text,
                    crate::actions::type_text(&field.ty)
                )),
                Some(index) => {
                    let (have, want) = (
                        self.resolve(&from.fields[index].ty),
                        self.resolve(&field.ty),
                    );
                    match (have, want) {
                        (Some(have), Some(want)) if have != want => problems.push(format!(
                            "its field `{}` is `{}`, not `{}`",
                            field.name.text,
                            ty_text(&have),
                            ty_text(&want)
                        )),
                        _ => fields.push(index),
                    }
                }
            }
        }
        if !problems.is_empty() {
            if !(from.has_broken_members || to.has_broken_members) {
                self.report(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        scope.path,
                        arg.span,
                        format!(
                            "`{name}` does not fit the shape `{shape}`: {}",
                            problems.join("; ")
                        ),
                    )
                    .with_expected(expected)
                    .with_found(name.clone()),
                );
            }
            return Typed::failed();
        }
        let index = self.value_index(shape);
        Typed::of(
            wanted,
            typed.expr.map(|of| Expr::Shape {
                of: Box::new(of),
                shape: index,
                fields,
            }),
        )
    }

    /// Checks every function of the program and returns the typed form of
    /// those without a diagnostic, in path order (all of them, in an
    /// accepted program).
    pub(crate) fn functions(&mut self, files: &[File<'a>]) -> Vec<RunFunction> {
        // Function and command names are unique together (SPEC.md §7.17.1).
        let mut first: HashMap<&str, (&str, Span, bool)> = HashMap::new();
        for file in files {
            let (name, is_function) = match (&file.syntax.function, &file.syntax.command) {
                // What is in the quotes is not an operator: it has no name.
                (Some(function), _)
                    if function
                        .operator
                        .as_ref()
                        .is_some_and(|o| operator_word(&o.text).is_none()) =>
                {
                    continue;
                }
                (Some(function), _) => (&function.name, true),
                (None, Some(command)) => (&command.name, false),
                _ => continue,
            };
            let constant = file.syntax.constant.is_some();
            match first.get(name.text.as_str()) {
                // A command may have the name of a function of the
                // standard library that is written in Entia; a function
                // of its name and types is reported below (§7.24.5).
                Some((path, _, _)) if path.starts_with(".entia/libraries/") && !constant => {}
                Some((path, span, first_is_function)) if is_function || *first_is_function => {
                    let kind = if constant {
                        "constant"
                    } else if !*first_is_function {
                        "command"
                    } else if name.text.contains(".operator") {
                        "operator"
                    } else {
                        "function"
                    };
                    self.report(
                        Diagnostic::new(
                            Code::DuplicateDeclaration,
                            file.path,
                            name.span,
                            format!("the {kind} `{}` is already declared in {path}", name.text),
                        )
                        .with_found(name.text.clone())
                        .with_related(*path, *span, "first declared here"),
                    );
                }
                Some(_) => {}
                None => {
                    first.insert(&name.text, (file.path, name.span, is_function));
                }
            }
        }

        // Headers: the first function of each name is what a call names.
        // Those with type parameters come last: in the run form their uses
        // follow the other functions (SPEC.md §7.22.5).
        let (mut declared, with_type_parameters): (Vec<_>, Vec<_>) = files
            .iter()
            .filter_map(|f| Some((f.path, f.syntax.function.as_ref()?)))
            .partition(|(_, function): &(&'a str, &'a Function)| {
                // One with a parameter that takes a function is typed for
                // each use, as a generic one is (SPEC.md §7.39.5).
                function.type_parameters.is_empty()
                    && !function.params.iter().any(|p| p.ty.name.text == "function")
            });
        let plain = declared.len();
        declared.extend(with_type_parameters);
        self.instance_base = plain;
        self.instances.clear();
        self.lambdas.clear();
        self.kept_types.clear();
        self.kept_cases.clear();
        self.unusable.clear();
        let mut signatures: HashMap<&'a str, Signature> = HashMap::new();
        let mut operators: Vec<Operator<'a>> = Vec::new();
        for (index, (path, function)) in declared.iter().enumerate() {
            let before_header = self.out.len();
            let entered = self.enter_type_parameters(path, function);
            if let (Some(operator), Some(type_parameter)) =
                (&function.operator, function.type_parameters.first())
                && operator_word(&operator.text).is_some()
                && !self.standard
            {
                self.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        *path,
                        type_parameter.name.span,
                        "an generic operator is not supported yet; write a \
                         function",
                    )
                    .with_found("generic operator"),
                );
            }
            let well_formed =
                self.operator_header(path, function) && function.type_parameters.is_empty();
            // A function of the standard library is not declared again
            // (SPEC.md §7.21.3).
            if function.operator.is_none()
                && !self.standard
                && !path.starts_with(".entia/libraries/")
                && let Some(standard) = self.library.function_for(
                    called_name(&function.name.text),
                    &entia_syntax::ast::function_file_name(
                        called_name(&function.name.text),
                        &function.params,
                    ),
                )
            {
                self.report(
                    Diagnostic::new(
                        Code::DuplicateDeclaration,
                        *path,
                        function.name.span,
                        format!(
                            "`{}` is declared in the standard library for these types ({}) \
                             and cannot be declared again",
                            called_name(&function.name.text),
                            standard.path
                        ),
                    )
                    .with_found(called_name(&function.name.text).to_string()),
                );
            }
            let stem = file_stem(path);
            let named = function
                .operator
                .as_ref()
                .is_none_or(|o| operator_word(&o.text).is_some());
            let required = match &function.operator {
                Some(_) => function.name.text.clone(),
                None if is_constant(function) => format!("{}.constant", function.name.text),
                None => entia_syntax::ast::function_file_name(
                    called_name(&function.name.text),
                    &function.params,
                ),
            };
            // A case of an enumeration is declared in the enumeration's
            // file (SPEC.md §7.53.3).
            let case = is_constant(function)
                && function
                    .name
                    .text
                    .split_once('.')
                    .is_some_and(|(owner, member)| {
                        self.declared.get(owner).is_some_and(|d| d.path == *path)
                            && self
                                .enumeration_cases(owner)
                                .is_some_and(|cases| cases.iter().any(|c| c.name.text == member))
                    });
            if named && required != stem && !case {
                self.report(crate::file_name_mismatch(
                    path,
                    function.name.span,
                    called_name(&function.name.text),
                    stem,
                    &required,
                ));
            }
            if is_constant(function) {
                self.constant_owner(path, function);
            }
            let mut seen: HashMap<&str, Span> = HashMap::new();
            for param in &function.params {
                match seen.get(param.name.text.as_str()) {
                    Some(first) => self.report(
                        Diagnostic::new(
                            Code::DuplicateParameter,
                            *path,
                            param.name.span,
                            format!("the parameter `{}` is declared twice", param.name.text),
                        )
                        .with_found(param.name.text.clone())
                        .with_related(*path, *first, "first declared here"),
                    ),
                    None => {
                        seen.insert(&param.name.text, param.name.span);
                    }
                }
            }
            for (ty, is_param) in function
                .params
                .iter()
                .map(|p| (&p.ty, true))
                .chain((!function.result_inferred).then_some((&function.result, false)))
            {
                // A shape of the standard library asks for operators: it
                // is only a limit (SPEC.md §7.24.2).
                if entered && ty.args.is_none() && self.library.shape(&ty.name.text).is_some() {
                    self.report(
                        Diagnostic::new(
                            Code::MisplacedShape,
                            *path,
                            ty.name.span,
                            format!(
                                "`{}` is a shape of the standard library and only a limit: \
                                 write `<Item: {}>` and `Item` here",
                                ty.name.text, ty.name.text
                            ),
                        )
                        .with_found(ty.name.text.clone()),
                    );
                    continue;
                }
                // A shape is the type of a parameter, and only that
                // (SPEC.md §7.18.2).
                if is_param
                    && ty.args.is_none()
                    && self.is_shape(&ty.name.text)
                    && function.operator.is_none()
                {
                    if entered && self.asks(&ty.name.text) {
                        self.report(
                            Diagnostic::new(
                                Code::MisplacedShape,
                                *path,
                                ty.name.span,
                                format!(
                                    "`{}` asks for operators or functions, so it is only a \
                                     limit: write `<Item: {}>` and `Item` here",
                                    ty.name.text, ty.name.text
                                ),
                            )
                            .with_found(ty.name.text.clone()),
                        );
                    }
                    continue;
                }
                // The type parameters of this header were reported.
                if !entered {
                    continue;
                }
                // `function(Item): Bool`, the type of a parameter (SPEC.md
                // §7.39.1): its types are checked, one by one.
                // A function given to a function reads, and may give, whole
                // entities and aggregates as the function does (SPEC.md
                // §7.58.1): the same rule for each of its types.
                if is_param && ty.name.text == "function" && function.operator.is_none() {
                    for inner in ty.args.iter().flatten() {
                        self.type_ref(path, inner);
                        if inner.name.text != "function" {
                            let whole = whole_inside(inner);
                            self.line_type_use(path, whole, true, false, true);
                            self.aggregate_type_use(path, whole, true);
                        }
                    }
                    continue;
                }
                self.type_ref(path, ty);
                // A function reads a whole entity or aggregate given to it
                // (SPEC.md §7.55, §7.58): a parameter of a function, not of
                // an operator, may be one, inside any nesting of `List` and
                // `Option`. One rule for both concepts.
                let reads = function.operator.is_none();
                let inner = match reads {
                    true => whole_inside(ty),
                    false => ty,
                };
                self.line_type_use(path, inner, reads, false, true);
                self.aggregate_type_use(path, inner, reads);
            }
            let reads_entities = function.operator.is_none();
            let no_entity = |ty: Option<Ty>| ty.filter(|t| reads_entities || !mentions_entity(t));
            signatures
                .entry(function.name.text.as_str())
                .or_insert_with(|| Signature {
                    index,
                    params: function
                        .params
                        .iter()
                        .map(|p| no_entity(self.resolve(&p.ty)))
                        .collect(),
                    // A constant without its type written has the type of
                    // its value, worked out below (SPEC.md §7.42.1).
                    result: match function.result_inferred {
                        true => None,
                        false => no_entity(self.resolve(&function.result)),
                    },
                    type_parameters: function
                        .type_parameters
                        .iter()
                        .map(|s| {
                            let value =
                                s.limit.text == "Value" || self.shape_decl(&s.limit.text).is_some();
                            (s.name.text.clone(), value)
                        })
                        .collect(),
                    shapes: function
                        .type_parameters
                        .iter()
                        .map(|s| {
                            self.shape_decl(&s.limit.text)
                                .is_some()
                                .then(|| s.limit.text.clone())
                        })
                        .collect(),
                });
            // The first operator of each name is what a use finds.
            if let Some(operator) = &function.operator
                && well_formed
                && signatures[function.name.text.as_str()].index == index
                && let Some(params) = function
                    .params
                    .iter()
                    .map(|p| self.resolve(&p.ty))
                    .collect::<Option<Vec<Ty>>>()
            {
                operators.push(Operator {
                    symbol: &operator.text,
                    params,
                    name: &function.name.text,
                    requires: !function.requires.is_empty(),
                });
            }
            if entered {
                self.leave_type_parameters(function);
            }
            if index >= plain && (!entered || self.out.len() != before_header) {
                self.unusable.insert(function.name.text.clone());
            }
        }
        // A file named after a function whose header did not parse: calls
        // of it are not reported (SPEC.md §3.4).
        let broken: HashSet<&str> = files
            .iter()
            .filter(|f| f.syntax.broken_function)
            .map(|f| file_stem(f.path))
            .collect();

        let cyclic = self.recursive_functions(&declared);
        let overloads = shapes::overloads(&declared);
        let requires: HashSet<&'a str> = declared
            .iter()
            .filter(|(_, f)| !f.requires.is_empty())
            .map(|(_, f)| f.name.text.as_str())
            .collect();
        self.overload_rules(&declared, &overloads);
        // The types of the constants without their type written (SPEC.md
        // §7.42.1), worked out before anything uses them: each after the
        // constants its value names, and again while one more gets its type
        // (a constant a shape asks for may be reached only through a generic
        // call). This only works out types: what it reports and records is
        // dropped, and every constant is checked below like any function,
        // with all the types known.
        let order = inferred_order(&declared[..plain]);
        loop {
            let mut progress = false;
            for &index in &order {
                let (path, function) = declared[index];
                let Some(signature) = signatures.get(function.name.text.as_str()) else {
                    continue;
                };
                if function.has_broken_members
                    || signature.index != index
                    || signature.result.is_some()
                {
                    continue;
                }
                let saved = self.save();
                let typed = self.function(
                    path,
                    function,
                    &Cx {
                        signatures: &signatures,
                        overloads: &overloads,
                        requires: &requires,
                        broken: &broken,
                        operators: &operators,
                    },
                );
                let clean = self.out.len() == saved.out;
                self.restore(saved);
                if let Some(result) = typed.filter(|_| clean).and_then(|t| t.refined.result)
                    && let Some(signature) = signatures.get_mut(function.name.text.as_str())
                {
                    signature.result = Some(result);
                    progress = true;
                }
            }
            if !progress {
                break;
            }
        }
        let cx = Cx {
            signatures: &signatures,
            overloads: &overloads,
            requires: &requires,
            broken: &broken,
            operators: &operators,
        };

        // A generic function is checked once for every type
        // they can stand for (SPEC.md §7.22.3).
        for (index, (path, function)) in declared.iter().enumerate().skip(plain) {
            let name = &function.name.text;
            if function.has_broken_members || cyclic.contains(&index) {
                self.unusable.insert(name.clone());
            }
            if self.unusable.contains(name) || !self.enter_type_parameters(path, function) {
                continue;
            }
            let before = self.out.len();
            self.witnessing = Some(name.clone());
            self.function(path, function, &cx);
            self.witnessing = None;
            self.leave_type_parameters(function);
            if self.out.len() != before {
                self.unusable.insert(name.clone());
            } else if !shapes::limited(&signatures[name.as_str()])
                && !function.params.iter().any(|p| p.ty.name.text == "function")
                && !function.type_parameters.is_empty()
            {
                // Proved for every type: a `String` is as unknown to the
                // proofs as any type, so the use with `String` stands
                // for them all (SPEC.md §7.22.6). A `String` need not fit
                // a shape: such a function is proved for each use
                // (§7.24.3).
                self.instance(
                    name,
                    vec![Ty::String; function.type_parameters.len()],
                    Vec::new(),
                );
            }
        }

        for file in files {
            if let Some(decl) = &file.syntax.decl
                && decl.kind == DeclKind::Value
            {
                // A value with type parameters: its rules are typed for
                // every type, and proved for those made from it
                // (SPEC.md §7.49.2).
                if !decl.type_parameters.is_empty() {
                    if self.value_type_parameters(file.path, decl, false) {
                        self.enter_value_type_parameters(file.path, decl);
                        self.value_invariants(file.path, decl, &cx);
                        self.leave_value_type_parameters(decl);
                    }
                    continue;
                }
                self.value_invariants(file.path, decl, &cx);
            }
        }
        // The invariants of aggregates and entities that read data (SPEC.md
        // §7.44, §7.45).
        for file in files {
            if let Some(decl) = &file.syntax.decl
                && matches!(decl.kind, DeclKind::Aggregate | DeclKind::Entity)
            {
                self.aggregate_rules(file.path, decl, &cx);
            }
        }
        // The rules of entities' deletions that read data (SPEC.md
        // §7.25.2), before any action that drops an entity is read.
        for file in files {
            if let Some(action) = &file.syntax.action
                && action.kind == entia_syntax::ast::ActionKind::Delete
                && let Some(declared) = self.declared.get(action.aggregate.text.as_str())
                && declared.decl.kind == DeclKind::Entity
            {
                self.deletion_rules(file.path, declared.decl, action, &cx);
            }
        }

        // What a call of each command needs and gives (SPEC.md §7.52),
        // before any function or command is checked: commands call each
        // other, and a function's call of one is reported as such.
        for file in files {
            if let Some(command) = &file.syntax.command {
                let sig = self.command_sig(&command.body);
                self.commands.insert(command.name.text.clone(), sig);
            }
        }
        // Which commands always wait before they end (SPEC.md §7.51.2):
        // the least set closed under calls, so a circle (`E0248`) waits
        // only through an operation.
        loop {
            let mut changed = false;
            for file in files {
                if let Some(command) = &file.syntax.command
                    && !self.commands[&command.name.text].asks
                    && self.asked(&command.body.body) == Asked::Yes
                {
                    if let Some(sig) = self.commands.get_mut(&command.name.text) {
                        sig.asks = true;
                    }
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        let mut out = Vec::new();
        for (path, function) in &declared[..plain] {
            if function.has_broken_members {
                continue;
            }
            let before = self.out.len();
            let typed = self.function(path, function, &cx);
            if self.out.len() == before
                && let Some(typed) = typed
            {
                out.push(typed);
            }
        }
        // The commands (SPEC.md §7.26), before the uses of
        // generic functions, which their calls may add.
        for file in files {
            if let Some(command) = &file.syntax.command {
                let before = self.out.len();
                let typed = self.effect_command(file.path, command, &command.body, &cx);
                if self.out.len() == before
                    && !command.has_broken_members
                    && let Some(typed) = typed
                {
                    self.typed_commands.push(typed);
                }
            }
        }
        self.command_cycles();
        // The data of change actions (SPEC.md §7.12.11).
        for file in files {
            if let Some(action) = &file.syntax.action
                && !action.has_broken_members
                && let Some(data) = self.action_data(file.path, action, &cx)
            {
                self.action_data.push(data);
            }
            // The data of constructors (SPEC.md §7.25.1).
            if let Some(action) = &file.syntax.action
                && !action.has_broken_members
                && let Some(data) = self.constructor_data(file.path, action, &cx)
            {
                self.action_data.push(data);
            }
        }
        if std::env::var_os("ENTIA_BODIES").is_some() && self.out.is_empty() {
            self.actions = files
                .iter()
                .filter_map(|f| Some((f.path, f.syntax.action.as_ref()?)))
                .collect();
            self.bodies(&cx);
        }
        // Each use of a generic function, once for each list
        // of types (SPEC.md §7.22.5); a use may need further ones.
        let mut next = 0;
        while let Some(instance) = self.instances.get(next).cloned() {
            next += 1;
            // A lambda was made where it is written (SPEC.md §7.39.5).
            if let Some(made) = instance.made {
                out.push(*made);
                continue;
            }
            let Some((path, function)) = declared[plain..]
                .iter()
                .find(|(_, f)| f.name.text == instance.generic)
            else {
                continue;
            };
            if next > 1000 {
                self.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        *path,
                        function.name.span,
                        format!(
                            "`{}` is used with more than 1000 different lists of types",
                            function.name.text
                        ),
                    )
                    .with_found("more than 1000 uses of a generic function"),
                );
                break;
            }
            self.type_parameters = function
                .type_parameters
                .iter()
                .map(|s| s.name.text.clone())
                .zip(instance.types.iter().cloned())
                .collect();
            self.given = instance.given.clone();
            self.run_name = Some(instance.name.clone());
            let typed = self.function(path, function, &cx);
            self.given.clear();
            self.type_parameters.clear();
            if let Some(mut typed) = typed {
                typed.name = instance.name;
                out.push(typed);
            }
        }
        // What a call of a field that keeps a function calls (SPEC.md
        // §7.50.5), now that every function kept so is known.
        self.kept_bodies(&mut out);
        self.operator_cycles(&declared, &signatures, &cyclic, &out);
        self.agreements(&cx, &declared[..plain]);
        out
    }

    /// What §7.22.1 and §7.22.2 ask of the type parameters of a function;
    /// then they are declared as shapes
    /// without fields until `leave_type_parameters`. `false` when they cannot
    /// be.
    fn enter_type_parameters(&mut self, path: &'a str, function: &'a Function) -> bool {
        if function.type_parameters.is_empty() {
            return true;
        }
        let mut ok = true;
        let mut seen: Vec<&str> = Vec::new();
        let mut in_params = Vec::new();
        for param in &function.params {
            type_names(&param.ty, &mut in_params);
        }
        for type_parameter in &function.type_parameters {
            let name = type_parameter.name.text.as_str();
            let mut problem = None;
            if seen.contains(&name) {
                problem = Some((
                    Code::DuplicateDeclaration,
                    type_parameter.name.span,
                    format!("the type parameter `{name}` is declared twice"),
                ));
            } else if (self.declared.contains_key(name) && !path.starts_with(".entia/libraries/"))
                || self.library.is_type(name)
                || matches!(name, "Type" | "Value" | "Entity" | "Aggregate")
            {
                problem = Some((
                    Code::DuplicateDeclaration,
                    type_parameter.name.span,
                    format!(
                        "`{name}` is already the name of a type; a type parameter needs a \
                         name of its own"
                    ),
                ));
            }
            seen.push(name);
            if problem.is_some() {
                ok = false;
            }
            let limit = match type_parameter.limit.text.as_str() {
                "Type" | "Value" => None,
                shape if self.shape_decl(shape).is_some() => None,
                "Entity" | "Aggregate" => Some((
                    Code::NotYetSupported,
                    type_parameter.limit.span,
                    format!(
                        "a function has no entities or aggregates yet, so `{name}` cannot be \
                         limited to `{}`; write `Type` or `Value`",
                        type_parameter.limit.text
                    ),
                )),
                other => Some((
                    Code::UnknownLimit,
                    type_parameter.limit.span,
                    format!(
                        "`{other}` is not a limit of a type parameter; write `Type` (any \
                         type), `Value`, `Entity`, `Aggregate` or a shape"
                    ),
                )),
            };
            let unused = (!in_params.contains(&name)).then(|| {
                (
                    Code::TypeParameterNotInParameters,
                    type_parameter.name.span,
                    format!(
                        "no parameter has `{name}` in its type, so a use cannot tell what \
                         `{name}` stands for"
                    ),
                )
            });
            // Reported with the header: a function with any of these is
            // not entered again.
            for (code, span, message) in [problem, limit, unused].into_iter().flatten() {
                self.report(
                    Diagnostic::new(code, path, span, message).with_found(match code {
                        Code::NotYetSupported => "type parameter limited to an entity",
                        _ => name,
                    }),
                );
            }
        }
        if !ok {
            return false;
        }
        let shapes: Vec<Option<&'a entia_syntax::ast::Decl>> = function
            .type_parameters
            .iter()
            .map(|s| self.shape_decl(&s.limit.text))
            .collect();
        for (type_parameter, shape) in function.type_parameters.iter().zip(shapes) {
            // Limited by a shape, the type parameter has its fields
            // (SPEC.md §7.24.3).
            // In a function of the standard library a type parameter
            // hides a type of the program with its name (SPEC.md §7.41.2).
            let hidden = self.declared.insert(
                &type_parameter.name.text,
                crate::Declared {
                    kind: DeclKind::Shape,
                    path,
                    decl: shape.unwrap_or(&type_parameter.unknown),
                },
            );
            if let Some(hidden) = hidden {
                self.hidden.push((&type_parameter.name.text, hidden));
            }
            self.limits.insert(
                type_parameter.name.text.clone(),
                type_parameter.limit.text == "Value" || shape.is_some(),
            );
            if let Some(shape) = shape {
                self.shape_limits
                    .insert(type_parameter.name.text.clone(), shape);
            }
        }
        true
    }

    fn leave_type_parameters(&mut self, function: &'a Function) {
        for type_parameter in &function.type_parameters {
            self.declared.remove(type_parameter.name.text.as_str());
            self.limits.remove(&type_parameter.name.text);
            self.shape_limits.remove(&type_parameter.name.text);
        }
        for (name, hidden) in std::mem::take(&mut self.hidden) {
            self.declared.insert(name, hidden);
        }
    }

    /// The index in the run form of `generic` for these types.
    fn instance(&mut self, generic: &str, types: Vec<Ty>, given: Vec<Given>) -> usize {
        let mut name = generic.to_string();
        if !types.is_empty() {
            name.push_str(&format!(
                "<{}>",
                types.iter().map(ty_text).collect::<Vec<_>>().join(", ")
            ));
        }
        if !given.is_empty() {
            name.push_str(&format!(
                "({})",
                given
                    .iter()
                    .map(|g| g.name.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
        let index = match self.instances.iter().position(|i| i.name == name) {
            Some(index) => index,
            None => {
                self.instances.push(Instance {
                    generic: generic.to_string(),
                    types,
                    given,
                    name,
                    made: None,
                });
                self.instances.len() - 1
            }
        };
        self.instance_base + index
    }

    /// The type of an argument whose type `peek` does not know: a literal
    /// as on its own, a list by its first item that has a type.
    fn guess(&self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr) -> Option<Ty> {
        match &e.ungrouped().kind {
            ValueExprKind::List(items) => items
                .iter()
                .find_map(|item| {
                    self.peek(cx, scope, item)
                        .or_else(|| self.guess(cx, scope, item))
                })
                .map(|item| Ty::List(Box::new(item))),
            _ => natural(e),
        }
    }

    /// The result type of a call of a generic function, from
    /// the types of the arguments alone; nothing is reported.
    fn peek_type_parameters(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        signature: &Signature,
        args: &[ValueExpr],
    ) -> HashMap<String, Ty> {
        let mut bound = HashMap::new();
        for literal in [false, true] {
            for (arg, param) in args.iter().zip(&signature.params) {
                let found = match literal {
                    false => self.peek(cx, scope, arg),
                    true => match self.peek(cx, scope, arg) {
                        None => self.guess(cx, scope, arg),
                        Some(_) => None,
                    },
                };
                if let (Some(param), Some(found)) = (param, found) {
                    let mut tried = bound.clone();
                    if self
                        .bind(param, &found, &signature.type_parameters, &mut tried)
                        .is_ok()
                    {
                        bound = tried;
                    }
                }
            }
        }
        // Then the functions given, in order (SPEC.md §7.39.4): what a
        // lambda gives back says what the result of its parameter is.
        for (arg, param) in args.iter().zip(&signature.params) {
            let Some(Ty::Function { params, result }) = param else {
                continue;
            };
            let mut tried = bound.clone();
            let found = match &arg.ungrouped().kind {
                ValueExprKind::Lambda {
                    params: names,
                    body,
                    ..
                } if names.len() == params.len() => {
                    for ((_, written), pattern) in names.iter().zip(params) {
                        if let Some(found) = written.as_ref().and_then(|t| self.resolve(t)) {
                            let mut with = tried.clone();
                            if self
                                .bind(pattern, &found, &signature.type_parameters, &mut with)
                                .is_ok()
                            {
                                tried = with;
                            }
                        }
                    }
                    if !params
                        .iter()
                        .all(|p| self.all_bound(p, &signature.type_parameters, &tried))
                    {
                        bound = tried;
                        continue;
                    }
                    let mut inner: Scope<'_> = scope.clone();
                    for ((name, _), pattern) in names.iter().zip(params) {
                        inner
                            .lets
                            .push((name.text.as_str(), Some(self.stands_for(pattern, &tried))));
                    }
                    self.peek(cx, &inner, body)
                        .or_else(|| self.guess(cx, &inner, body))
                        .map(|found| (result.as_ref().clone(), found))
                }
                ValueExprKind::Name(name) if scope.named(name).is_none() => match scope
                    .function(name)
                {
                    Some(parameter) => Some(Ty::Function {
                        params: parameter.params.clone(),
                        result: Box::new(parameter.result.clone()),
                    }),
                    None => cx
                        .signatures
                        .get(name.as_str())
                        .filter(|s| s.type_parameters.is_empty())
                        .and_then(|s| {
                            Some(Ty::Function {
                                params: s.params.iter().cloned().collect::<Option<Vec<Ty>>>()?,
                                result: Box::new(s.result.clone()?),
                            })
                        }),
                }
                .map(|found| {
                    (
                        Ty::Function {
                            params: params.clone(),
                            result: result.clone(),
                        },
                        found,
                    )
                }),
                _ => None,
            };
            if let Some((pattern, found)) = found
                && self
                    .bind(&pattern, &found, &signature.type_parameters, &mut tried)
                    .is_ok()
            {
                bound = tried;
            }
        }
        bound
    }

    /// A call of a generic function (SPEC.md §7.22.4): the
    /// types of the arguments say what each stands for.
    fn call_with_type_parameters(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &Name,
        key: &str,
        args: &[ValueExpr],
        signature: &Signature,
    ) -> Typed {
        // A function of the standard library is given through a lambda
        // (SPEC.md §7.39.3).
        for (arg, param) in args.iter().zip(&signature.params) {
            if let (Some(Ty::Function { .. }), ValueExprKind::Name(given)) =
                (param, &arg.ungrouped().kind)
                && scope.named(given).is_none()
                && scope.function(given).is_none()
                && !cx.overloads.contains_key(given.as_str())
                && self.library.is_function(given)
            {
                self.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        scope.path,
                        arg.span,
                        format!(
                            "`{given}` of the standard library is not given by name yet: write \
                             a lambda that calls it"
                        ),
                    )
                    .with_found("standard function as an argument"),
                );
                for (arg, param) in args.iter().zip(&signature.params) {
                    if !matches!(param, Some(Ty::Function { .. })) {
                        self.infer(cx, scope, arg, true);
                    }
                }
                return Typed::failed();
            }
        }
        let bound = self.peek_type_parameters(cx, scope, signature, args);
        // Two arguments that give one type parameter two types.
        for (arg, param) in args.iter().zip(&signature.params) {
            let (Some(param), Some(found)) = (param, self.peek(cx, scope, arg)) else {
                continue;
            };
            let mut again = bound.clone();
            if let Err((type_parameter, first)) =
                self.bind(param, &found, &signature.type_parameters, &mut again)
            {
                let expected = format!(
                    "`{}`, which `{type_parameter}` stands for in this call of `{}`",
                    ty_text(&first),
                    name.text
                );
                self.type_mismatch(scope, arg, &expected, &format!("`{}`", ty_text(&found)));
                for arg in args {
                    self.infer(cx, scope, arg, true);
                }
                return Typed::failed();
            }
        }
        let missing: Vec<&str> = signature
            .type_parameters
            .iter()
            .map(|(n, _)| n.as_str())
            .filter(|n| !bound.contains_key(*n))
            .collect();
        if !missing.is_empty() {
            let before = self.out.len();
            for (arg, param) in args.iter().zip(&signature.params) {
                if !matches!(param, Some(Ty::Function { .. })) {
                    self.infer(cx, scope, arg, false);
                }
            }
            if self.out.len() == before && !self.unusable.contains(key) {
                self.report(
                    Diagnostic::new(
                        Code::TypeNotKnown,
                        scope.path,
                        name.span,
                        format!(
                            "the arguments do not say what `{}` stands for in this call of \
                             `{}`; give an argument whose type is known, such as a parameter \
                             or a `let`",
                            missing.join("`, `"),
                            name.text
                        ),
                    )
                    .with_found(missing.join(", ")),
                );
            }
            return Typed::failed();
        }
        for ((type_parameter, _), shape) in signature.type_parameters.iter().zip(&signature.shapes)
        {
            let Some(decl) = shape.as_deref().and_then(|s| self.shape_decl(s)) else {
                continue;
            };
            let ty = &bound[type_parameter];
            let problems = self.misfit(cx, ty, decl, 0);
            if !problems.is_empty() {
                let shape = shape.as_deref().unwrap_or_default();
                self.report(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        scope.path,
                        name.span,
                        format!(
                            "`{}` does not fit the shape `{shape}`, which limits `{type_parameter}` \
                             of `{}`: {}",
                            ty_text(ty),
                            name.text,
                            problems.join(", ")
                        ),
                    )
                    .with_expected(format!("a type that fits the shape `{shape}`"))
                    .with_found(ty_text(ty)),
                );
                for arg in args {
                    self.infer(cx, scope, arg, true);
                }
                return Typed::failed();
            }
        }
        for (type_parameter, value) in &signature.type_parameters {
            let ty = &bound[type_parameter];
            let any = |ty: &Ty| {
                fn names(ty: &Ty, out: &mut Vec<String>) {
                    match ty {
                        Ty::ValueRef(name) => out.push(name.clone()),
                        Ty::List(inner) | Ty::Option(inner) => names(inner, out),
                        _ => {}
                    }
                }
                let mut out = Vec::new();
                names(ty, &mut out);
                out
            };
            let problem = any(ty).into_iter().find_map(|n| match self.limits.get(&n) {
                Some(false) if *value => Some(format!(
                    "`{n}` stands for any type, and `{type_parameter}` of `{}` stands for a value; \
                     give `{n}` the limit `Value`",
                    name.text
                )),
                Some(_) => None,
                None if self.is_shape(&n) => Some(format!(
                    "`{n}` is a shape; a type parameter does not stand for a shape"
                )),
                None => None,
            });
            if let Some(problem) = problem {
                self.report(
                    Diagnostic::new(Code::TypeMismatch, scope.path, name.span, problem)
                        .with_expected(match value {
                            true => "a value",
                            false => "a type",
                        })
                        .with_found(ty_text(ty)),
                );
                for arg in args {
                    self.infer(cx, scope, arg, true);
                }
                return Typed::failed();
            }
        }
        // A function is given to a parameter that takes one (SPEC.md
        // §7.39): it is not an argument of the run form; what its calls
        // get after their own arguments comes after the other arguments.
        let make = self.witnessing.is_none() && !self.unusable.contains(key);
        let own = self.witnessing.as_deref() == Some(key) || self.checking.as_deref() == Some(key);
        let mut functions: Vec<Option<(Given, Vec<Expr>)>> = Vec::new();
        let mut typed: Vec<Typed> = Vec::new();
        for (arg, param) in args.iter().zip(&signature.params) {
            let param = param.as_ref().map(|p| self.stands_for(p, &bound));
            match &param {
                Some(Ty::Function { params, result }) => {
                    // A function calls itself with the functions it was
                    // given, so that its uses are finitely many.
                    if own
                        && !matches!(&arg.ungrouped().kind, ValueExprKind::Name(n)
                            if scope.named(n).is_none() && scope.function(n).is_some())
                    {
                        self.report(
                            Diagnostic::new(
                                Code::NotYetSupported,
                                scope.path,
                                arg.span,
                                format!(
                                    "`{}` calls itself with another function than the one it \
                                     was given",
                                    name.text
                                ),
                            )
                            .with_found("call of itself with another function"),
                        );
                        functions.push(None);
                        continue;
                    }
                    functions
                        .push(self.function_argument(cx, scope, name, arg, params, result, make));
                }
                _ => typed.push(self.expr(cx, scope, arg, Self::expect_of(&param))),
            }
        }
        let result = signature
            .result
            .as_ref()
            .map(|r| self.stands_for(r, &bound));
        let types: Vec<Ty> = signature
            .type_parameters
            .iter()
            .map(|(n, _)| bound[n].clone())
            .collect();
        if let Some(own) = &self.witnessing {
            // Checked for every type: there is nothing to run. A function
            // calls itself with its own type parameters only, so that its
            // uses are finitely many.
            if own == key
                && signature
                    .type_parameters
                    .iter()
                    .zip(&types)
                    .any(|((n, _), ty)| *ty != Ty::ValueRef(n.clone()))
            {
                self.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        scope.path,
                        name.span,
                        format!(
                            "`{}` calls itself with other types than its own type parameters",
                            name.text
                        ),
                    )
                    .with_found("call of itself with other types"),
                );
            }
            return Typed {
                ty: result,
                expr: None,
            };
        }
        if self.unusable.contains(key) {
            return Typed {
                ty: result,
                expr: None,
            };
        }
        let exprs: Option<Vec<Expr>> = typed.into_iter().map(|t| t.expr).collect();
        let functions: Option<Vec<(Given, Vec<Expr>)>> = functions.into_iter().collect();
        let (Some(mut exprs), Some(functions)) = (exprs, functions) else {
            return Typed {
                ty: result,
                expr: None,
            };
        };
        let mut given = Vec::new();
        for (function, captured) in functions {
            given.push(function);
            exprs.extend(captured);
        }
        let function = self.instance(key, types, given);
        Typed {
            ty: result,
            expr: Some(self.at(
                name.span,
                Expr::Call {
                    function,
                    args: exprs,
                },
            )),
        }
    }

    /// What is given to a parameter that takes a function of these types
    /// (SPEC.md §7.39.2, §7.39.3): a lambda, the name of a function, or
    /// a parameter of this function that takes a function. With it, what
    /// its calls get after their own arguments.
    #[allow(clippy::too_many_arguments)]
    fn function_argument(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        callee: &Name,
        arg: &ValueExpr,
        params: &[Ty],
        result: &Ty,
        make: bool,
    ) -> Option<(Given, Vec<Expr>)> {
        let asked = Ty::Function {
            params: params.to_vec(),
            result: Box::new(result.clone()),
        };
        let expected = format!("`{}`", ty_text(&asked));
        match &arg.ungrouped().kind {
            ValueExprKind::Lambda {
                params: names,
                arrow,
                body,
            } => {
                if names.len() != params.len() {
                    self.report(
                        Diagnostic::new(
                            Code::ArgumentCount,
                            scope.path,
                            *arrow,
                            format!(
                                "`{}` asks here for a function of {} argument(s); this lambda \
                                 names {}",
                                callee.text,
                                params.len(),
                                names.len()
                            ),
                        )
                        .with_expected(params.len().to_string())
                        .with_found(names.len().to_string()),
                    );
                    return None;
                }
                let mut ok = true;
                for (k, ((name, written), ty)) in names.iter().zip(params).enumerate() {
                    // A name of the lambda is new here, as a `let` is.
                    let first = names[..k].iter().any(|(n, _)| n.text == name.text)
                        || scope.named(&name.text).is_some()
                        || scope.function(&name.text).is_some();
                    if first {
                        ok = false;
                        self.report(
                            Diagnostic::new(
                                Code::DuplicateLet,
                                scope.path,
                                name.span,
                                format!(
                                    "`{}` is already a name here; give the lambda's parameter \
                                     another name",
                                    name.text
                                ),
                            )
                            .with_found(name.text.clone()),
                        );
                    }
                    if let Some(written) = written {
                        self.type_ref(scope.path, written);
                        if let Some(found) = self.resolve(written)
                            && found != *ty
                        {
                            ok = false;
                            self.report(
                                Diagnostic::new(
                                    Code::TypeMismatch,
                                    scope.path,
                                    written.name.span,
                                    format!(
                                        "expected `{}`, found `{}`",
                                        ty_text(ty),
                                        ty_text(&found)
                                    ),
                                )
                                .with_expected(ty_text(ty))
                                .with_found(ty_text(&found)),
                            );
                        }
                    }
                }
                // What the lambda reads of the function it is written in
                // (SPEC.md §7.39.5): each name once, in the order read.
                let mut read = Vec::new();
                names_read(body, &mut read);
                let mut captured: Vec<(&str, Ty, Expr)> = Vec::new();
                // The parameters around it that take a function, which it
                // calls or passes on.
                let mut passed: Vec<&FunctionParameter<'_>> = Vec::new();
                for name in read {
                    if names.iter().any(|(n, _)| n.text == name)
                        || captured.iter().any(|(n, ..)| *n == name)
                    {
                        continue;
                    }
                    let field = scope.acting.is_some()
                        && self.peek(cx, scope, &ValueExpr {
                            kind: ValueExprKind::Name(name.to_string()),
                            span: body.span,
                        })
                        .is_some();
                    if scope.named(name).is_none() && !field {
                        if let Some(parameter) = scope.function(name)
                            && !passed.iter().any(|p| p.name == name)
                        {
                            passed.push(parameter);
                        }
                        continue;
                    }
                    let outside = ValueExpr {
                        kind: ValueExprKind::Name(name.to_string()),
                        span: body.span,
                    };
                    let typed = self.infer(cx, scope, &outside, true);
                    match (typed.ty, typed.expr) {
                        (Some(ty), Some(expr)) => captured.push((name, ty, expr)),
                        _ => ok = false,
                    }
                }
                // A test of states by the dimension's name reads the tests
                // worked out around the lambda (SPEC.md §7.7).
                if state_tests::by_name(body) {
                    for (k, (name, ty)) in scope.params.iter().enumerate() {
                        if state_tests::is_name(name)
                            && !captured.iter().any(|(n, ..)| n == name)
                            && let Some(ty) = ty
                        {
                            captured.push((name, ty.clone(), Expr::Param(k)));
                        }
                    }
                }
                let own_tests = scope.acting.as_ref().zip(scope.fields).and_then(|(acting, owner)| {
                    let decl = self.declared.get(owner)?.decl;
                    let pairs = state_tests::pairs(decl, [&**body]);
                    for (k, (d, s)) in pairs.iter().enumerate() {
                        let test = bodies::in_states(&acting.own, owner, *d, &[*s]);
                        captured.push((state_tests::name(k), Ty::Bool, test));
                    }
                    Some((decl, pairs))
                });
                let mut inner = Scope {
                    path: scope.path,
                    names: "a parameter of this lambda, or a parameter or an earlier let of \
                            what it is written in",
                    params: names
                        .iter()
                        .zip(params)
                        .map(|((n, _), ty)| (n.text.as_str(), Some(ty.clone())))
                        .collect(),
                    lets: Vec::new(),
                    vars: HashSet::new(),
                    known: HashSet::new(),
                    cases: HashMap::new(),
                    fields: None,
                    acting: None,
                    functions: Vec::new(),
                };
                let mut run_names: Vec<String> =
                    names.iter().map(|(n, _)| n.text.clone()).collect();
                let mut captured: Vec<(String, Ty, Expr)> = captured
                    .into_iter()
                    .map(|(name, ty, expr)| {
                        inner.params.push((name, Some(ty.clone())));
                        run_names.push(name.to_string());
                        (name.to_string(), ty, expr)
                    })
                    .collect();
                for parameter in passed {
                    let mut given = None;
                    if let Some((function, places)) = &parameter.given {
                        let mut inside = Vec::new();
                        for (&place, (name, ty)) in places.iter().zip(&function.captures) {
                            inside.push(inner.params.len());
                            inner.params.push(("", Some(ty.clone())));
                            let name = format!("{}.{name}", parameter.name);
                            run_names.push(name.clone());
                            captured.push((name, ty.clone(), Expr::Param(place)));
                        }
                        given = Some((function.clone(), inside));
                    }
                    inner.functions.push(FunctionParameter {
                        name: parameter.name,
                        params: parameter.params.clone(),
                        result: parameter.result.clone(),
                        given,
                    });
                }
                let outer = (self.state_owner, self.state_pairs.clone());
                if let (Some(_), Some((decl, pairs))) = (&scope.acting, own_tests) {
                    (self.state_owner, self.state_pairs) = (Some(decl), pairs);
                }
                let sites = std::mem::take(&mut self.sites);
                let refine_sites = std::mem::take(&mut self.refine_sites);
                let typed = self.expr(cx, &inner, body, Expect::Type(result));
                (self.state_owner, self.state_pairs) = outer;
                let sites = std::mem::replace(&mut self.sites, sites);
                let refine_sites = std::mem::replace(&mut self.refine_sites, refine_sites);
                let expr = typed.expr?;
                if !ok || !make {
                    return None;
                }
                let run = self
                    .run_name
                    .clone()
                    .unwrap_or_else(|| file_stem(scope.path).to_string());
                let known = self
                    .lambdas
                    .iter()
                    .find(|(of, path, span, _)| {
                        *of == run && path == scope.path && *span == arg.span
                    })
                    .map(|(.., index)| *index);
                let index = match known {
                    Some(index) => index,
                    None => {
                        let number = self.lambdas.iter().filter(|(of, ..)| *of == run).count() + 1;
                        let name = format!("{run}.lambda{number}");
                        let made = RunFunction {
                            name: name.clone(),
                            params: run_names
                                .into_iter()
                                .zip(&inner.params)
                                .map(|(name, (_, ty))| {
                                    Some(crate::core::Field {
                                        name,
                                        ty: ty.as_ref()?.erased(),
                                    })
                                })
                                .collect::<Option<Vec<_>>>()?,
                            result: result.erased(),
                            requires: Vec::new(),
                            path: scope.path.to_string(),
                            sites,
                            let_types: Vec::new(),
                            body: vec![Stmt::Return(expr)],
                            commits: Vec::new(),
                            refined: crate::run::Refined {
                                params: inner
                                    .params
                                    .iter()
                                    .map(|(_, ty)| ty.clone())
                                    .collect::<Option<Vec<_>>>()?,
                                result: Some(result.clone()),
                                lets: Vec::new(),
                                sites: refine_sites,
                                ensures: Vec::new(),
                            },
                        };
                        self.instances.push(Instance {
                            generic: self.checking.clone().unwrap_or_default(),
                            types: Vec::new(),
                            given: Vec::new(),
                            name,
                            made: Some(Box::new(made)),
                        });
                        let index = self.instance_base + self.instances.len() - 1;
                        self.lambdas
                            .push((run, scope.path.to_string(), arg.span, index));
                        index
                    }
                };
                let name = self.instances[index - self.instance_base].name.clone();
                let (captures, exprs): (Vec<(String, Ty)>, Vec<Expr>) = captured
                    .into_iter()
                    .map(|(n, ty, expr)| ((n, ty), expr))
                    .unzip();
                Some((
                    Given {
                        function: index,
                        name,
                        captures,
                    },
                    exprs,
                ))
            }
            ValueExprKind::Name(name) => {
                if let Some((_, ty)) = scope.named(name) {
                    let found = match ty {
                        Some(ty) => format!("`{}`", ty_text(&ty)),
                        None => "a value".to_string(),
                    };
                    self.type_mismatch(scope, arg, &expected, &found);
                    return None;
                }
                // A parameter of this function that takes a function is
                // passed on.
                if let Some(parameter) = scope.function(name) {
                    let found = Ty::Function {
                        params: parameter.params.clone(),
                        result: Box::new(parameter.result.clone()),
                    };
                    if found != asked {
                        self.type_mismatch(
                            scope,
                            arg,
                            &expected,
                            &format!("`{}`", ty_text(&found)),
                        );
                        return None;
                    }
                    let (given, places) = parameter.given.clone()?;
                    return Some((given, places.into_iter().map(Expr::Param).collect()));
                }
                // A function of the program, by its name (SPEC.md
                // §7.39.3): of several, the one for these types.
                let key = match Self::is_overloaded(cx, name) {
                    true => self.overload(cx, name, params),
                    false => cx.signatures.get_key_value(name.as_str()).map(|(k, _)| *k),
                };
                let Some(signature) = key.and_then(|k| cx.signatures.get(k)) else {
                    if !cx.broken.contains(name.as_str()) {
                        let as_name = Name {
                            text: name.clone(),
                            span: arg.span,
                        };
                        self.report(
                            Diagnostic::new(
                                Code::UnknownFunction,
                                scope.path,
                                arg.span,
                                format!(
                                    "the program has no function `{name}` to give here; {expected} \
                                     is asked for"
                                ),
                            )
                            .with_expected("a function")
                            .with_found(name.clone())
                            .with_fix(suggestion(
                                &as_name,
                                cx.signatures.keys().copied().filter(|k| !k.contains('.')),
                            )),
                        );
                    }
                    return None;
                };
                let key = key?;
                self.chose(scope.path, arg.span, name, key);
                if !signature.type_parameters.is_empty()
                    || signature
                        .params
                        .iter()
                        .any(|p| matches!(p, Some(Ty::Function { .. })))
                {
                    self.report(
                        Diagnostic::new(
                            Code::NotYetSupported,
                            scope.path,
                            arg.span,
                            format!(
                                "`{name}` has type parameters or takes a function itself; it is \
                                 not given by name yet: write a lambda that calls it"
                            ),
                        )
                        .with_found("generic function as an argument"),
                    );
                    return None;
                }
                // Its rules are proved where it is called: in a lambda
                // that is where the program says so.
                if cx.requires.contains(key) {
                    self.report(
                        Diagnostic::new(
                            Code::NotYetSupported,
                            scope.path,
                            arg.span,
                            format!(
                                "`{name}` states `requires`; it is not given by name yet: write \
                                 a lambda that calls it"
                            ),
                        )
                        .with_found("function with requires as an argument"),
                    );
                    return None;
                }
                let found = Ty::Function {
                    params: signature
                        .params
                        .iter()
                        .cloned()
                        .collect::<Option<Vec<Ty>>>()?,
                    result: Box::new(signature.result.clone()?),
                };
                if found != asked {
                    self.type_mismatch(scope, arg, &expected, &format!("`{}`", ty_text(&found)));
                    return None;
                }
                make.then(|| {
                    (
                        Given {
                            function: signature.index,
                            name: key.to_string(),
                            captures: Vec::new(),
                        },
                        Vec::new(),
                    )
                })
            }
            _ => {
                let typed = self.infer(cx, scope, arg, false);
                // What a field keeps (SPEC.md §7.50.3): the function that
                // calls it is given, with what the field holds.
                if typed.ty.as_ref() == Some(&asked) {
                    let held = typed.expr?;
                    return make.then(|| self.kept_argument(&asked, held));
                }
                let found = match typed.ty {
                    Some(ty) => format!("`{}`", ty_text(&ty)),
                    None => "an expression".to_string(),
                };
                self.type_mismatch(
                    scope,
                    arg,
                    &format!("a lambda or the name of a function ({expected})"),
                    &found,
                );
                None
            }
        }
    }

    /// What §7.24.5 asks of functions that share a name.
    fn overload_rules(
        &mut self,
        declared: &[(&'a str, &'a Function)],
        overloads: &HashMap<&'a str, Vec<&'a str>>,
    ) {
        for (path, function) in declared {
            // A function of the standard library: the program's function
            // of its name is the one reported (`E0200`).
            if function.operator.is_some() || path.starts_with(".entia/libraries/") {
                continue;
            }
            let name = function.name.text.as_str();
            let called = entia_syntax::ast::called_name(name);
            let several = overloads.get(called).is_some_and(|keys| keys.len() > 1);
            if !several {
                continue;
            }
            if name == called {
                // A file not named after the function (E0213).
                continue;
            }
            if function.params.is_empty() {
                let other = overloads[called]
                    .iter()
                    .find(|k| **k != name)
                    .copied()
                    .unwrap_or_default();
                self.report(
                    Diagnostic::new(
                        Code::DuplicateDeclaration,
                        *path,
                        function.name.span,
                        format!(
                            "`{called}` is also declared for types (`{other}.entia`); a \
                             function without parameters cannot share its name"
                        ),
                    )
                    .with_found(called.to_string()),
                );
                continue;
            }
        }
    }

    /// What §7.20.2 and §7.20.3 ask of the header of an operator; `true`
    /// for a function, and for an operator that a use can be matched
    /// against.
    fn operator_header(&mut self, path: &'a str, function: &'a Function) -> bool {
        let Some(operator) = &function.operator else {
            return true;
        };
        let symbol = operator.text.as_str();
        if self.standard {
            return true;
        }
        if operator_word(symbol).is_none() {
            let message = match symbol {
                "=" | "/=" => format!(
                    "`{symbol}` means the same for every value and cannot be declared; write \
                     a function for another kind of equal"
                ),
                _ => format!(
                    "`{symbol}` is not an operator; the operators that can be declared are \
                     `+`, `-`, `*`, `<`, `<=`, `>`, `>=`, `not`, `and`, `or` and `implies`"
                ),
            };
            self.report(
                Diagnostic::new(Code::UnknownOperator, path, operator.span, message)
                    .with_expected("an operator")
                    .with_found(symbol.to_string()),
            );
            return false;
        }
        let count = function.params.len();
        let (fits, expected, takes) = match symbol {
            "not" => (
                count == 1,
                "1",
                "one operand, so its operator has one parameter",
            ),
            "-" => (
                count == 1 || count == 2,
                "1 or 2",
                "one or two operands, so its operator has one or two parameters",
            ),
            _ => (
                count == 2,
                "2",
                "two operands, so its operator has two parameters",
            ),
        };
        if !fits {
            self.report(
                Diagnostic::new(
                    Code::OperatorParameters,
                    path,
                    operator.span,
                    format!("`{symbol}` has {takes}; found {count}"),
                )
                .with_expected(expected)
                .with_found(count.to_string()),
            );
            return false;
        }
        let mut own = false;
        let mut known = true;
        for param in &function.params {
            if param.ty.args.is_some() {
                self.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        path,
                        param.ty.name.span,
                        "an operator on a list or an option is not supported yet",
                    )
                    .with_found("operator on a list or an option"),
                );
                known = false;
                continue;
            }
            match self.resolve(&param.ty) {
                // Operators come from the base (SPEC.md §7.23.4).
                Some(Ty::Refined { name, base }) => {
                    self.report(
                        Diagnostic::new(
                            Code::OperatorParameters,
                            path,
                            param.ty.name.span,
                            format!(
                                "`{name}` refines `{}` and has the operators of `{}`; an \
                                 operator is declared for the base",
                                ty_text(base.plain()),
                                ty_text(base.plain())
                            ),
                        )
                        .with_expected("a type that is not a refinement")
                        .with_found(name.clone()),
                    );
                    known = false;
                }
                Some(Ty::ValueRef(name)) if !self.is_shape(&name) => own = true,
                Some(Ty::ValueRef(_) | Ty::EntityRef(_)) | None => known = false,
                Some(_) => {}
            }
        }
        if let Some(standard) = self.library.get(&function.name.text) {
            self.report(
                Diagnostic::new(
                    Code::DuplicateDeclaration,
                    path,
                    operator.span,
                    format!(
                        "`{symbol}` for these types is declared in the standard library ({}) \
                         and cannot be declared again",
                        standard.path
                    ),
                )
                .with_found(function.name.text.clone()),
            );
            return false;
        }
        if known && !own {
            self.report(
                Diagnostic::new(
                    Code::OperatorParameters,
                    path,
                    operator.span,
                    format!(
                        "an operator is declared for values of the program: at least one \
                         parameter of `{symbol}` must be a `value` declared in it"
                    ),
                )
                .with_expected("a parameter that is a value of the program"),
            );
        }
        known && own
    }

    /// Operators and functions must not use each other in a cycle, and an
    /// operator must not use itself in its `requires` (SPEC.md §7.20.5).
    /// The uses are known only once the expressions have their types, so
    /// this reads the typed functions; cycles of calls by name alone were
    /// reported before (`cyclic`).
    fn operator_cycles(
        &mut self,
        declared: &[(&'a str, &'a Function)],
        signatures: &HashMap<&'a str, Signature>,
        cyclic: &HashSet<usize>,
        typed: &[RunFunction],
    ) {
        // The functions without type parameters, then the uses of those
        // with (SPEC.md §7.22.5): each with its declaration.
        let plain = self.instance_base;
        let node: Vec<usize> = (0..plain)
            .chain(self.instances.iter().map(|instance| {
                declared
                    .iter()
                    .position(|(_, f)| f.name.text == instance.generic)
                    .unwrap_or(0)
            }))
            .collect();
        let mut edges: Vec<Vec<usize>> = vec![Vec::new(); node.len()];
        for function in typed {
            let index = match signatures.get(function.name.as_str()) {
                Some(signature) => signature.index,
                None => match self.instances.iter().position(|i| i.name == function.name) {
                    Some(k) => plain + k,
                    None => continue,
                },
            };
            if index >= edges.len() {
                continue;
            }
            let mut in_requires = Vec::new();
            for rule in &function.requires {
                typed_calls(&rule.expr, &mut in_requires);
            }
            for rule in &function.refined.ensures {
                typed_calls(&rule.expr, &mut in_requires);
            }
            let mut targets = Vec::new();
            typed_block_calls(&function.body, &mut targets);
            // A function or an operator may use itself in its body
            // (SPEC.md §7.19.6), not in its `requires`; a constant never
            // uses itself, also not through `constantsOf()` (§7.42.9).
            if index >= plain || !is_constant(declared[node[index]].1) {
                targets.retain(|t| *t != index);
            }
            targets.extend(in_requires);
            targets.retain(|t| *t < node.len());
            targets.sort();
            targets.dedup();
            edges[index] = targets;
        }
        for component in strongly_connected(&edges) {
            let is_cycle = component.len() > 1 || edges[component[0]].contains(&component[0]);
            let mut members: Vec<usize> = component.iter().map(|&i| node[i]).collect();
            members.sort();
            members.dedup();
            // A cycle through a function that was given (SPEC.md §7.39.7):
            // a lambda, or a use of a function that takes one.
            let through_given = component.len() > 1
                && component.iter().any(|&i| {
                    i >= plain
                        && self.instances.get(i - plain).is_some_and(|instance| {
                            instance.made.is_some() || !instance.given.is_empty()
                        })
                });
            // A cycle through the call of a function kept in a field (SPEC.md
            // §7.50.6).
            let through_kept = component.len() > 1
                && component
                    .iter()
                    .any(|&i| self.kept_types.iter().any(|k| k.call == i));
            let through_given = through_given || through_kept;
            if !is_cycle
                || members.iter().any(|i| cyclic.contains(i))
                || (!through_given
                    && members.iter().all(|&i| {
                        declared[i].1.operator.is_none() && !declared[i].1.name.text.contains('.')
                    }))
            {
                continue;
            }
            let (path, function) = declared[members[0]];
            let names: Vec<String> = members
                .iter()
                .map(|&i| declared_text(declared[i].1))
                .collect();
            let constants = members.iter().any(|&i| is_constant(declared[i].1));
            let message = if through_kept {
                let names: Vec<String> = members
                    .iter()
                    .map(|&i| match is_constant(declared[i].1) {
                        true => format!("the constant `{}`", declared[i].1.name.text),
                        false => declared_text(declared[i].1),
                    })
                    .collect();
                format!(
                    "{} may be called again through a function kept in a field; a function kept \
                     in a field must not call one of its own type, also not through others",
                    names.join(", ")
                )
            } else if constants && members.len() == 1 {
                format!(
                    "the constant `{}` uses itself; its value must be worked out without it",
                    declared[members[0]].1.name.text
                )
            } else if constants {
                let names: Vec<String> = members
                    .iter()
                    .map(|&i| match is_constant(declared[i].1) {
                        true => format!("the constant `{}`", declared[i].1.name.text),
                        false => declared_text(declared[i].1),
                    })
                    .collect();
                let (last, rest) = names.split_last().expect("a cycle has members");
                format!(
                    "{} and {last} use each other; a constant's value must be worked out \
                     without itself",
                    rest.join(", ")
                )
            } else if through_given {
                format!(
                    "{} {} called again through a function that is given as an argument; a \
                     function may call itself, but not through others",
                    names.join(", "),
                    match names.len() {
                        1 => "is",
                        _ => "are",
                    }
                )
            } else if members.len() == 1 {
                format!(
                    "{} uses itself in its `requires` or `ensures`; it may use itself only in \
                     its body",
                    names[0]
                )
            } else {
                format!(
                    "{} use each other; an operator or a function may use itself, but not \
                     through others",
                    names.join(", ")
                )
            };
            let mut diagnostic =
                Diagnostic::new(Code::RecursiveFunction, path, function.name.span, message);
            for &other in &members[1..] {
                let (other_path, other_function) = declared[other];
                diagnostic =
                    diagnostic.with_related(other_path, other_function.name.span, "in the cycle");
            }
            self.report(diagnostic);
        }
    }

    /// Each cycle of calls is reported once, at the function whose file
    /// comes first (SPEC.md §7.17.4).
    fn recursive_functions(&mut self, declared: &[(&'a str, &'a Function)]) -> HashSet<usize> {
        let mut reported = HashSet::new();
        let mut index: HashMap<&str, usize> = HashMap::new();
        for (i, (_, function)) in declared.iter().enumerate() {
            index.entry(function.name.text.as_str()).or_insert(i);
        }
        let edges: Vec<Vec<usize>> = declared
            .iter()
            .map(|(_, function)| {
                let mut names = Vec::new();
                let mut exprs = Vec::new();
                Statement::exprs(&function.body, &mut exprs);
                for (_, rule) in function.requires.iter().chain(&function.ensures) {
                    calls(rule, &mut names);
                }
                let in_requires = names.contains(&function.name.text);
                for e in exprs {
                    calls(e, &mut names);
                }
                // A function may call itself in its body (SPEC.md
                // §7.17.4), not in its `requires`; a constant never
                // uses itself (§7.42.2).
                if !in_requires && !is_constant(function) {
                    names.retain(|n| *n != function.name.text);
                }
                let mut targets: Vec<usize> = names
                    .iter()
                    .filter_map(|n| index.get(n.as_str()).copied())
                    .collect();
                targets.sort();
                targets.dedup();
                targets
            })
            .collect();
        for component in strongly_connected(&edges) {
            let cyclic = component.len() > 1 || edges[component[0]].contains(&component[0]);
            if !cyclic {
                continue;
            }
            let mut members = component.clone();
            members.sort();
            reported.extend(members.iter().copied());
            let (path, function) = declared[members[0]];
            let names: Vec<String> = members
                .iter()
                .map(|&i| format!("`{}`", declared[i].1.name.text))
                .collect();
            let constants = members.iter().any(|&i| is_constant(declared[i].1));
            let only_constants = members.iter().all(|&i| is_constant(declared[i].1));
            let message = if constants && members.len() == 1 {
                format!(
                    "the constant {} uses itself; its value must be worked out without it",
                    names[0]
                )
            } else if constants {
                format!(
                    "the {} {} use each other; a constant's value must be worked out \
                     without itself",
                    if only_constants {
                        "constants"
                    } else {
                        "constants and functions"
                    },
                    names.join(", ")
                )
            } else if members.len() == 1 {
                format!(
                    "the function {} calls itself in its `requires` or `ensures`; it may call \
                     itself only in its body",
                    names[0]
                )
            } else {
                format!(
                    "the functions {} call each other; a function may call itself, but \
                     not through other functions",
                    names.join(", ")
                )
            };
            let mut diagnostic =
                Diagnostic::new(Code::RecursiveFunction, path, function.name.span, message);
            for &other in &members[1..] {
                let (other_path, other_function) = declared[other];
                diagnostic =
                    diagnostic.with_related(other_path, other_function.name.span, "in the cycle");
            }
            self.report(diagnostic);
        }
        reported
    }

    fn function(
        &mut self,
        path: &'a str,
        function: &'a Function,
        cx: &Cx<'_, 'a>,
    ) -> Option<RunFunction> {
        // An entity type written in a function's header is a parameter it
        // reads (SPEC.md §7.55), and `E0232` in an operator's; a type
        // parameter may stand for an entity, as `Item` of `all` does for
        // the items of an owned list (§7.45.8).
        let type_parameters: Vec<&str> = function
            .type_parameters
            .iter()
            .map(|t| t.name.text.as_str())
            .collect();
        let no_entity = |written: &TypeRef, ty: Option<Ty>| {
            let mut names = Vec::new();
            type_names(written, &mut names);
            let through_parameter = names.iter().any(|n| type_parameters.contains(n));
            let reads_entities = function.operator.is_none();
            ty.filter(|t| through_parameter || reads_entities || !mentions_entity(t))
        };
        // The parameters that take a function are not parameters of the
        // run form: in a use, what each was given is called by its name,
        // and what its calls get after their own arguments comes in
        // parameters after the others (SPEC.md §7.39.5).
        let given = std::mem::take(&mut self.given);
        let run_name = self
            .run_name
            .take()
            .unwrap_or_else(|| function.name.text.clone());
        self.run_name = Some(run_name.clone());
        self.checking = Some(function.name.text.clone());
        let mut params: Vec<(&'a str, Option<Ty>)> = Vec::new();
        let mut param_names: Vec<String> = Vec::new();
        let mut functions: Vec<FunctionParameter<'a>> = Vec::new();
        for p in &function.params {
            match no_entity(&p.ty, self.resolve(&p.ty)) {
                Some(Ty::Function { params, result }) => functions.push(FunctionParameter {
                    name: p.name.text.as_str(),
                    params,
                    result: *result,
                    given: None,
                }),
                ty => {
                    params.push((p.name.text.as_str(), ty));
                    param_names.push(p.name.text.clone());
                }
            }
        }
        for (parameter, given) in functions.iter_mut().zip(given) {
            let mut places = Vec::new();
            for (name, ty) in &given.captures {
                places.push(params.len());
                params.push(("", Some(ty.clone())));
                param_names.push(format!("{}.{name}", parameter.name));
            }
            parameter.given = Some((given, places));
        }
        let mut scope = Scope {
            path,
            names: if is_constant(function) {
                "a name a constant can read: a constant has no parameters or lets"
            } else {
                "a parameter or an earlier let of this function"
            },
            params,
            lets: Vec::new(),
            vars: HashSet::new(),
            known: HashSet::new(),
            cases: HashMap::new(),
            fields: None,
            acting: None,
            functions,
        };
        // A constant without its type written gets the type of its value
        // below (SPEC.md §7.42.1).
        let mut result = match function.result_inferred {
            true => None,
            false => no_entity(&function.result, self.resolve(&function.result)),
        };
        self.sites.clear();
        self.refine_sites.clear();
        if let (Some((name, _)), true) = (function.requires.first(), function.params.is_empty()) {
            self.report(Diagnostic::new(
                Code::RequiresWithoutParameters,
                path,
                name.span,
                "`requires` says what a call must make true of its arguments; this function \
                 has no parameters",
            ));
        }
        // `requires` reads the parameters only (SPEC.md §7.19.2).
        let mut requires = Vec::new();
        let mut named: HashMap<&str, Span> = HashMap::new();
        for (name, e) in &function.requires {
            if let Some(span) = named.get(name.text.as_str()) {
                self.duplicate(Code::DuplicateInvariant, path, name, *span, "rule");
            } else {
                named.insert(&name.text, name.span);
            }
            let typed = self.expr(cx, &scope, e, Expect::Type(&Ty::Bool));
            requires.push((name.text.clone(), typed.expr));
        }
        // `ensures` reads the parameters and the result, which it calls
        // `result`: the parameter after the last (SPEC.md §7.43.2).
        let mut ensures = Vec::new();
        if let Some((first_rule, _)) = function.ensures.first() {
            if let Some(taken) = function.params.iter().find(|p| p.name.text == RESULT) {
                self.report(
                    Diagnostic::new(
                        Code::DuplicateParameter,
                        path,
                        taken.name.span,
                        "in `ensures` the name `result` is what the function gives back; a \
                         function with an `ensures` block cannot have a parameter of that name",
                    )
                    .with_related(path, first_rule.span, "the `ensures` block"),
                );
            }
            scope.params.push((RESULT, result.clone()));
            let mut named: HashMap<&str, Span> = HashMap::new();
            for (name, e) in &function.ensures {
                if let Some(span) = named.get(name.text.as_str()) {
                    self.duplicate(Code::DuplicateInvariant, path, name, *span, "rule");
                } else {
                    named.insert(&name.text, name.span);
                }
                let typed = self.expr(cx, &scope, e, Expect::Type(&Ty::Bool));
                self.sites.push(name.span);
                let site = self.sites.len() - 1;
                ensures.push(typed.expr.map(|expr| crate::run::Ensures {
                    name: name.text.clone(),
                    expr,
                    site,
                }));
            }
            scope.params.pop();
        }
        let mut first: HashMap<&str, Span> = function
            .params
            .iter()
            .map(|p| (p.name.text.as_str(), p.name.span))
            .collect();
        let mut let_types = Vec::new();
        let body = match (function.result_inferred, function.body.as_slice()) {
            // As a `let` without a type (SPEC.md §7.42.1, §7.17.5).
            (true, [Statement::Return(value)]) => {
                let typed = self.inferred_constant(cx, &scope, function, value);
                result = typed.ty;
                typed.expr.map(|e| vec![Stmt::Return(e)])
            }
            _ => self.block(
                cx,
                &mut scope,
                &mut first,
                &mut let_types,
                result.as_ref(),
                &function.body,
            ),
        };
        self.run_name = None;
        self.checking = None;
        // The run form has the types without their refinements; the
        // proofs read them with (SPEC.md §7.23.6).
        let let_types = let_types.into_iter().collect::<Option<Vec<_>>>()?;
        let refined = crate::run::Refined {
            params: scope
                .params
                .iter()
                .map(|(_, ty)| ty.clone())
                .collect::<Option<Vec<_>>>()?,
            result: result.clone(),
            lets: let_types.clone(),
            sites: std::mem::take(&mut self.refine_sites),
            ensures: ensures.into_iter().collect::<Option<Vec<_>>>()?,
        };
        Some(RunFunction {
            name: function.name.text.clone(),
            params: param_names
                .into_iter()
                .zip(&scope.params)
                .map(|(name, (_, ty))| {
                    Some(crate::core::Field {
                        name,
                        ty: ty.as_ref()?.erased(),
                    })
                })
                .collect::<Option<Vec<_>>>()?,
            result: result?.erased(),
            requires: requires
                .into_iter()
                .map(|(name, expr)| Some(RunRequires { name, expr: expr? }))
                .collect::<Option<Vec<_>>>()?,
            path: path.to_string(),
            sites: std::mem::take(&mut self.sites),
            let_types: let_types.iter().map(Ty::erased).collect(),
            body: body?,
            commits: Vec::new(),
            refined,
        })
    }

    /// What checking a function adds to the checker, so that working out a
    /// constant's type can be undone (SPEC.md §7.42.1).
    fn save(&self) -> Saved {
        Saved {
            out: self.out.len(),
            instances: self.instances.len(),
            lambdas: self.lambdas.len(),
            kept_types: self.kept_types.len(),
            kept_cases: self.kept_cases.len(),
            agreements: self.agreements.len(),
            invariants: self.invariants.len(),
            unusable: self.unusable.clone(),
            choices: self.choices.clone(),
        }
    }

    fn restore(&mut self, saved: Saved) {
        self.out.truncate(saved.out);
        self.instances.truncate(saved.instances);
        self.lambdas.truncate(saved.lambdas);
        self.kept_types.truncate(saved.kept_types);
        self.kept_cases.truncate(saved.kept_cases);
        self.agreements.truncate(saved.agreements);
        self.invariants.truncate(saved.invariants);
        self.unusable = saved.unusable;
        self.choices = saved.choices;
    }

    /// The value of a constant without its type written: its type is what
    /// the value says, as for a `let` (SPEC.md §7.42.1). A bare `none` or
    /// `[]` says no type: the constant's type must be written.
    fn inferred_constant(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        function: &Function,
        value: &ValueExpr,
    ) -> Typed {
        let bare = match &value.ungrouped().kind {
            ValueExprKind::None => Some(("none", "Option<String>")),
            ValueExprKind::List(items) if items.is_empty() => Some(("[]", "List<Int>")),
            _ => None,
        };
        if let Some((found, example)) = bare {
            self.report(
                Diagnostic::new(
                    Code::TypeNotKnown,
                    scope.path,
                    value.span,
                    format!(
                        "nothing in `{found}` says the type of the constant `{name}`; write \
                         it after the name, as in `constant {name}: {example} := {found}`",
                        name = function.name.text
                    ),
                )
                .with_expected("the constant's type, written after its name")
                .with_found(found),
            );
            return Typed::failed();
        }
        self.expr(cx, scope, value, Expect::Free)
    }

    /// A command (SPEC.md §7.26.3, §7.26.4): its parameters,
    /// its `uses` block and its body, checked as a function's body without
    /// a result.
    fn effect_command(
        &mut self,
        path: &'a str,
        command: &'a Command,
        body: &'a CommandBody,
        cx: &Cx<'_, 'a>,
    ) -> Option<RunFunction> {
        let mut seen: HashMap<&str, Span> = HashMap::new();
        let mut params = Vec::new();
        for param in &body.params {
            match seen.get(param.name.text.as_str()) {
                Some(first) => self.report(
                    Diagnostic::new(
                        Code::DuplicateParameter,
                        path,
                        param.name.span,
                        format!("the parameter `{}` is declared twice", param.name.text),
                    )
                    .with_found(param.name.text.clone())
                    .with_related(path, *first, "first declared here"),
                ),
                None => {
                    seen.insert(&param.name.text, param.name.span);
                }
            }
            self.type_ref(path, &param.ty);
            let ty = self.resolve(&param.ty);
            // Their values come from outside the program (SPEC.md §7.26.6).
            // A command that another command calls may also take values
            // that are not read from outside (SPEC.md §7.52.1).
            if let Some(ty) = &ty
                && !readable(ty)
            {
                let passes = passable(ty);
                let construct = format!("command parameter of type {}", ty_text(ty));
                let diagnostic = Diagnostic::new(
                    Code::NotYetSupported,
                    path,
                    param.ty.name.span,
                    match ty {
                        // SPEC.md §7.35.4.
                        Ty::Identity { .. } => format!(
                            "`{}` is a value of several fields, which a command does \
                                 not take as a parameter yet; take the fields and make it: \
                                 `{} {{ value := ... }}`",
                            ty_text(ty),
                            ty_text(ty)
                        ),
                        _ => format!(
                            "a parameter of a command that runs from outside is \
                                 {READABLE}; `{}` is not (a command that another command \
                                 calls may take it)",
                            ty_text(ty)
                        ),
                    },
                )
                .with_expected(READABLE)
                .with_found(construct);
                match passes {
                    true => self
                        .unreadable_params
                        .push((command.name.text.clone(), diagnostic)),
                    false => self.report(diagnostic),
                }
            }
            params.push((param.name.text.as_str(), ty.filter(passable)));
        }
        // The `uses` block (SPEC.md §7.26.3).
        let mut uses: Vec<String> = Vec::new();
        let mut named: HashMap<&str, Span> = HashMap::new();
        for name in body.uses.iter().flat_map(|u| &u.names) {
            if let Some(first) = named.get(name.text.as_str()) {
                self.report(
                    Diagnostic::new(
                        Code::DuplicateEffect,
                        path,
                        name.span,
                        format!("the effect `{}` is named twice in `uses`", name.text),
                    )
                    .with_found(name.text.clone())
                    .with_related(path, *first, "first named here"),
                );
                continue;
            }
            named.insert(&name.text, name.span);
            if self.library.is_effect(&name.text) {
                uses.push(name.text.clone());
            } else if self.declared.contains_key(name.text.as_str())
                || self.library.get(&name.text).is_some()
            {
                self.report(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        path,
                        name.span,
                        format!(
                            "expected an effect, found `{}`, which is not one",
                            name.text
                        ),
                    )
                    .with_expected("an effect")
                    .with_found(name.text.clone()),
                );
            } else {
                let effects: Vec<&str> = self.library.effects().collect();
                self.report(
                    Diagnostic::new(
                        Code::UnknownType,
                        path,
                        name.span,
                        format!("unknown effect `{}`", name.text),
                    )
                    .with_expected("an effect")
                    .with_found(name.text.clone())
                    .with_fix(suggestion(name, effects)),
                );
            }
        }
        let add = match &body.uses {
            Some(u) => u.names.last().map(|last| {
                if u.close.start.line > last.span.end.line {
                    let start = entia_diagnostics::Position {
                        line: u.close.start.line,
                        column: 1,
                    };
                    (Span { start, end: start }, "        ", "\n")
                } else {
                    let end = last.span.end;
                    (Span { start: end, end }, ", ", "")
                }
            }),
            None => {
                let end = body.open.end;
                Some((
                    Span { start: end, end },
                    "\n    uses {\n        ",
                    "\n    }\n",
                ))
            }
        };
        // The effects whose `commit` runs when the command ends well
        // (SPEC.md §7.32.2).
        let commits: Vec<String> = uses
            .iter()
            .filter(|effect| self.library.commits(effect))
            .cloned()
            .collect();
        self.loop_slots.clear();
        self.inserted_slots.clear();
        self.made_slots.clear();
        self.held_on_some_paths.clear();
        self.deleted_lets.clear();
        self.loop_floor = 0;
        self.effects = Some(EffectScope {
            uses,
            used: HashSet::new(),
            add,
        });
        let mut scope = Scope {
            path,
            names: "a parameter or an earlier let of this command",
            params,
            lets: Vec::new(),
            vars: HashSet::new(),
            known: HashSet::new(),
            cases: HashMap::new(),
            fields: None,
            acting: None,
            functions: Vec::new(),
        };
        self.sites.clear();
        self.refine_sites.clear();
        // The value it gives, and what it promises of it (SPEC.md §7.52.1,
        // §7.52.2).
        let result = body.result.as_ref().and_then(|written| {
            self.type_ref(path, written);
            let ty = self.resolve(written);
            if let Some(ty) = &ty
                && !passable(ty)
            {
                self.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        path,
                        written.name.span,
                        format!(
                            "a command gives a value, not an aggregate, an entity or a \
                             function; `{}` is not one yet",
                            ty_text(ty)
                        ),
                    )
                    .with_found(format!("command result of type {}", ty_text(ty))),
                );
            }
            ty.filter(passable)
        });
        let mut ensures = Vec::new();
        if let Some((first_rule, _)) = body.ensures.first() {
            if let Some(taken) = body.params.iter().find(|p| p.name.text == RESULT) {
                self.report(
                    Diagnostic::new(
                        Code::DuplicateParameter,
                        path,
                        taken.name.span,
                        "in `ensures` the name `result` is what the command gives back; a \
                         command with an `ensures` block cannot have a parameter of that name",
                    )
                    .with_related(path, first_rule.span, "the `ensures` block"),
                );
            }
            scope.params.push((RESULT, result.clone()));
            let mut named: HashMap<&str, Span> = HashMap::new();
            for (name, e) in &body.ensures {
                if let Some(span) = named.get(name.text.as_str()) {
                    self.duplicate(Code::DuplicateInvariant, path, name, *span, "rule");
                } else {
                    named.insert(&name.text, name.span);
                }
                let typed = self.expr(cx, &scope, e, Expect::Type(&Ty::Bool));
                self.sites.push(name.span);
                let site = self.sites.len() - 1;
                ensures.push(typed.expr.map(|expr| crate::run::Ensures {
                    name: name.text.clone(),
                    expr,
                    site,
                }));
            }
            scope.params.pop();
        }
        let mut first: HashMap<&str, Span> = body
            .params
            .iter()
            .map(|p| (p.name.text.as_str(), p.name.span))
            .collect();
        let mut let_types = Vec::new();
        self.calling = Some((command.name.text.clone(), path.to_string()));
        let typed = self.block(
            cx,
            &mut scope,
            &mut first,
            &mut let_types,
            result.as_ref(),
            &body.body,
        );
        self.calling = None;
        let effects = self.effects.take()?;
        // An effect no call uses (SPEC.md §7.26.3).
        if let Some(u) = &body.uses
            && !command.has_broken_members
        {
            for (name, removal) in u.names.iter().zip(&u.removals) {
                if effects.uses.contains(&name.text) && !effects.used.contains(&name.text) {
                    self.report(
                        Diagnostic::new(
                            Code::UnusedEffect,
                            path,
                            name.span,
                            format!(
                                "no call of this command uses `{}`; remove it from `uses`",
                                name.text
                            ),
                        )
                        .with_expected("an effect that a call uses")
                        .with_found(name.text.clone())
                        .with_fix(Some(entia_diagnostics::Fix {
                            title: format!("remove `{}` from `uses`", name.text),
                            edits: vec![entia_diagnostics::Edit {
                                span: *removal,
                                text: String::new(),
                            }],
                        })),
                    );
                }
            }
        }
        let let_types = let_types.into_iter().collect::<Option<Vec<_>>>()?;
        let refined = crate::run::Refined {
            params: scope
                .params
                .iter()
                .map(|(_, ty)| ty.clone())
                .collect::<Option<Vec<_>>>()?,
            result: result.clone(),
            lets: let_types.clone(),
            sites: std::mem::take(&mut self.refine_sites),
            ensures: ensures.into_iter().collect::<Option<Vec<_>>>()?,
        };
        if body.result.is_some() && result.is_none() {
            return None;
        }
        Some(RunFunction {
            name: command.name.text.clone(),
            params: body
                .params
                .iter()
                .zip(&scope.params)
                .map(|(p, (_, ty))| {
                    Some(crate::core::Field {
                        name: p.name.text.clone(),
                        ty: ty.as_ref()?.erased(),
                    })
                })
                .collect::<Option<Vec<_>>>()?,
            // A command that gives no value: its inner function answers
            // a `Bool` (SPEC.md §7.52.1).
            result: result.as_ref().map_or(Ty::Bool, Ty::erased),
            requires: Vec::new(),
            path: path.to_string(),
            sites: std::mem::take(&mut self.sites),
            let_types: let_types.iter().map(Ty::erased).collect(),
            body: typed?,
            commits,
            refined,
        })
    }

    /// What a call of a command needs and gives (SPEC.md §7.52), without
    /// reporting: its own check reports what is wrong in its header.
    fn command_sig(&self, body: &CommandBody) -> CommandSig {
        let ty_of = |written: &TypeRef| self.resolve(written);
        CommandSig {
            params: body.params.iter().map(|p| ty_of(&p.ty)).collect(),
            gives: body.result.is_some(),
            result: body.result.as_ref().and_then(ty_of),
            uses: body
                .uses
                .iter()
                .flat_map(|u| &u.names)
                .filter(|n| self.library.is_effect(&n.text))
                .map(|n| n.text.clone())
                .collect(),
            asks: false,
        }
    }

    /// Whether `e` is a call of a command: a call by a name that is a
    /// command and no function (SPEC.md §7.52.3).
    fn is_command_call(&self, cx: &Cx<'_, 'a>, e: &ValueExpr) -> bool {
        matches!(&e.ungrouped().kind, ValueExprKind::Call { name, .. }
            if self.commands.contains_key(&name.text)
                && !cx.signatures.contains_key(name.text.as_str()))
    }

    /// A call of a command, as a statement or as the whole value of a
    /// `let`, a `var` or an assignment (SPEC.md §7.52.3): its arguments
    /// and the type of the value it gives; `None` when it is reported.
    fn command_call(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        named: bool,
    ) -> Option<(String, Vec<Expr>, Option<Ty>)> {
        let ValueExprKind::Call { name, args, close } = &e.ungrouped().kind else {
            return None;
        };
        let sig = self.commands.get(&name.text)?.clone();
        let skip = |checker: &mut Self| {
            for arg in args {
                checker.infer(cx, scope, arg, true);
            }
        };
        let Some(effects) = &self.effects else {
            self.report(
                Diagnostic::new(
                    Code::EffectInFunction,
                    scope.path,
                    name.span,
                    format!(
                        "`{}` is a command, and functions are pure: call it from a command",
                        name.text
                    ),
                )
                .with_expected("a command")
                .with_found(format!("command {}", name.text)),
            );
            skip(self);
            return None;
        };
        let add = effects.add;
        let missing: Vec<String> = sig
            .uses
            .iter()
            .filter(|effect| !effects.uses.contains(effect))
            .cloned()
            .collect();
        for effect in &sig.uses {
            if !missing.contains(effect)
                && let Some(effects) = &mut self.effects
            {
                effects.used.insert(effect.clone());
            }
        }
        if !missing.is_empty() {
            for effect in &missing {
                self.report(
                    Diagnostic::new(
                        Code::EffectNotInUses,
                        scope.path,
                        name.span,
                        format!(
                            "the command `{}` uses the effect `{effect}`, which the `uses` block \
                             of this command does not name",
                            name.text
                        ),
                    )
                    .with_expected(format!("`{effect}` in `uses`"))
                    .with_found(format!("command {}", name.text))
                    .with_fix(add.map(|(span, before, after)| entia_diagnostics::Fix {
                        title: format!("add `{effect}` to `uses`"),
                        edits: vec![entia_diagnostics::Edit {
                            span,
                            text: format!("{before}{effect}{after}"),
                        }],
                    })),
                );
            }
            skip(self);
            return None;
        }
        if let Some((caller, path)) = &self.calling {
            self.command_calls
                .push((caller.clone(), name.text.clone(), path.clone(), name.span));
        }
        if named && !sig.gives {
            self.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    scope.path,
                    e.span,
                    format!(
                        "the command `{}` gives no value; call it as a statement of its own",
                        name.text
                    ),
                )
                .with_expected("a value")
                .with_found(format!("{}(...), which gives none", name.text)),
            );
            skip(self);
            return None;
        }
        if !named && sig.gives {
            self.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    scope.path,
                    e.span,
                    format!(
                        "the command `{}` gives a value; name it: `let x := {}(...)`",
                        name.text, name.text
                    ),
                )
                .with_expected("a statement")
                .with_found(format!("{}(...), which gives a value", name.text)),
            );
            skip(self);
            return None;
        }
        if args.len() != sig.params.len() {
            self.report(
                Diagnostic::new(
                    Code::ArgumentCount,
                    scope.path,
                    *close,
                    format!(
                        "`{}` takes {} argument(s), found {}",
                        name.text,
                        sig.params.len(),
                        args.len()
                    ),
                )
                .with_expected(sig.params.len().to_string())
                .with_found(args.len().to_string()),
            );
            skip(self);
            return None;
        }
        let typed: Vec<Option<Expr>> = args
            .iter()
            .zip(&sig.params)
            .map(|(arg, ty)| match ty {
                Some(ty) => self.check(cx, scope, arg, ty).expr,
                None => {
                    self.infer(cx, scope, arg, true);
                    None
                }
            })
            .collect();
        let args = typed.into_iter().collect::<Option<Vec<_>>>()?;
        if sig.gives && sig.result.is_none() {
            return None;
        }
        Some((name.text.clone(), args, sig.result))
    }

    /// Commands that call themselves, through others or not, are `E0248`
    /// at the first call of each (SPEC.md §7.52.4); parameters that are
    /// not read from outside are reported for commands no command calls
    /// (§7.52.1).
    fn command_cycles(&mut self) {
        let callees = |of: &str, calls: &[(String, String, String, Span)]| -> Vec<String> {
            calls
                .iter()
                .filter(|(caller, ..)| caller == of)
                .map(|(_, callee, ..)| callee.clone())
                .collect()
        };
        let calls = std::mem::take(&mut self.command_calls);
        let mut reported: HashSet<String> = HashSet::new();
        for (caller, callee, path, span) in &calls {
            if reported.contains(caller) {
                continue;
            }
            // Whether `caller` is reached again from `callee`.
            let mut seen: HashSet<String> = HashSet::new();
            let mut todo = vec![callee.clone()];
            let mut cycle = false;
            while let Some(next) = todo.pop() {
                if next == *caller {
                    cycle = true;
                    break;
                }
                if seen.insert(next.clone()) {
                    todo.extend(callees(&next, &calls));
                }
            }
            if cycle {
                reported.insert(caller.clone());
                self.report(
                    Diagnostic::new(
                        Code::RecursiveFunction,
                        path,
                        *span,
                        format!(
                            "the command `{caller}` calls itself through `{callee}`; a command \
                             may not call itself yet"
                        ),
                    )
                    .with_found(format!("command {callee}")),
                );
            }
        }
        let called: HashSet<&String> = calls.iter().map(|(_, callee, ..)| callee).collect();
        for (command, diagnostic) in std::mem::take(&mut self.unreadable_params) {
            if !called.contains(&command) {
                self.report(diagnostic);
            }
        }
    }

    /// The operation `effect.name` of a call (SPEC.md §7.26.4): its
    /// parameters and whether it gives a value; `None` when it is
    /// reported.
    fn operation_of(
        &mut self,
        path: &str,
        effect: &Name,
        name: &Name,
    ) -> Option<(&'static [Ty], Option<&'static Ty>)> {
        let operation = format!("{}.{}", effect.text, name.text);
        if let Some(declared) = self.declared.get(effect.text.as_str())
            && matches!(declared.kind, DeclKind::Aggregate | DeclKind::Entity)
        {
            let message = match (declared.kind, self.effects.is_some()) {
                (DeclKind::Aggregate, true) => format!(
                    "a constructor is called as the whole value of a `let`: `let x := \
                     {operation}(...)`"
                ),
                (DeclKind::Aggregate, false) => {
                    "a function does not create aggregates; a command does".to_string()
                }
                (_, true) => format!(
                    "a constructor is called as the whole value of a `let`: `let x := \
                     {operation}(...)`"
                ),
                (_, false) => "a function has no entities; a command makes them".to_string(),
            };
            let construct = match (declared.kind, self.effects.is_some()) {
                (DeclKind::Aggregate, _) | (_, true) => "constructor outside a let",
                (_, false) => "entities in a function",
            };
            self.report(
                Diagnostic::new(Code::NotYetSupported, path, effect.span, message)
                    .with_found(construct),
            );
            return None;
        }
        // A name that is no aggregate, entity or effect.
        if !self.declared.contains_key(effect.text.as_str())
            && !self.library.is_effect(&effect.text)
        {
            self.report(
                Diagnostic::new(
                    Code::UnknownAggregate,
                    path,
                    effect.span,
                    format!(
                        "`{}` is not an aggregate, an entity or an effect of this program",
                        effect.text
                    ),
                )
                .with_found(effect.text.clone()),
            );
            return None;
        }
        if !self.effect_in_scope(path, effect, &operation) {
            return None;
        }
        // An operation of a store is called as SPEC.md §7.28.3 says.
        if self.library.is_store(&effect.text) {
            self.mark_used(effect);
            let message = match self.library.store_operation(&effect.text, &name.text) {
                Some(crate::standard::StoreOp::Insert) => {
                    format!("`{operation}` is called as a statement of its own")
                }
                Some(_) => format!(
                    "`{operation}` is called as the whole value of a `let`: `let x := \
                     {operation}(...)`"
                ),
                None => {
                    let operations: Vec<&str> = self.library.operations(&effect.text).collect();
                    self.report(
                        Diagnostic::new(
                            Code::UnknownAction,
                            path,
                            name.span,
                            format!(
                                "the effect `{}` has no operation `{}`",
                                effect.text, name.text
                            ),
                        )
                        .with_expected(format!("an operation of `{}`", effect.text))
                        .with_found(name.text.clone())
                        .with_fix(suggestion(name, operations)),
                    );
                    return None;
                }
            };
            self.report(
                Diagnostic::new(Code::NotYetSupported, path, effect.span, message)
                    .with_found("operation of a store elsewhere"),
            );
            return None;
        }
        let library = self.library;
        match library.operation(&effect.text, &name.text) {
            Some(found) => {
                self.mark_used(effect);
                Some(found)
            }
            None => {
                let operations: Vec<&str> = library.operations(&effect.text).collect();
                self.report(
                    Diagnostic::new(
                        Code::UnknownAction,
                        path,
                        name.span,
                        format!(
                            "the effect `{}` has no operation `{}`",
                            effect.text, name.text
                        ),
                    )
                    .with_expected(format!("an operation of `{}`", effect.text))
                    .with_found(name.text.clone())
                    .with_fix(suggestion(name, operations)),
                );
                None
            }
        }
    }

    /// Whether the body being checked may call an operation of `effect`:
    /// it is a command whose `uses` block names it (SPEC.md
    /// §7.26.4); otherwise reported.
    fn effect_in_scope(&mut self, path: &str, effect: &Name, operation: &str) -> bool {
        let Some(scope) = &self.effects else {
            self.report(
                Diagnostic::new(
                    Code::EffectInFunction,
                    path,
                    effect.span,
                    format!(
                        "`{operation}` is an operation of the effect `{}`, and functions are \
                         pure: call it in a command with `uses {{ {} }}`",
                        effect.text, effect.text
                    ),
                )
                .with_expected("a command")
                .with_found(operation.to_string()),
            );
            return false;
        };
        if !scope.uses.contains(&effect.text) {
            let add = scope.add;
            self.report(
                Diagnostic::new(
                    Code::EffectNotInUses,
                    path,
                    effect.span,
                    format!(
                        "`{operation}` uses the effect `{}`, which the `uses` block of this \
                         command does not name",
                        effect.text
                    ),
                )
                .with_expected(format!("`{}` in `uses`", effect.text))
                .with_found(operation.to_string())
                .with_fix(add.map(|(span, before, after)| {
                    entia_diagnostics::Fix {
                        title: format!("add `{}` to `uses`", effect.text),
                        edits: vec![entia_diagnostics::Edit {
                            span,
                            text: format!("{before}{}{after}", effect.text),
                        }],
                    }
                })),
            );
            return false;
        }
        true
    }

    /// A call of an operation of `effect` was found (SPEC.md §7.26.3).
    fn mark_used(&mut self, effect: &Name) {
        if let Some(scope) = &mut self.effects {
            scope.used.insert(effect.text.clone());
        }
    }

    /// The arguments of a call of an operation, checked against its
    /// parameters (SPEC.md §7.17.5).
    #[allow(clippy::too_many_arguments)]
    fn operation_args(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        effect: &Name,
        name: &Name,
        args: &[ValueExpr],
        close: Span,
        params: &[Ty],
    ) -> Option<Vec<Expr>> {
        if args.len() != params.len() {
            self.report(
                Diagnostic::new(
                    Code::ArgumentCount,
                    scope.path,
                    close,
                    format!(
                        "`{}.{}` takes {} argument(s), found {}",
                        effect.text,
                        name.text,
                        params.len(),
                        args.len()
                    ),
                )
                .with_expected(params.len().to_string())
                .with_found(args.len().to_string()),
            );
            for arg in args {
                self.infer(cx, scope, arg, true);
            }
            return None;
        }
        args.iter()
            .zip(params)
            .map(|(arg, ty)| self.check(cx, scope, arg, ty).expr)
            .collect::<Vec<_>>()
            .into_iter()
            .collect()
    }

    /// A call of an operation as a statement of its own (SPEC.md §7.26.4).
    fn operation_statement(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
    ) -> Option<Stmt> {
        let ValueExprKind::Operation {
            effect,
            name,
            args,
            close,
        } = &e.kind
        else {
            self.infer(cx, scope, e, false);
            return None;
        };
        let Some((params, result)) = self.operation_of(scope.path, effect, name) else {
            for arg in args {
                self.infer(cx, scope, arg, true);
            }
            return None;
        };
        if result.is_some() {
            let operation = format!("{}.{}", effect.text, name.text);
            self.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    scope.path,
                    e.span,
                    format!(
                        "`{operation}` gives a value, and its value must be named: `let \
                         answer := {operation}(...)`"
                    ),
                )
                .with_expected("a `let`, a `var` or an assignment that names the value")
                .with_found(format!("{operation}(...) as a statement")),
            );
            for arg in args {
                self.infer(cx, scope, arg, true);
            }
            return None;
        }
        let mut args = self.operation_args(cx, scope, effect, name, args, *close, params)?;
        Some(Stmt::Write(args.pop()?))
    }

    /// `defer Effect.name(args)` (SPEC.md §7.32.3): only in front of a
    /// call of an `immediate` operation, which the word in the operation's
    /// file says; the arguments are computed at the `defer`.
    /// Whether every path through `block` calls an `immediate` operation
    /// that gives a value, or ends the command, before the block ends
    /// (SPEC.md §7.51). A loop inside may run no round, so it counts for
    /// nothing.
    /// Whether a statement waits for outside input by itself (SPEC.md
    /// §7.51.2): it names the answer of an `immediate` operation that gives
    /// a value, or it calls a command that always waits before it ends.
    fn waits_here(&self, statement: &Statement) -> bool {
        let value = match statement {
            Statement::Let { value, .. }
            | Statement::Var { value, .. }
            | Statement::Assign { value, .. } => value,
            Statement::Do(value) => {
                return matches!(&value.ungrouped().kind, ValueExprKind::Call { name, .. }
                    if self.commands.get(&name.text).is_some_and(|c| c.asks));
            }
            _ => return false,
        };
        match &value.ungrouped().kind {
            ValueExprKind::Operation { effect, name, .. } => {
                self.library.operation_kind(&effect.text, &name.text)
                    == Some(OperationKind::Immediate)
                    && self.library.operation_gives_value(&effect.text, &name.text)
            }
            ValueExprKind::Call { name, .. } => {
                self.commands.get(&name.text).is_some_and(|c| c.asks)
            }
            _ => false,
        }
    }

    /// How the runs of a command's block stand toward waiting (SPEC.md
    /// §7.51.2): a called command counts as waiting only when every run
    /// of it, to its end or to a `return`, has waited first; its own
    /// `return` does not count.
    fn asked(&self, block: &[Statement]) -> Asked {
        for statement in block {
            let here = match statement {
                _ if self.waits_here(statement) => Asked::Yes,
                Statement::Return(_) | Statement::Stop(_) => Asked::Escapes,
                // Its rounds end only by a `return`: when each round waits
                // before it, every run of the `repeat` has waited.
                Statement::Repeat { body, .. } => match self.asked(body) {
                    Asked::Yes => Asked::Yes,
                    _ => Asked::Escapes,
                },
                Statement::If {
                    then, otherwise, ..
                } => Asked::branches([
                    self.asked(then),
                    otherwise.as_deref().map_or(Asked::Not, |o| self.asked(o)),
                ]),
                Statement::When { arms, .. } => {
                    Asked::branches(arms.iter().map(|arm| self.asked(&arm.body)))
                }
                Statement::For { body, .. } | Statement::ForList { body, .. } => {
                    match self.asked(body) {
                        Asked::Escapes => Asked::Escapes,
                        _ => Asked::Not,
                    }
                }
                _ => Asked::Not,
            };
            if here != Asked::Not {
                return here;
            }
        }
        Asked::Not
    }

    fn waits(&self, block: &[Statement]) -> bool {
        block.iter().any(|statement| match statement {
            _ if self.waits_here(statement) => true,
            Statement::Return(_) | Statement::Stop(_) | Statement::Repeat { .. } => true,
            Statement::If {
                then,
                otherwise: Some(otherwise),
                ..
            } => self.waits(then) && self.waits(otherwise),
            Statement::When { arms, .. } => {
                !arms.is_empty() && arms.iter().all(|arm| self.waits(&arm.body))
            }
            _ => false,
        })
    }

    fn deferred(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        span: Span,
        call: &ValueExpr,
    ) -> Option<Stmt> {
        let ValueExprKind::Operation {
            effect,
            name,
            args,
            close,
        } = &call.ungrouped().kind
        else {
            self.infer(cx, scope, call, false);
            return None;
        };
        let skip = |checker: &mut Self| {
            for arg in args {
                checker.infer(cx, scope, arg, true);
            }
        };
        let operation = format!("{}.{}", effect.text, name.text);
        let found = if self.library.is_store(&effect.text) {
            self.store_operation(scope.path, effect, name).map(|_| None)
        } else {
            self.operation_of(scope.path, effect, name).map(Some)
        };
        let Some(found) = found else {
            skip(self);
            return None;
        };
        let kind = self.library.operation_kind(&effect.text, &name.text);
        let (Some(OperationKind::Immediate), Some((params, result))) = (kind, found) else {
            let word = kind.map_or("not `immediate`", |k| k.word());
            self.report(
                Diagnostic::new(
                    Code::DeferNotImmediate,
                    scope.path,
                    span,
                    format!(
                        "`defer` is for an `immediate` operation, and `{operation}` is `{word}`: \
                         call it without `defer`"
                    ),
                )
                .with_expected("a call of an `immediate` operation")
                .with_found(format!("{word} operation {operation}"))
                .with_fix(Some(Fix {
                    title: "call it without `defer`".to_string(),
                    edits: vec![Edit {
                        span: Span {
                            start: span.start,
                            end: effect.span.start,
                        },
                        text: String::new(),
                    }],
                })),
            );
            skip(self);
            return None;
        };
        if result.is_some() {
            self.report(
                Diagnostic::new(
                    Code::NotYetSupported,
                    scope.path,
                    span,
                    format!("`{operation}` gives a value; deferring it is not supported yet"),
                )
                .with_found("deferring an operation that gives a value"),
            );
            skip(self);
            return None;
        }
        let mut args = self.operation_args(cx, scope, effect, name, args, *close, params)?;
        Some(Stmt::Defer(Box::new(Stmt::Write(args.pop()?))))
    }

    /// A call of an operation that gives a value, as the whole expression
    /// of a `let`, a `var` or an assignment: its argument (the question)
    /// and the type of its value (SPEC.md §7.26.4).
    fn answer(&mut self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr) -> Option<(Expr, Ty)> {
        let ValueExprKind::Operation {
            effect,
            name,
            args,
            close,
        } = &e.ungrouped().kind
        else {
            return None;
        };
        let Some((params, result)) = self.operation_of(scope.path, effect, name) else {
            for arg in args {
                self.infer(cx, scope, arg, true);
            }
            return None;
        };
        let operation = format!("{}.{}", effect.text, name.text);
        let Some(result) = result else {
            self.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    scope.path,
                    e.span,
                    format!("`{operation}` gives no value; call it as a statement of its own"),
                )
                .with_expected("a value")
                .with_found(format!("{operation}(...), which gives none")),
            );
            for arg in args {
                self.infer(cx, scope, arg, true);
            }
            return None;
        };
        let mut args = self.operation_args(cx, scope, effect, name, args, *close, params)?;
        Some((args.pop()?, result.clone()))
    }

    /// `let name := Console.ask(...)`, with or without a type, or `name :=
    /// Console.ask(...)` (SPEC.md §7.27.1): the answer, a `String`, goes
    /// into `slot`, whose type is `ty` (`None`: it was reported). For a
    /// type that is not the answer's own, the answer is first held in a
    /// slot of its own and then given as any expression of its type is.
    #[allow(clippy::too_many_arguments)]
    fn ask_into(
        &mut self,
        scope: &mut Scope<'a>,
        let_types: &mut Vec<Option<Ty>>,
        value: &ValueExpr,
        asked: Option<(Expr, Ty)>,
        slot: usize,
        ty: Option<&Ty>,
        out: &mut Vec<Option<Stmt>>,
    ) {
        let Some((question, answer)) = asked else {
            out.push(None);
            return;
        };
        match ty {
            None => out.push(None),
            Some(ty) if *ty == answer => out.push(Some(Stmt::Ask { slot, question })),
            Some(ty) => {
                let holder = scope.lets.len();
                scope.lets.push(("", Some(answer.clone())));
                let_types.push(Some(answer.clone()));
                out.push(Some(Stmt::Ask {
                    slot: holder,
                    question,
                }));
                let held = Typed::of(answer, Some(Expr::Let(holder)));
                let typed = self.coerce(scope, value, held, ty);
                out.push(typed.expr.map(|value| Stmt::Let { slot, value }));
            }
        }
    }

    /// The value a command gives, put in `slot` of type `ty` (`None`: it
    /// was reported). For a type that is not the value's own, it is first
    /// held in a slot of its own and then given as any expression of its
    /// type is (SPEC.md §7.52.3).
    fn command_into(
        &mut self,
        scope: &mut Scope<'a>,
        let_types: &mut Vec<Option<Ty>>,
        value: &ValueExpr,
        call: Option<(String, Vec<Expr>, Option<Ty>)>,
        slot: usize,
        ty: Option<&Ty>,
    ) -> Vec<Option<Stmt>> {
        let Some((command, args, Some(given))) = call else {
            return vec![None];
        };
        match ty {
            None => vec![None],
            Some(ty) if *ty == given => vec![Some(Stmt::Command {
                slot: Some(slot),
                command,
                args,
            })],
            Some(ty) => {
                let holder = scope.lets.len();
                scope.lets.push(("", Some(given.clone())));
                let_types.push(Some(given.clone()));
                let held = Typed::of(given, Some(Expr::Let(holder)));
                let typed = self.coerce(scope, value, held, ty);
                vec![
                    Some(Stmt::Command {
                        slot: Some(holder),
                        command,
                        args,
                    }),
                    typed.expr.map(|value| Stmt::Let { slot, value }),
                ]
            }
        }
    }

    /// The slot of the `var` that `name` assigns; anything else is
    /// reported (SPEC.md §7.17.2).
    fn assigned(&mut self, scope: &Scope<'a>, name: &'a Name) -> Option<usize> {
        let slot = scope.lets.iter().rposition(|(n, _)| *n == name.text);
        let Some(slot) = slot else {
            let is_param = scope.params.iter().any(|(n, _)| *n == name.text);
            self.report(match is_param {
                true => Diagnostic::new(
                    Code::NotAVar,
                    scope.path,
                    name.span,
                    format!(
                        "`{}` is a parameter; only a `var` gets a new value",
                        name.text
                    ),
                ),
                false => Diagnostic::new(
                    Code::UnknownName,
                    scope.path,
                    name.span,
                    format!("`{}` is not a `var` of this function", name.text),
                )
                .with_expected("a `var` in scope")
                .with_found(name.text.clone()),
            });
            return None;
        };
        if !scope.vars.contains(&slot) {
            self.report(Diagnostic::new(
                Code::NotAVar,
                scope.path,
                name.span,
                format!(
                    "`{}` is not a `var`; only a `var` gets a new value (declare \
                     it with `var {} := ...`)",
                    name.text, name.text
                ),
            ));
        }
        Some(slot)
    }

    /// A new let, var or loop name is distinct from the parameters and the
    /// names in scope (SPEC.md §7.17.2).
    fn fresh_name(
        &mut self,
        scope: &Scope<'a>,
        first: &mut HashMap<&'a str, Span>,
        name: &'a Name,
    ) {
        if let Some(span) = first.get(name.text.as_str()) {
            self.report(
                Diagnostic::new(
                    Code::DuplicateLet,
                    scope.path,
                    name.span,
                    match scope.fields {
                        // In an action (SPEC.md §7.12.11).
                        Some(_) => format!(
                            "`{}` is already a parameter, a field or a let of this action",
                            name.text
                        ),
                        None => format!(
                            "`{}` is already a parameter or a let of this function",
                            name.text
                        ),
                    },
                )
                .with_found(name.text.clone())
                .with_related(scope.path, *span, "first declared here"),
            );
        } else {
            first.insert(&name.text, name.span);
        }
    }

    /// The statements of a block (SPEC.md §7.17.2). A let is in scope up
    /// to the end of its block; its slot stays its own.
    fn block(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        first: &mut HashMap<&'a str, Span>,
        let_types: &mut Vec<Option<Ty>>,
        result: Option<&Ty>,
        block: &'a [Statement],
    ) -> Option<Vec<Stmt>> {
        let start = scope.lets.len();
        let entered = scope.acting.clone();
        let mut told_here: Vec<Place> = Vec::new();
        let mut out = Some(Vec::new());
        let push = |out: &mut Option<Vec<Stmt>>, stmt: Option<Stmt>| match (out.as_mut(), stmt) {
            (Some(list), Some(stmt)) => list.push(stmt),
            _ => *out = None,
        };
        for statement in block {
            if let Statement::Change(change) = statement {
                let made = self.change(cx, scope, let_types, change);
                match made {
                    Some(made) => made.into_iter().for_each(|s| push(&mut out, Some(s))),
                    None => out = None,
                }
                continue;
            }
            // What a line of an action does to the aggregate: a loop over
            // an owned list, a private action.
            let own = match statement {
                Statement::ForList {
                    name, list, body, ..
                } => self.each_owned(cx, scope, first, let_types, name, list, body),
                Statement::Do(call) => self.private_call(cx, scope, let_types, call),
                _ => None,
            };
            if let Some(made) = own {
                match made {
                    Some(made) => made.into_iter().for_each(|s| push(&mut out, Some(s))),
                    None => out = None,
                }
                continue;
            }
            match statement {
                Statement::Change(_) => unreachable!("made above"),
                // A call of a command (SPEC.md §7.52.3).
                Statement::Do(value) if self.is_command_call(cx, value) => {
                    let call = self.command_call(cx, scope, value, false);
                    push(
                        &mut out,
                        call.map(|(command, args, _)| Stmt::Command {
                            slot: None,
                            command,
                            args,
                        }),
                    );
                }
                Statement::Let { name, ty, value } | Statement::Var { name, ty, value }
                    if self.is_command_call(cx, value) =>
                {
                    let declared = ty.as_ref().map(|ty| {
                        self.type_ref(scope.path, ty);
                        self.resolve(ty)
                    });
                    let call = self.command_call(cx, scope, value, true);
                    let given = call.as_ref().and_then(|(_, _, ty)| ty.clone());
                    let ty = match &declared {
                        Some(ty) => ty.clone(),
                        None => given.clone(),
                    };
                    self.fresh_name(scope, first, name);
                    let slot = scope.lets.len();
                    if matches!(statement, Statement::Var { .. }) {
                        scope.vars.insert(slot);
                    }
                    scope.lets.push((name.text.as_str(), ty.clone()));
                    let_types.push(ty.clone());
                    let made = self.command_into(scope, let_types, value, call, slot, ty.as_ref());
                    made.into_iter().for_each(|stmt| push(&mut out, stmt));
                }
                Statement::Assign { name, value } if self.is_command_call(cx, value) => {
                    let call = self.command_call(cx, scope, value, true);
                    let Some(slot) = self.assigned(scope, name) else {
                        out = None;
                        continue;
                    };
                    let ty = scope.lets[slot].1.clone();
                    let made = self.command_into(scope, let_types, value, call, slot, ty.as_ref());
                    made.into_iter().for_each(|stmt| push(&mut out, stmt));
                }
                Statement::Assign { name, value }
                    if matches!(value.ungrouped().kind, ValueExprKind::Operation { .. }) =>
                {
                    // The answer is given to the `var` (SPEC.md §7.27.1).
                    let asked = self.answer(cx, scope, value);
                    let Some(slot) = self.assigned(scope, name) else {
                        out = None;
                        continue;
                    };
                    let ty = scope.lets[slot].1.clone();
                    let mut made = Vec::new();
                    self.ask_into(scope, let_types, value, asked, slot, ty.as_ref(), &mut made);
                    made.into_iter().for_each(|stmt| push(&mut out, stmt));
                }
                Statement::Do(value) => {
                    // An action, `insert`, or another operation (SPEC.md
                    // §7.26.4, §7.28.2, §7.28.3).
                    let statements = match &value.ungrouped().kind {
                        ValueExprKind::ActionCall { .. } => {
                            self.action_call(cx, scope, value).map(|s| vec![s])
                        }
                        ValueExprKind::Operation { effect, .. }
                            if self.library.is_store(&effect.text) =>
                        {
                            self.store_statement(cx, scope, value)
                        }
                        _ => self.operation_statement(cx, scope, value).map(|s| vec![s]),
                    };
                    match statements {
                        Some(list) => list.into_iter().for_each(|s| push(&mut out, Some(s))),
                        None => push(&mut out, None),
                    }
                }
                Statement::ForList {
                    name,
                    list,
                    invariants,
                    body,
                } => {
                    // `for each x in list` (SPEC.md §7.17.2) is the loop
                    // `for each position in 0 to count(list) - 1` whose
                    // rounds start with `let x := list |> at(position)`: the
                    // list is worked out once, before the first round.
                    let typed = self.expr(cx, scope, list, Expect::Free);
                    let element = match &typed.ty {
                        Some(Ty::List(element)) => Some((**element).clone()),
                        Some(other) => {
                            let found = format!("`{}`", ty_text(other));
                            self.type_mismatch(scope, list, "a list", &found);
                            None
                        }
                        None => None,
                    };
                    // A list that cannot change (a parameter, a `let`, a
                    // field of one) is read as it is; any other list is
                    // kept in a slot of its own (a `var` may change in a
                    // round, a call is made once).
                    let items = match typed.expr {
                        Some(e) if unchanging(&e, &scope.vars) => Some(e),
                        Some(e) => {
                            let holder = scope.lets.len();
                            scope.lets.push(("", typed.ty.clone()));
                            let_types.push(typed.ty.clone());
                            push(
                                &mut out,
                                Some(Stmt::Let {
                                    slot: holder,
                                    value: e,
                                }),
                            );
                            Some(Expr::Let(holder))
                        }
                        None => None,
                    };
                    let position = scope.lets.len();
                    scope.lets.push(("", Some(Ty::Int)));
                    let_types.push(Some(Ty::Int));
                    // The invariants read what is in scope at the loop, not
                    // the item, which the first round names (SPEC.md
                    // §7.19.7).
                    let kept = self.loop_invariants(cx, scope, invariants);
                    self.fresh_name(scope, first, name);
                    let slot = scope.lets.len();
                    scope.lets.push((name.text.as_str(), element.clone()));
                    let_types.push(element.clone());
                    // An action is not called on a loop's name (SPEC.md
                    // §7.28.2).
                    self.loop_slots.insert(slot);
                    let floor = std::mem::replace(&mut self.loop_floor, scope.lets.len());
                    let body = self.block(cx, scope, first, let_types, result, body);
                    self.loop_floor = floor;
                    first.remove(name.text.as_str());
                    scope.lets[slot].0 = "";
                    let read = (|| {
                        let item = self.at(
                            list.span,
                            Expr::ListAt {
                                element: element.clone()?.erased(),
                                of: Box::new(items.clone()?),
                                position: Box::new(Expr::Let(position)),
                            },
                        );
                        Some(Stmt::Let { slot, value: item })
                    })();
                    push(
                        &mut out,
                        (|| {
                            let mut rounds = vec![read?];
                            rounds.extend(body?);
                            Some(Stmt::For {
                                slot: position,
                                from: Expr::Int(0),
                                to: Expr::Arith {
                                    op: ArithOp::Sub,
                                    dec: false,
                                    left: Box::new(Expr::ListCount(Box::new(items?))),
                                    right: Box::new(Expr::Int(1)),
                                },
                                invariants: kept?,
                                body: rounds,
                            })
                        })(),
                    );
                }
                Statement::Repeat { span, body } => {
                    // Only in a command, and every round waits for outside
                    // input (SPEC.md §7.51).
                    if self.effects.is_none() {
                        self.report(
                            Diagnostic::new(
                                Code::MayNotEnd,
                                scope.path,
                                *span,
                                "`repeat` may not end, and a function always ends: `repeat` is \
                                 for commands; use `for each` here",
                            )
                            .with_expected("a statement that ends: `for each`, `if`, `let`")
                            .with_found("repeat"),
                        );
                    } else if !self.waits(body) {
                        self.report(
                            Diagnostic::new(
                                Code::MayNotEnd,
                                scope.path,
                                *span,
                                "a round of this `repeat` may run without waiting for anything \
                                 from outside, so it could go on forever: every round must call \
                                 an `immediate` operation that gives a value, such as \
                                 `Console.ask`, or a command that always waits for one before \
                                 it ends",
                            )
                            .with_expected(
                                "a call of an `immediate` operation that gives a value on every \
                                 path of the body",
                            )
                            .with_found("repeat"),
                        );
                    }
                    let floor = std::mem::replace(&mut self.loop_floor, scope.lets.len());
                    let body = self.block(cx, scope, first, let_types, result, body);
                    self.loop_floor = floor;
                    push(&mut out, body.map(|body| Stmt::Repeat { body }));
                }
                Statement::Stop(_) => push(&mut out, Some(Stmt::Stop)),
                Statement::Defer { span, call } => {
                    let stmt = self.deferred(cx, scope, *span, call);
                    push(&mut out, stmt);
                }
                Statement::When {
                    span,
                    subject,
                    arms,
                } => {
                    // `when` on any expression (SPEC.md §7.29.5): its value
                    // is kept in a slot of its own first, which the cases
                    // then read.
                    let bound = match &subject.ungrouped().kind {
                        // A `var` too: its value can change in a block, so
                        // the cases read the value it had at `when`.
                        ValueExprKind::Name(n)
                            if !matches!(
                                scope.named(n),
                                Some((Place::Let(k), _)) if scope.vars.contains(&k)
                            ) =>
                        {
                            None
                        }
                        _ => {
                            let typed = self.infer(cx, scope, subject, false);
                            let slot = scope.lets.len();
                            scope.lets.push(("#when", typed.ty.clone()));
                            let_types.push(typed.ty.clone());
                            match typed.expr {
                                Some(value) => push(&mut out, Some(Stmt::Let { slot, value })),
                                None => out = None,
                            }
                            Some((Place::Let(slot), typed.ty))
                        }
                    };
                    // Each case starts from the lets deleted before the
                    // `when`; after it, a let deleted in any case may be.
                    let start = (self.deleted_lets.clone(), self.made_slots.clone());
                    self.arm_paths.push((start, Vec::new()));
                    let stmt = self.when(
                        cx, scope, first, let_types, result, *span, subject, bound, arms,
                    );
                    if let Some((_, paths)) = self.arm_paths.pop() {
                        self.merge_paths(paths);
                    }
                    push(&mut out, stmt);
                }
                Statement::Assign { name, value } => {
                    let Some(slot) = self.assigned(scope, name) else {
                        self.expr(cx, scope, value, Expect::Unknown);
                        out = None;
                        continue;
                    };
                    let ty = scope.lets[slot].1.clone();
                    let expect = match &ty {
                        Some(ty) => Expect::Type(ty),
                        None => Expect::Unknown,
                    };
                    let typed = self.expr(cx, scope, value, expect);
                    push(&mut out, typed.expr.map(|value| Stmt::Let { slot, value }));
                }
                Statement::LetMany { names, values, var } => {
                    // Every value is computed before a name is in scope
                    // (SPEC.md §7.17.2).
                    let typed: Vec<_> = values
                        .iter()
                        .map(|value| self.expr(cx, scope, value, Expect::Free))
                        .collect();
                    for (name, typed) in names.iter().zip(typed) {
                        self.fresh_name(scope, first, name);
                        let slot = scope.lets.len();
                        if *var {
                            scope.vars.insert(slot);
                        }
                        scope.lets.push((name.text.as_str(), typed.ty.clone()));
                        let_types.push(typed.ty);
                        push(&mut out, typed.expr.map(|value| Stmt::Let { slot, value }));
                    }
                }
                Statement::AssignMany { names, values } => {
                    // Every value is computed before a name gets one
                    // (SPEC.md §7.17.2): each goes to a slot of its own
                    // first.
                    let mut seen: HashMap<&str, Span> = HashMap::new();
                    let mut moves = Vec::new();
                    for (name, value) in names.iter().zip(values) {
                        if let Some(span) = seen.get(name.text.as_str()) {
                            self.report(
                                Diagnostic::new(
                                    Code::DuplicateLet,
                                    scope.path,
                                    name.span,
                                    format!("`{}` gets two values here", name.text),
                                )
                                .with_found(name.text.clone())
                                .with_related(
                                    scope.path,
                                    *span,
                                    "first named here",
                                ),
                            );
                            out = None;
                        } else {
                            seen.insert(&name.text, name.span);
                        }
                        let Some(slot) = self.assigned(scope, name) else {
                            self.expr(cx, scope, value, Expect::Unknown);
                            out = None;
                            continue;
                        };
                        let ty = scope.lets[slot].1.clone();
                        let expect = match &ty {
                            Some(ty) => Expect::Type(ty),
                            None => Expect::Unknown,
                        };
                        let typed = self.expr(cx, scope, value, expect);
                        moves.push((slot, ty, typed.expr));
                    }
                    let mut held = Vec::new();
                    for (slot, ty, value) in moves {
                        let holder = scope.lets.len();
                        scope.lets.push(("", ty.clone()));
                        let_types.push(ty);
                        push(
                            &mut out,
                            value.map(|value| Stmt::Let {
                                slot: holder,
                                value,
                            }),
                        );
                        held.push((slot, holder));
                    }
                    for (slot, holder) in held {
                        push(
                            &mut out,
                            Some(Stmt::Let {
                                slot,
                                value: Expr::Let(holder),
                            }),
                        );
                    }
                }
                Statement::For {
                    name,
                    from,
                    to,
                    invariants,
                    body,
                } => {
                    let from = self.expr(cx, scope, from, Expect::Type(&Ty::Int)).expr;
                    let to = self.expr(cx, scope, to, Expect::Type(&Ty::Int)).expr;
                    self.fresh_name(scope, first, name);
                    let slot = scope.lets.len();
                    scope.lets.push((name.text.as_str(), Some(Ty::Int)));
                    let_types.push(Some(Ty::Int));
                    // The invariants read what is in scope at the loop, and
                    // the loop's name (SPEC.md §7.19.7).
                    let kept = self.loop_invariants(cx, scope, invariants);
                    let floor = std::mem::replace(&mut self.loop_floor, scope.lets.len());
                    let body = self.block(cx, scope, first, let_types, result, body);
                    self.loop_floor = floor;
                    // The loop's name is out of scope after it.
                    first.remove(name.text.as_str());
                    scope.lets[slot].0 = "";
                    push(
                        &mut out,
                        (|| {
                            Some(Stmt::For {
                                slot,
                                from: from?,
                                to: to?,
                                invariants: kept?,
                                body: body?,
                            })
                        })(),
                    );
                }
                Statement::Let { name, ty, value } | Statement::Var { name, ty, value } => {
                    // With its type written, the place says the type
                    // (SPEC.md §7.17.2, X17).
                    let declared = ty.as_ref().map(|ty| {
                        self.type_ref(scope.path, ty);
                        self.resolve(ty)
                    });
                    // A constructor or an operation of a store (SPEC.md
                    // §7.28.2, §7.28.3).
                    let var = matches!(statement, Statement::Var { .. });
                    // `withIdentity(unidentified, identity)` (SPEC.md
                    // §7.34.7).
                    let identifies = matches!(&value.ungrouped().kind,
                        ValueExprKind::Call { name, .. }
                            if name.text == crate::standard::IDENTIFY
                                && self.library.identifies());
                    if identifies {
                        let slot = scope.lets.len();
                        let (stmt, ty) =
                            self.identify_let(cx, scope, value, declared.clone(), slot, var);
                        self.fresh_name(scope, first, name);
                        scope.lets.push((name.text.as_str(), ty.clone()));
                        let_types.push(ty);
                        push(&mut out, stmt);
                        continue;
                    }
                    if let ValueExprKind::Operation { effect, .. } = &value.ungrouped().kind
                        && (self.is_aggregate(&effect.text)
                            || self.is_entity(&effect.text)
                            || self.library.is_store(&effect.text))
                    {
                        let slot = scope.lets.len();
                        let (stmt, ty) = if self.is_entity(&effect.text) {
                            if let Some(Some(written)) = &declared
                                && *written != Ty::EntityRef(effect.text.clone())
                            {
                                let found = format!("`{}`", ty_text(written));
                                self.type_mismatch(
                                    scope,
                                    value,
                                    &format!("`{}`", effect.text),
                                    &found,
                                );
                            }
                            self.construct(cx, scope, value, slot, var)
                        } else if self.is_aggregate(&effect.text) {
                            if let Some(Some(written)) = &declared
                                && whole_aggregate(written).as_deref() != Some(effect.text.as_str())
                                && !matches!(written, Ty::Unidentified(_))
                            {
                                let found = format!("`{}`", ty_text(written));
                                self.type_mismatch(
                                    scope,
                                    value,
                                    &format!("`{}`", effect.text),
                                    &found,
                                );
                            }
                            self.construct(cx, scope, value, slot, var)
                        } else {
                            self.store_let(cx, scope, value, declared.clone(), slot, var)
                        };
                        self.fresh_name(scope, first, name);
                        if var {
                            scope.vars.insert(slot);
                        }
                        scope.lets.push((name.text.as_str(), ty.clone()));
                        let_types.push(ty);
                        push(&mut out, stmt);
                        continue;
                    }
                    // A call of an operation whose answer it names (SPEC.md
                    // §7.26.4, §7.27.1): without a type written, the
                    // name has the answer's.
                    if matches!(value.ungrouped().kind, ValueExprKind::Operation { .. }) {
                        let asked = self.answer(cx, scope, value);
                        let ty = match declared {
                            Some(ty) => ty,
                            None => asked.as_ref().map(|(_, answer)| answer.clone()),
                        };
                        self.fresh_name(scope, first, name);
                        let slot = scope.lets.len();
                        if matches!(statement, Statement::Var { .. }) {
                            scope.vars.insert(slot);
                        }
                        scope.lets.push((name.text.as_str(), ty.clone()));
                        let_types.push(ty.clone());
                        let mut made = Vec::new();
                        self.ask_into(scope, let_types, value, asked, slot, ty.as_ref(), &mut made);
                        made.into_iter().for_each(|stmt| push(&mut out, stmt));
                        continue;
                    }
                    let typed = match &declared {
                        None => self.expr(cx, scope, value, Expect::Free),
                        Some(Some(ty)) => self.expr(cx, scope, value, Expect::Type(ty)),
                        Some(None) => self.expr(cx, scope, value, Expect::Unknown),
                    };
                    // A name of a type that did not resolve has no type.
                    let typed = match declared {
                        Some(None) => Typed::failed(),
                        _ => typed,
                    };
                    // Only a constructor or a store names an aggregate
                    // (SPEC.md §7.28.2).
                    let typed = match &typed.ty {
                        Some(ty) if self.copies_aggregate(scope, value, ty) => Typed::failed(),
                        // A function is kept only in a field of a value
                        // (SPEC.md §7.50.4).
                        Some(ty) if kept::bare_function(ty) => {
                            self.report(
                                Diagnostic::new(
                                    Code::NotYetSupported,
                                    scope.path,
                                    value.span,
                                    "a function is kept only in a field of a value; call it \
                                     here, or keep the value that holds it",
                                )
                                .with_found("function kept in a let"),
                            );
                            Typed::failed()
                        }
                        _ => typed,
                    };
                    self.fresh_name(scope, first, name);
                    // A let that repeats a name is still in scope under its
                    // slot, so that later lets keep their slots.
                    let slot = scope.lets.len();
                    if matches!(statement, Statement::Var { .. }) {
                        scope.vars.insert(slot);
                    }
                    scope.lets.push((name.text.as_str(), typed.ty.clone()));
                    let_types.push(typed.ty);
                    push(&mut out, typed.expr.map(|value| Stmt::Let { slot, value }));
                }
                Statement::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    let (yes, no) = self.said(scope, cond).unzip();
                    let cond = self.expr(cx, scope, cond, Expect::Type(&Ty::Bool)).expr;
                    // A condition that is exactly `name is none` tells
                    // the `else` side, and what follows an `if` whose
                    // block returns, that the option holds something
                    // (SPEC.md §7.27.4).
                    let tested = match &cond {
                        Some(Expr::IsNone(of)) => match of.as_ref() {
                            Expr::Param(k) => Some(Place::Param(*k)),
                            Expr::Let(k) if !scope.vars.contains(k) => Some(Place::Let(*k)),
                            _ => None,
                        },
                        _ => None,
                    };
                    let then_returns = returns(then);
                    let else_returns = otherwise.as_deref().is_some_and(returns);
                    // Each side starts from what holds before the `if`;
                    // after it, the sides that reach it meet (SPEC.md
                    // §7.16.3, §7.28.3).
                    let start = (self.deleted_lets.clone(), self.made_slots.clone());
                    let before = scope.acting.clone();
                    Self::told(scope, yes);
                    let then = self.block(cx, scope, first, let_types, result, then);
                    let after_then = std::mem::replace(&mut scope.acting, before);
                    Self::told(scope, no);
                    let then_end = (
                        std::mem::replace(&mut self.deleted_lets, start.0),
                        std::mem::replace(&mut self.made_slots, start.1),
                    );
                    let told = tested.filter(|place| scope.known.insert(*place));
                    let otherwise = match otherwise {
                        Some(block) => self.block(cx, scope, first, let_types, result, block),
                        None => Some(Vec::new()),
                    };
                    Self::meet(scope, after_then);
                    let else_end = (
                        std::mem::take(&mut self.deleted_lets),
                        std::mem::take(&mut self.made_slots),
                    );
                    let reaching = [(then_returns, then_end), (else_returns, else_end)];
                    self.merge_paths(
                        reaching
                            .into_iter()
                            .filter(|(returned, _)| !returned)
                            .map(|(_, end)| end)
                            .collect(),
                    );
                    match told {
                        Some(place) if then_returns => told_here.push(place),
                        Some(place) => {
                            scope.known.remove(&place);
                        }
                        None => {}
                    }
                    push(
                        &mut out,
                        (|| {
                            Some(Stmt::If {
                                cond: cond?,
                                then: then?,
                                otherwise: otherwise?,
                            })
                        })(),
                    );
                }
                Statement::Return(value) => {
                    let expect = match result {
                        Some(ty) => Expect::Type(ty),
                        None => Expect::Unknown,
                    };
                    let typed = self.expr(cx, scope, value, expect);
                    push(&mut out, typed.expr.map(Stmt::Return));
                }
            }
        }
        // What an `if` that returned told holds to the end of the block.
        for place in told_here {
            scope.known.remove(&place);
        }
        Self::leave(scope, entered);
        // The lets of the block are out of scope; their names are free
        // again.
        for (name, _) in &mut scope.lets[start..] {
            first.remove(*name);
            *name = "";
        }
        out
    }

    /// Where the paths of an `if` or a `when` that reach what follows
    /// meet (a block that returns does not): a let deleted on any of them
    /// may be deleted (SPEC.md §7.16.3); a let no store holds on every one
    /// is still made here, and one a store holds on some only is held on
    /// some paths (SPEC.md §7.28.3). With no such path nothing follows.
    fn merge_paths(&mut self, paths: Vec<crate::PathState>) {
        let mut paths = paths.into_iter();
        let Some((deleted, first)) = paths.next() else {
            return;
        };
        self.deleted_lets = deleted;
        let (mut every, mut any) = (first.clone(), first);
        for (deleted, made) in paths {
            for (slot, at) in deleted {
                self.deleted_lets.entry(slot).or_insert(at);
            }
            every.retain(|slot| made.contains(slot));
            any.extend(made);
        }
        self.held_on_some_paths
            .extend(any.difference(&every).copied());
        self.made_slots = every;
    }

    /// The block of a case of a `when`: it starts from the lets deleted
    /// before the `when` (SPEC.md §7.16.3).
    #[allow(clippy::too_many_arguments)]
    fn arm_block(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        first: &mut HashMap<&'a str, Span>,
        let_types: &mut Vec<Option<Ty>>,
        result: Option<&Ty>,
        body: &'a [Statement],
    ) -> Option<Vec<Stmt>> {
        let Some(((deleted, made), _)) = self.arm_paths.last() else {
            return self.block(cx, scope, first, let_types, result, body);
        };
        self.deleted_lets = deleted.clone();
        self.made_slots = made.clone();
        let block = self.block(cx, scope, first, let_types, result, body);
        let end = (
            std::mem::take(&mut self.deleted_lets),
            std::mem::take(&mut self.made_slots),
        );
        // A case that returns does not reach what follows the `when`.
        if !returns(body)
            && let Some((_, paths)) = self.arm_paths.last_mut()
        {
            paths.push(end);
        }
        block
    }

    /// `when name { is Case { ... } ... }` (SPEC.md §7.29.5): one block
    /// per case, in the order of the choice's declaration.
    #[allow(clippy::too_many_arguments)]
    fn when(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        first: &mut HashMap<&'a str, Span>,
        let_types: &mut Vec<Option<Ty>>,
        result: Option<&Ty>,
        span: Span,
        subject: &'a ValueExpr,
        bound: Option<(Place, Option<Ty>)>,
        arms: &'a [WhenArm],
    ) -> Option<Stmt> {
        // The blocks are checked whatever the subject, so that what is
        // wrong in them is reported too.
        let unchecked = |this: &mut Self,
                         scope: &mut Scope<'a>,
                         first: &mut HashMap<&'a str, Span>,
                         let_types: &mut Vec<Option<Ty>>| {
            for arm in arms {
                this.block(cx, scope, first, let_types, result, &arm.body);
            }
            None
        };
        let (name, place, declared) = match (bound, &subject.ungrouped().kind) {
            (Some((place, ty)), ValueExprKind::Name(name)) => (name.as_str(), place, ty),
            (Some((place, ty)), _) => ("this value", place, ty),
            (None, ValueExprKind::Name(name)) => {
                let Some((place, declared)) = scope.named(name) else {
                    self.infer(cx, scope, subject, false);
                    return unchecked(self, scope, first, let_types);
                };
                (name.as_str(), place, declared)
            }
            (None, _) => unreachable!("an expression is bound before its `when`"),
        };
        let ty = match scope.cases.get(&place) {
            Some((_, case)) => Some(case.clone()),
            None => declared,
        };
        let choice = match ty {
            Some(Ty::Choice(choice)) => choice,
            // `when` on an enumeration (SPEC.md §7.53.5).
            Some(Ty::Refined { name: of, base }) if self.enumeration_cases(&of).is_some() => {
                let subject = match scope.cases.get(&place) {
                    Some((case, _)) => Expr::CaseOf {
                        of: Box::new(place.expr()),
                        case: *case,
                    },
                    None => place.expr(),
                };
                return self.enumeration_when(
                    cx, scope, first, let_types, result, span, name, &of, &base, subject, arms,
                );
            }
            Some(other) => {
                self.report(
                    Diagnostic::new(
                        Code::WhenNeedsChoice,
                        scope.path,
                        subject.span,
                        format!(
                            "`when` branches on a choice or an enumeration; `{name}` has the \
                             type `{}`",
                            ty_text(&other)
                        ),
                    )
                    .with_expected("a choice or an enumeration")
                    .with_found(ty_text(&other)),
                );
                return unchecked(self, scope, first, let_types);
            }
            None => return unchecked(self, scope, first, let_types),
        };
        let decl = self.declared[choice.as_str()].decl;
        let names: Vec<&str> = decl.cases.iter().map(|c| c.name.text.as_str()).collect();
        let types = self.choice_cases(&choice);
        let mut blocks: Vec<Option<Option<Vec<Stmt>>>> = vec![None; names.len()];
        let mut broken = false;
        for arm in arms {
            let written = arm.case.name.text.as_str();
            let index = names.iter().position(|n| *n == written);
            let (Some(k), None, None) = (index, &arm.case.args, &arm.member) else {
                let written = match &arm.member {
                    Some(member) => format!("{written}.{}", member.text),
                    None => written.to_string(),
                };
                let list: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
                self.report(
                    Diagnostic::new(
                        Code::NotACase,
                        scope.path,
                        arm.case.name.span,
                        format!(
                            "`{written}` is not a case of `{choice}`; its cases are {}",
                            list.join(", ")
                        ),
                    )
                    .with_expected(names.join(", "))
                    .with_found(written.to_string()),
                );
                self.arm_block(cx, scope, first, let_types, result, &arm.body);
                broken = true;
                continue;
            };
            if blocks[k].is_some() {
                self.report(
                    Diagnostic::new(
                        Code::NotACase,
                        scope.path,
                        arm.case.name.span,
                        format!("`{written}` is named already in this `when`"),
                    )
                    .with_found(written.to_string()),
                );
                self.arm_block(cx, scope, first, let_types, result, &arm.body);
                broken = true;
                continue;
            }
            let Some(case_ty) = types[k].clone() else {
                self.arm_block(cx, scope, first, let_types, result, &arm.body);
                broken = true;
                continue;
            };
            let before = scope.cases.insert(place, (k, case_ty));
            let body = self.arm_block(cx, scope, first, let_types, result, &arm.body);
            match before {
                Some(before) => scope.cases.insert(place, before),
                None => scope.cases.remove(&place),
            };
            blocks[k] = Some(body);
        }
        let missing: Vec<&str> = names
            .iter()
            .zip(&blocks)
            .filter(|(_, b)| b.is_none())
            .map(|(n, _)| *n)
            .collect();
        if !missing.is_empty() && !broken {
            let list: Vec<String> = missing.iter().map(|n| format!("`{n}`")).collect();
            self.report(
                Diagnostic::new(
                    Code::MissingCase,
                    scope.path,
                    span,
                    format!(
                        "this `when` on `{name}` must name every case of `{choice}`; missing: {}",
                        list.join(", ")
                    ),
                )
                .with_expected(missing.join(", ")),
            );
        }
        if broken || !missing.is_empty() {
            return None;
        }
        let of = match scope.cases.get(&place) {
            Some((case, _)) => Expr::CaseOf {
                of: Box::new(place.expr()),
                case: *case,
            },
            None => place.expr(),
        };
        let arms = blocks
            .into_iter()
            .map(|b| b.flatten())
            .collect::<Option<Vec<_>>>()?;
        Some(Stmt::Match { of, arms })
    }

    /// `when name { is AuditOption.never { ... } ... }` on a value of an
    /// enumeration (SPEC.md §7.53.5): every case once, written as `if`s
    /// that compare the value with the cases' values in the order the
    /// blocks are written, the last block as the `else`.
    #[allow(clippy::too_many_arguments)]
    fn enumeration_when(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        first: &mut HashMap<&'a str, Span>,
        let_types: &mut Vec<Option<Ty>>,
        result: Option<&Ty>,
        span: Span,
        name: &str,
        enumeration: &str,
        base: &Ty,
        subject: Expr,
        arms: &'a [WhenArm],
    ) -> Option<Stmt> {
        let cases = self.enumeration_cases(enumeration).unwrap_or(&[]);
        let names: Vec<String> = cases
            .iter()
            .map(|c| format!("{enumeration}.{}", c.name.text))
            .collect();
        let mut done: Vec<bool> = vec![false; cases.len()];
        let mut blocks: Vec<(usize, Option<Vec<Stmt>>)> = Vec::new();
        let mut broken = false;
        for arm in arms {
            let written = match &arm.member {
                Some(member) => format!("{}.{}", arm.case.name.text, member.text),
                None => arm.case.name.text.clone(),
            };
            let at = match &arm.member {
                Some(member) => Span {
                    start: arm.case.name.span.start,
                    end: member.span.end,
                },
                None => arm.case.name.span,
            };
            let index = names.iter().position(|n| *n == written);
            let Some(k) = index.filter(|_| arm.case.args.is_none()) else {
                let list: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
                let hint = if arm.member.is_none() {
                    "; a case is written with its enumeration's name"
                } else {
                    ""
                };
                self.report(
                    Diagnostic::new(
                        Code::NotACase,
                        scope.path,
                        at,
                        format!(
                            "`{written}` is not a case of `{enumeration}`{hint}; its cases are {}",
                            list.join(", ")
                        ),
                    )
                    .with_expected(names.join(", "))
                    .with_found(written.clone()),
                );
                self.arm_block(cx, scope, first, let_types, result, &arm.body);
                broken = true;
                continue;
            };
            if done[k] {
                self.report(
                    Diagnostic::new(
                        Code::NotACase,
                        scope.path,
                        at,
                        format!("`{written}` is named already in this `when`"),
                    )
                    .with_found(written.clone()),
                );
                self.arm_block(cx, scope, first, let_types, result, &arm.body);
                broken = true;
                continue;
            }
            done[k] = true;
            let body = self.arm_block(cx, scope, first, let_types, result, &arm.body);
            blocks.push((k, body));
        }
        let missing: Vec<&str> = names
            .iter()
            .zip(&done)
            .filter(|(_, d)| !**d)
            .map(|(n, _)| n.as_str())
            .collect();
        if !missing.is_empty() && !broken {
            let list: Vec<String> = missing.iter().map(|n| format!("`{n}`")).collect();
            self.report(
                Diagnostic::new(
                    Code::MissingCase,
                    scope.path,
                    span,
                    format!(
                        "this `when` on `{name}` must name every case of `{enumeration}`; \
                         missing: {}",
                        list.join(", ")
                    ),
                )
                .with_expected(missing.join(", ")),
            );
        }
        if broken || !missing.is_empty() {
            return None;
        }
        let erased = base.erased();
        let literal = |k: usize| -> Option<Expr> {
            match &cases[k].value.ungrouped().kind {
                ValueExprKind::String(text) => Some(Expr::Text(text.clone())),
                ValueExprKind::Integer(digits) => digits.parse().ok().map(Expr::Int),
                ValueExprKind::Unary {
                    op: UnaryOp::Neg,
                    of,
                    ..
                } => match &of.kind {
                    ValueExprKind::Integer(digits) => {
                        format!("-{digits}").parse().ok().map(Expr::Int)
                    }
                    _ => None,
                },
                _ => None,
            }
        };
        // From the last block back: the last is the `else` of the one
        // before it.
        let mut blocks = blocks.into_iter().rev();
        let (_, last) = blocks.next()?;
        let mut chain = last?;
        let mut only = true;
        for (k, body) in blocks {
            only = false;
            chain = vec![Stmt::If {
                cond: Expr::Equal {
                    ty: erased.clone(),
                    left: Box::new(subject.clone()),
                    right: Box::new(literal(k)?),
                },
                then: body?,
                otherwise: chain,
            }];
        }
        // One case: its block runs. The run form has no plain block, so
        // it is an `if` whose both sides are that block: either way the
        // block runs, and the `when` returns when the block does.
        if only {
            return Some(Stmt::If {
                cond: Expr::Bool(true),
                then: chain.clone(),
                otherwise: chain,
            });
        }
        chain.pop()
    }

    /// The invariants of a loop (SPEC.md §7.19.7): `Bool` expressions over
    /// what is in scope at the loop, with unique names.
    fn loop_invariants(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        invariants: &'a [(Name, ValueExpr)],
    ) -> Option<Vec<LoopInvariant>> {
        let mut named: HashMap<&str, Span> = HashMap::new();
        let mut kept = Some(Vec::new());
        for (invariant, e) in invariants {
            if let Some(span) = named.get(invariant.text.as_str()) {
                self.duplicate(
                    Code::DuplicateInvariant,
                    scope.path,
                    invariant,
                    *span,
                    "invariant",
                );
            } else {
                named.insert(&invariant.text, invariant.span);
            }
            let typed = self.expr(cx, scope, e, Expect::Type(&Ty::Bool));
            self.sites.push(invariant.span);
            let site = self.sites.len() - 1;
            match (kept.as_mut(), typed.expr) {
                (Some(list), Some(expr)) => list.push(LoopInvariant {
                    name: invariant.text.clone(),
                    expr,
                    site,
                }),
                _ => kept = None,
            }
        }
        kept
    }

    /// Marks a place where something is proved (SPEC.md §7.19.3).
    fn at(&mut self, span: Span, of: Expr) -> Expr {
        self.sites.push(span);
        Expr::At {
            site: self.sites.len() - 1,
            of: Box::new(of),
        }
    }

    /// The invariants of a value (SPEC.md §7.19.1): `Bool` expressions
    /// over its fields, with unique names.
    fn value_invariants(
        &mut self,
        path: &'a str,
        decl: &'a entia_syntax::ast::Decl,
        cx: &Cx<'_, 'a>,
    ) {
        let Some(name) = &decl.name else {
            return;
        };
        // The rules of a refinement read the value itself, as `value`
        // (SPEC.md §7.23.2).
        let refinement = decl.refines.is_some();
        let scope = match refinement {
            true => Scope {
                path,
                names: "`value`, the value itself (a refinement has no fields of its own)",
                params: vec![("value", self.refined_base(&name.text))],
                lets: Vec::new(),
                vars: HashSet::new(),
                known: HashSet::new(),
                cases: HashMap::new(),
                fields: None,
                acting: None,
                functions: Vec::new(),
            },
            false => Scope {
                path,
                names: "a field of this value",
                params: decl
                    .fields
                    .iter()
                    .map(|f| (f.name.text.as_str(), self.resolve(&f.ty)))
                    .collect(),
                lets: Vec::new(),
                vars: HashSet::new(),
                known: HashSet::new(),
                cases: HashMap::new(),
                fields: None,
                acting: None,
                functions: Vec::new(),
            },
        };
        // A combination keeps the rules of each side with fields, read
        // over its own fields, which have the same names (SPEC.md
        // §7.31.3); they are named after the side, `Person.valid`, and any
        // problem in them is the side's, in its file.
        if decl.expanded && !decl.has_broken_members {
            let mut seen = Vec::new();
            for (side_path, side, invariant) in self.side_rules(decl, &mut seen) {
                let side_scope = Scope {
                    path: side_path,
                    names: scope.names,
                    params: scope.params.clone(),
                    lets: Vec::new(),
                    vars: HashSet::new(),
                    known: HashSet::new(),
                    cases: HashMap::new(),
                    fields: None,
                    acting: None,
                    functions: Vec::new(),
                };
                self.sites.clear();
                self.refine_sites.clear();
                let before = self.out.len();
                let typed = self.expr(cx, &side_scope, &invariant.expr, Expect::Type(&Ty::Bool));
                if let (Some(expr), true) = (typed.expr, self.out.len() == before) {
                    self.invariants.push(crate::run::Invariant {
                        value: self.value_index(&name.text),
                        refinement: false,
                        refined: crate::run::Refined {
                            sites: std::mem::take(&mut self.refine_sites),
                            ..Default::default()
                        },
                        name: format!("{side}.{}", invariant.name.text),
                        expr,
                        path: side_path.to_string(),
                        sites: std::mem::take(&mut self.sites),
                    });
                }
            }
        }
        let mut first: HashMap<&str, Span> = HashMap::new();
        for invariant in &decl.invariants {
            if let Some(span) = first.get(invariant.name.text.as_str()) {
                self.duplicate(
                    Code::DuplicateInvariant,
                    path,
                    &invariant.name,
                    *span,
                    "invariant",
                );
            } else {
                first.insert(&invariant.name.text, invariant.name.span);
            }
            self.sites.clear();
            self.refine_sites.clear();
            let before = self.out.len();
            let typed = self.expr(cx, &scope, &invariant.expr, Expect::Type(&Ty::Bool));
            if let (Some(expr), true, false, true) = (
                typed.expr,
                self.out.len() == before,
                decl.has_broken_members,
                decl.type_parameters.is_empty(),
            ) {
                self.invariants.push(crate::run::Invariant {
                    value: match refinement {
                        true => self.refinement_index(&name.text),
                        false => self.value_index(&name.text),
                    },
                    refinement,
                    refined: crate::run::Refined {
                        sites: std::mem::take(&mut self.refine_sites),
                        ..Default::default()
                    },
                    name: invariant.name.text.clone(),
                    expr,
                    path: path.to_string(),
                    sites: std::mem::take(&mut self.sites),
                });
            }
        }
    }

    /// The rules of the sides with fields of a combination, at any depth,
    /// each once: the file, the name of the side that states it, and the
    /// rule (SPEC.md §7.31.3).
    fn side_rules(
        &self,
        decl: &'a entia_syntax::ast::Decl,
        seen: &mut Vec<&'a str>,
    ) -> Vec<(&'a str, &'a str, &'a entia_syntax::ast::Invariant)> {
        let mut out = Vec::new();
        for side in &decl.sides {
            let Some(declared) = self.declared.get(side.name.text.as_str()) else {
                continue;
            };
            let side = declared.decl;
            let Some(name) = &side.name else {
                continue;
            };
            if declared.kind != DeclKind::Value
                || side.refines.is_some()
                || seen.contains(&name.text.as_str())
            {
                continue;
            }
            seen.push(&name.text);
            out.extend(
                side.invariants
                    .iter()
                    .map(|rule| (declared.path, name.text.as_str(), rule)),
            );
            if side.expanded {
                out.extend(self.side_rules(side, seen));
            }
        }
        out
    }

    fn type_mismatch(&mut self, scope: &Scope<'_>, e: &ValueExpr, expected: &str, found: &str) {
        self.report(
            Diagnostic::new(
                Code::TypeMismatch,
                scope.path,
                e.span,
                format!("expected {expected}, found {found}"),
            )
            .with_expected(expected.trim_matches('`'))
            .with_found(found.trim_matches('`')),
        );
    }

    /// Makes an expression of type `found` fit `expected`: as it is, or as
    /// the option that holds it (SPEC.md §7.17.5).
    fn coerce(&mut self, scope: &Scope<'_>, e: &ValueExpr, typed: Typed, expected: &Ty) -> Typed {
        let Some(found) = &typed.ty else {
            return Typed::failed();
        };
        let mut layers = 0;
        let mut target = expected;
        loop {
            if let Some(steps) = self.narrowing(found, target) {
                let mut expr = typed.expr.map(|of| self.refine(e.span, of, steps));
                for _ in 0..layers {
                    expr = expr.map(|e| Expr::Some(Box::new(e)));
                }
                return Typed::of(expected.clone(), expr);
            }
            // A combination where one of its sides is expected (SPEC.md
            // §7.31.4).
            if let Some((takes, steps)) = self.through_sides(found, target) {
                let mut expr = typed.expr.map(|of| {
                    let of = take_sides(of, takes);
                    self.refine(e.span, of, steps)
                });
                for _ in 0..layers {
                    expr = expr.map(|e| Expr::Some(Box::new(e)));
                }
                return Typed::of(expected.clone(), expr);
            }
            // A case where its choice is expected (SPEC.md §7.29.4).
            if let Ty::Choice(choice) = target
                && let Some(case) = self.case_of(found, choice)
            {
                let choice = self.choice_index(choice);
                let mut expr = typed.expr.map(|of| Expr::Case {
                    choice,
                    case,
                    of: Box::new(of),
                });
                for _ in 0..layers {
                    expr = expr.map(|e| Expr::Some(Box::new(e)));
                }
                return Typed::of(expected.clone(), expr);
            }
            match target {
                Ty::Option(inner) => {
                    layers += 1;
                    target = inner;
                }
                _ => break,
            }
        }
        let sibling = siblings(found, expected)
            .map(|s| sibling_note(&s))
            .or_else(|| identity_note(found, expected));
        let expected = format!("`{}`", ty_text(expected));
        let found = format!("`{}`{}", ty_text(found), sibling.unwrap_or_default());
        self.type_mismatch(scope, e, &expected, &found);
        Typed::failed()
    }

    /// `=`, `/=` or a comparison of two different refinements of one base
    /// (SPEC.md §7.23.4): reported, and `Bool` without a typed form.
    /// `None` for any other expression.
    fn siblings_compared(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
    ) -> Option<Typed> {
        let ValueExprKind::Binary {
            op:
                BinaryOp::Equal
                | BinaryOp::NotEqual
                | BinaryOp::Less
                | BinaryOp::LessEqual
                | BinaryOp::Greater
                | BinaryOp::GreaterEqual,
            left,
            right,
            ..
        } = &e.kind
        else {
            return None;
        };
        let (a, b) = (self.peek(cx, scope, left)?, self.peek(cx, scope, right)?);
        // An identity is compared only with an identity of its own entity
        // or a literal (SPEC.md §7.14.9).
        let identity = identity_base(&a).is_some() || identity_base(&b).is_some();
        if identity {
            if a == b || flexible(left) || flexible(right) {
                return None;
            }
            self.infer(cx, scope, left, false);
            self.infer(cx, scope, right, false);
            let (expected, found, at) = match identity_base(&a) {
                Some(_) => (&a, &b, right),
                None => (&b, &a, left),
            };
            let note = identity_note(found, expected).unwrap_or_default();
            self.type_mismatch(
                scope,
                at,
                &format!("`{}` or a literal", ty_text(expected)),
                &format!("`{}`{note}", ty_text(found)),
            );
            return Some(Typed::of(Ty::Bool, None));
        }
        let s = siblings(&b, &a)?;
        self.infer(cx, scope, left, false);
        self.infer(cx, scope, right, false);
        let expected = format!("`{}` or what it refines", ty_text(&a));
        let found = format!("`{}`{}", ty_text(&b), sibling_note(&s));
        self.type_mismatch(scope, right, &expected, &found);
        Some(Typed::of(Ty::Bool, None))
    }

    /// Checks an expression and gives its type and typed form.
    fn expr(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        expect: Expect<'_>,
    ) -> Typed {
        match expect {
            Expect::Type(expected) => self.check(cx, scope, e, expected),
            Expect::Free => self.infer(cx, scope, e, false),
            Expect::Unknown => self.infer(cx, scope, e, true),
        }
    }

    fn expect_of(ty: &Option<Ty>) -> Expect<'_> {
        match ty {
            Some(ty) => Expect::Type(ty),
            None => Expect::Unknown,
        }
    }

    /// An expression where its place says its type.
    fn check(&mut self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr, expected: &Ty) -> Typed {
        if let Some(typed) = self.siblings_compared(cx, scope, e) {
            return self.coerce(scope, e, typed, expected);
        }
        if let Some((symbol, span, operands)) = operator_use(e)
            && let Some(template) = self.shape_template(cx, scope, symbol, &operands)
        {
            self.chose_template(scope.path, span, symbol, template);
            let body = template.apply(&operands, e.span, span);
            return self.check(cx, scope, &body, expected);
        }
        if let Some(body) = self.written_in_entia(cx, scope, e) {
            return self.check(cx, scope, &body, expected);
        }
        let done = |expr: Expr| Typed::of(expected.clone(), Some(expr));
        match (&e.kind, expected) {
            (ValueExprKind::Group(inner), _) => self.check(cx, scope, inner, expected),
            // Every constant of the type the place gives (SPEC.md §7.42.9).
            (ValueExprKind::Call { name, args, close }, _)
                if self.is_constants_of(cx, scope, name, args) =>
            {
                self.constants_of(cx, scope, e, name, args, *close, Some(expected), false)
            }
            // `Counted { ... }` where a `Counted<String>` is asked for: that
            // value (SPEC.md §7.49.4).
            (
                ValueExprKind::Record {
                    name,
                    args: None,
                    fields,
                },
                Ty::ValueRef(target),
            ) if let Some(generic) = self.generic_value(&name.text)
                && self
                    .declared
                    .get(target.as_str())
                    .is_some_and(|d| d.decl.instance_of.as_deref() == Some(name.text.as_str())) =>
            {
                let typed =
                    self.generic_record(cx, scope, name, None, fields, generic, Some(target));
                self.coerce(scope, e, typed, expected)
            }
            // A literal, or arithmetic, for a refinement: read as the base,
            // then proved to meet the refinement (SPEC.md §7.23.3).
            (_, Ty::Refined { .. })
                if flexible(e)
                    || (matches!(
                        &e.kind,
                        ValueExprKind::Unary {
                            op: UnaryOp::Neg,
                            ..
                        } | ValueExprKind::Binary {
                            op: BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul,
                            ..
                        }
                    ) && !self.uses_operator(cx, scope, e)) =>
            {
                let plain = expected.plain().clone();
                let typed = self.check(cx, scope, e, &plain);
                let steps = self
                    .narrowing(&plain, expected)
                    .expect("a refinement narrows its base");
                let expr = typed.expr.map(|of| self.refine(e.span, of, steps));
                Typed {
                    ty: typed.ty.map(|_| expected.clone()),
                    expr,
                }
            }
            // A literal for an identity is read as its base (SPEC.md
            // §7.14.9); no other expression of the base becomes one.
            (ValueExprKind::String(_) | ValueExprKind::Integer(_), Ty::Identity { base, .. }) => {
                let typed = self.check(cx, scope, e, base);
                Typed {
                    ty: typed.ty.map(|_| expected.clone()),
                    expr: typed.expr,
                }
            }
            (ValueExprKind::None, Ty::Option(inner)) => done(Expr::None { of: inner.erased() }),
            // A literal for a choice is the case its type is (SPEC.md
            // §7.29.4).
            (_, Ty::Choice(_)) if flexible(e) && !matches!(e.kind, ValueExprKind::None) => {
                let typed = self.infer(cx, scope, e, false);
                self.coerce(scope, e, typed, expected)
            }
            // A literal for an option is the option that holds it.
            (_, Ty::Option(inner)) if flexible(e) => {
                let typed = self.check(cx, scope, e, inner);
                Typed {
                    ty: typed.ty.map(|_| expected.clone()),
                    expr: typed.expr.map(|e| Expr::Some(Box::new(e))),
                }
            }
            (ValueExprKind::Integer(digits), Ty::Int) => match digits.parse::<i64>() {
                Ok(n) => done(Expr::Int(n)),
                Err(_) => {
                    self.report(Diagnostic::new(
                        Code::InvalidLiteral,
                        scope.path,
                        e.span,
                        format!("`{digits}` is above the largest `Int`, 9223372036854775807"),
                    ));
                    Typed::failed()
                }
            },
            (ValueExprKind::Integer(digits) | ValueExprKind::Decimal(digits), Ty::Decimal) => {
                done(Expr::Dec(digits.clone()))
            }
            (ValueExprKind::String(text), Ty::String) => done(Expr::Text(text.clone())),
            (ValueExprKind::String(text), Ty::Date) => {
                if is_date(text) {
                    done(Expr::Text(text.clone()))
                } else {
                    self.report(Diagnostic::new(
                        Code::InvalidLiteral,
                        scope.path,
                        e.span,
                        format!("`{text}` is not a date; a `Date` is written `\"YYYY-MM-DD\"`"),
                    ));
                    Typed::failed()
                }
            }
            (ValueExprKind::String(text), Ty::Instant) => {
                if is_instant(text) {
                    done(Expr::Text(text.clone()))
                } else {
                    self.report(Diagnostic::new(
                        Code::InvalidLiteral,
                        scope.path,
                        e.span,
                        format!(
                            "`{text}` is not an instant; an `Instant` is written \
                             `\"YYYY-MM-DDThh:mm:ssZ\"`"
                        ),
                    ));
                    Typed::failed()
                }
            }
            (ValueExprKind::List(items), Ty::List(element)) => {
                let items: Vec<Typed> = items
                    .iter()
                    .map(|item| self.check(cx, scope, item, element))
                    .collect();
                let exprs: Option<Vec<Expr>> = items.into_iter().map(|t| t.expr).collect();
                Typed::of(
                    expected.clone(),
                    exprs.map(|items| Expr::List {
                        element: element.erased(),
                        items,
                    }),
                )
            }
            // Arithmetic on numbers of the expected type.
            (
                ValueExprKind::Unary {
                    op: UnaryOp::Neg,
                    of,
                    op_span,
                },
                _,
            ) if !self.uses_operator(cx, scope, e)
                && let Some(Intrinsic::Neg { dec }) =
                    self.library.intrinsic("-", std::slice::from_ref(expected)) =>
            {
                self.chose_standard(scope.path, *op_span, "-", std::slice::from_ref(expected));
                let of = self.check(cx, scope, of, expected);
                Typed::of(
                    expected.clone(),
                    of.expr.map(|of| Expr::Neg {
                        dec,
                        of: Box::new(of),
                    }),
                )
            }
            (
                ValueExprKind::Binary {
                    op: op @ (BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul),
                    left,
                    right,
                    op_span,
                },
                _,
            ) if !self.uses_operator(cx, scope, e)
                && let Some(Intrinsic::Arith { op: arith_op, dec }) = self
                    .library
                    .intrinsic(op.text(), &[expected.clone(), expected.clone()]) =>
            {
                let both = [expected.clone(), expected.clone()];
                self.chose_standard(scope.path, *op_span, op.text(), &both);
                let op = arith_op;
                let left = self.check(cx, scope, left, expected);
                let right = self.check(cx, scope, right, expected);
                Typed::of(expected.clone(), arith(op, dec, left.expr, right.expr))
            }
            (
                ValueExprKind::Integer(_)
                | ValueExprKind::Decimal(_)
                | ValueExprKind::String(_)
                | ValueExprKind::None
                | ValueExprKind::List(_),
                _,
            ) => {
                let expected = format!("`{}`", ty_text(expected));
                self.type_mismatch(scope, e, &expected, describe(e));
                Typed::failed()
            }
            _ => {
                let typed = self.infer(cx, scope, e, false);
                self.coerce(scope, e, typed, expected)
            }
        }
    }

    /// Whether a type is a value of the program: what an operator is
    /// declared for (SPEC.md §7.20.3).
    fn own_value(&self, ty: &Ty) -> bool {
        matches!(ty.plain(), Ty::ValueRef(name) if !self.is_shape(name))
    }

    /// The type an expression is seen to have without checking it, so
    /// that nothing is reported; `None` when it is not seen that way.
    /// A test of states as a `Bool` (SPEC.md §7.7): of a dimension of the
    /// aggregate or entity the values are written in, by its name, from
    /// the tests worked out on its tags; of `e.d` where `e` is an entity,
    /// from the entity's tag.
    fn states_test(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        of: &ValueExpr,
        states: &[Name],
    ) -> Typed {
        let dimension_state = |checker: &mut Self, dim: &entia_syntax::ast::Dimension| {
            let mut found = Vec::new();
            for state in states {
                match dim.states.iter().position(|s| s.name.text == state.text) {
                    Some(k) => found.push(k),
                    None if dim.has_broken_states => {}
                    None => checker.report(
                        Diagnostic::new(
                            Code::UnknownState,
                            scope.path,
                            state.span,
                            format!(
                                "`{}` is not a state of dimension `{}`",
                                state.text, dim.name.text
                            ),
                        )
                        .with_expected(format!("a state of `{}`", dim.name.text))
                        .with_found(state.text.clone())
                        .with_fix(suggestion(
                            state,
                            dim.states.iter().map(|s| s.name.text.as_str()),
                        )),
                    ),
                }
            }
            (found.len() == states.len()).then_some(found)
        };
        let either = |tests: Vec<Expr>| {
            tests
                .into_iter()
                .reduce(|a, b| Expr::Or(Box::new(a), Box::new(b)))
                .unwrap_or(Expr::Bool(false))
        };
        match &of.ungrouped().kind {
            // A dimension of the aggregate or entity, by its name.
            ValueExprKind::Name(n) if scope.named(n).is_none() => {
                let own = scope.acting.as_ref().map(|a| a.own.clone()).zip(scope.fields);
                let owner = match own {
                    Some((_, owner)) => self.declared.get(owner).map(|d| d.decl),
                    None => self.state_owner,
                };
                let Some((d, dim)) = owner.and_then(|o| {
                    o.dimensions
                        .iter()
                        .enumerate()
                        .find(|(_, d)| d.name.text == *n)
                }) else {
                    // A field read by its name has a type, which has no
                    // states.
                    if let Some(ty) = self.peek(cx, scope, of) {
                        self.report(
                            Diagnostic::new(
                                Code::TypeMismatch,
                                scope.path,
                                of.span,
                                format!(
                                    "`is` with states tests a state dimension; `{n}` has the \
                                     type `{}`",
                                    ty_text(&ty)
                                ),
                            )
                            .with_expected("a state dimension")
                            .with_found(ty_text(&ty)),
                        );
                        return Typed::failed();
                    }
                    let candidates: Vec<&str> = owner
                        .map(|o| o.dimensions.iter().map(|d| d.name.text.as_str()).collect())
                        .unwrap_or_default();
                    let name = Name {
                        text: n.clone(),
                        span: of.span,
                    };
                    self.report(
                        Diagnostic::new(
                            Code::UnknownDimension,
                            scope.path,
                            of.span,
                            format!("unknown state dimension `{n}`"),
                        )
                        .with_expected("a state dimension")
                        .with_found(n.clone())
                        .with_fix(suggestion(&name, candidates)),
                    );
                    return Typed::failed();
                };
                let Some(found) = dimension_state(self, dim) else {
                    return Typed::failed();
                };
                if let Some((own, owner)) = own {
                    let test = bodies::in_states(&own, owner, d, &found);
                    return Typed::of(Ty::Bool, Some(test));
                }
                let mut tests = Vec::new();
                for s in found {
                    let Some(k) = self.state_pairs.iter().position(|p| *p == (d, s)) else {
                        self.report(
                            Diagnostic::new(
                                Code::NotYetSupported,
                                scope.path,
                                e.span,
                                "a test of the states by the dimension's name is not \
                                 supported here yet",
                            )
                            .with_found("test of states here"),
                        );
                        return Typed::failed();
                    };
                    let test = ValueExpr {
                        kind: ValueExprKind::Name(state_tests::name(k).to_string()),
                        span: e.span,
                    };
                    match self.expr(cx, scope, &test, Expect::Type(&Ty::Bool)).expr {
                        Some(t) => tests.push(t),
                        None => return Typed::of(Ty::Bool, None),
                    }
                }
                Typed::of(Ty::Bool, Some(either(tests)))
            }
            // `line.status is Open`: a dimension of an entity.
            // `order.status is Placed`: of an aggregate a command holds.
            ValueExprKind::Field { of: inner, field }
                if matches!(
                    self.peek(cx, scope, inner).map(|t| t.plain().clone()),
                    Some(Ty::EntityRef(_) | Ty::Aggregate(_))
                ) =>
            {
                let (Some(Ty::EntityRef(entity)) | Some(Ty::Aggregate(entity))) =
                    self.peek(cx, scope, inner).map(|t| t.plain().clone())
                else {
                    unreachable!("an entity or an aggregate")
                };
                let Some(decl) = self.declared.get(entity.as_str()).map(|d| d.decl) else {
                    return Typed::failed();
                };
                let Some((d, dim)) = decl
                    .dimensions
                    .iter()
                    .enumerate()
                    .find(|(_, d)| d.name.text == field.text)
                else {
                    self.report(
                        Diagnostic::new(
                            Code::UnknownDimension,
                            scope.path,
                            field.span,
                            format!(
                                "unknown state dimension `{}` of entity `{entity}`",
                                field.text
                            ),
                        )
                        .with_expected(format!("a state dimension of `{entity}`"))
                        .with_found(field.text.clone())
                        .with_fix(suggestion(
                            field,
                            decl.dimensions.iter().map(|d| d.name.text.as_str()),
                        )),
                    );
                    return Typed::failed();
                };
                let found = dimension_state(self, dim);
                let typed = self.infer(cx, scope, inner, false);
                let (Some(found), Some(value)) = (found, typed.expr) else {
                    return Typed::of(Ty::Bool, None);
                };
                let tests = found
                    .into_iter()
                    .map(|k| Expr::Equal {
                        ty: Ty::Int,
                        left: Box::new(Expr::EntityState {
                            of: Box::new(value.clone()),
                            entity: entity.clone(),
                            dim: d,
                        }),
                        right: Box::new(Expr::Int(k as i64)),
                    })
                    .collect();
                Typed::of(Ty::Bool, Some(either(tests)))
            }
            _ => {
                self.infer(cx, scope, of, true);
                self.report(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        scope.path,
                        of.span,
                        "`is` with states tests a state dimension: write the dimension's \
                         name, or `entity.dimension` for an entity",
                    )
                    .with_expected("a state dimension")
                    .with_found(describe(of).to_string()),
                );
                Typed::failed()
            }
        }
    }

    fn peek(&self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr) -> Option<Ty> {
        match &e.kind {
            ValueExprKind::Group(inner) => self.peek(cx, scope, inner),
            ValueExprKind::Constant { owner, name } => self.peek_constant(cx, owner, name),
            ValueExprKind::Bool(_) => Some(Ty::Bool),
            ValueExprKind::IsNone(_) | ValueExprKind::IsStates { .. } => Some(Ty::Bool),
            ValueExprKind::Template(_) => Some(self.structured_string().unwrap_or(Ty::String)),
            ValueExprKind::Name(name) => {
                let Some((place, ty)) = scope.named(name) else {
                    // A field of the aggregate an action changes (SPEC.md
                    // §7.12.11), as `expr` reads it.
                    let aggregate = scope.fields?;
                    let decl = self.declared.get(aggregate)?.decl;
                    let Some(field) = decl.fields.iter().find(|f| f.name.text == *name) else {
                        return self.state_field(scope, name).map(|(ty, _)| ty);
                    };
                    let ty = self.resolve(&field.ty)?;
                    return Some(match field.identity {
                        Some(_) => Ty::Identity {
                            entity: aggregate.to_string(),
                            base: Box::new(ty),
                        },
                        None => ty,
                    });
                };
                if let Some((_, case)) = scope.cases.get(&place) {
                    return Some(case.clone());
                }
                match ty? {
                    Ty::Option(inner) if scope.known.contains(&place) => Some(*inner),
                    ty => Some(ty),
                }
            }
            ValueExprKind::Call { name, .. } if scope.function(&name.text).is_some() => {
                scope.function(&name.text).map(|p| p.result.clone())
            }
            ValueExprKind::Call { name, args, .. }
                if self.library.of_list(&name.text) && !self.own(cx, scope, &name.text, args) =>
            {
                match (name.text.as_str(), self.peek(cx, scope, args.first()?)?) {
                    ("count", _) => Some(Ty::Int),
                    ("at", Ty::List(element)) => Some(*element),
                    ("append", list @ Ty::List(_)) => Some(list),
                    _ => None,
                }
            }
            ValueExprKind::Call { name, args, .. }
                if name.text == "toInt"
                    && self.library.is_function("toInt")
                    && !self.own(cx, scope, &name.text, args) =>
            {
                Some(Ty::Int)
            }
            ValueExprKind::Call { name, args, .. }
                if name.text == "isInt"
                    && self.library.is_function("isInt")
                    && !self.own(cx, scope, &name.text, args) =>
            {
                Some(Ty::Bool)
            }
            ValueExprKind::Call { name, args, .. }
                if name.text == "length"
                    && self.library.is_function("length")
                    && !self.own(cx, scope, &name.text, args) =>
            {
                Some(Ty::Int)
            }
            ValueExprKind::Call { name, args, .. }
                if name.text == "trim"
                    && self.library.is_function("trim")
                    && !self.own(cx, scope, &name.text, args) =>
            {
                Some(Ty::String)
            }
            ValueExprKind::Call { name, args, .. }
                if name.text == "remainder"
                    && self.library.is_function("remainder")
                    && !self.own(cx, scope, &name.text, args) =>
            {
                Some(Ty::Int)
            }
            ValueExprKind::Call { name, args, .. }
                if !cx.signatures.contains_key(name.text.as_str())
                    || args.iter().any(|a| {
                        matches!(self.peek(cx, scope, a), Some(Ty::ValueRef(n))
                            if self.shape_limits.contains_key(&n))
                    }) =>
            {
                self.peek_overload(cx, scope, &name.text, args)
            }
            ValueExprKind::Call { name, args, .. } => {
                let signature = cx.signatures.get(name.text.as_str())?;
                if signature.type_parameters.is_empty() || args.len() != signature.params.len() {
                    return signature.result.clone();
                }
                let bound = self.peek_type_parameters(cx, scope, signature, args);
                signature
                    .type_parameters
                    .iter()
                    .all(|(n, _)| bound.contains_key(n))
                    .then(|| {
                        signature
                            .result
                            .as_ref()
                            .map(|r| self.stands_for(r, &bound))
                    })?
            }
            ValueExprKind::Record { name, args, fields }
                if let Some(generic) = self.generic_value(&name.text) =>
            {
                self.peek_generic_record(cx, scope, name, args.as_deref(), fields, generic)
            }
            ValueExprKind::Record {
                name,
                args: Some(args),
                ..
            } => self
                .resolve(&entia_syntax::ast::TypeRef {
                    name: name.clone(),
                    args: Some(args.clone()),
                })
                .filter(|t| matches!(t, Ty::Identity { .. })),
            ValueExprKind::Record { name, .. } => {
                let declared = self.declared.get(name.text.as_str())?;
                match declared.decl.refines {
                    Some(_) => self.resolve(&entia_syntax::ast::TypeRef {
                        name: name.clone(),
                        args: None,
                    }),
                    None => {
                        (declared.kind == DeclKind::Value).then(|| Ty::ValueRef(name.text.clone()))
                    }
                }
            }
            ValueExprKind::With { base, .. } => self.peek(cx, scope, base),
            // What the function kept in the field gives (SPEC.md §7.50.3).
            ValueExprKind::FieldCall { of, field, .. } => {
                let kept = ValueExpr {
                    kind: ValueExprKind::Field {
                        of: of.clone(),
                        field: field.clone(),
                    },
                    span: e.span,
                };
                match self.peek(cx, scope, &kept)? {
                    Ty::Function { result, .. } => Some(*result),
                    _ => None,
                }
            }
            ValueExprKind::Field { of, field } => {
                let of = self.peek(cx, scope, of)?;
                // `id.value` (SPEC.md §7.14.9).
                if let Ty::Identity { base, .. } = &of {
                    return (field.text == IDENTITY_VALUE).then(|| (**base).clone());
                }
                let (Ty::ValueRef(name)
                | Ty::Aggregate(name)
                | Ty::Unidentified(name)
                | Ty::EntityRef(name)) = of.plain().clone()
                else {
                    return None;
                };
                let decl = self.declared.get(name.as_str())?.decl;
                let field = decl.fields.iter().find(|f| f.name.text == field.text)?;
                // An `Unidentified<...>` has no identity (SPEC.md §7.34.4).
                if field.identity.is_some() && matches!(of, Ty::Unidentified(_)) {
                    return None;
                }
                let ty = self.resolve(&field.ty)?;
                // An aggregate's identity reads as its `Identity` (SPEC.md
                // §7.33.2).
                Some(match (field.identity, of.plain()) {
                    (Some(_), Ty::Aggregate(_) | Ty::EntityRef(_)) => Ty::Identity {
                        entity: name,
                        base: Box::new(ty),
                    },
                    _ => ty,
                })
            }
            ValueExprKind::Unary { .. } | ValueExprKind::Binary { .. } => {
                let (symbol, _, operands) = operator_use(e)?;
                // Operators come from the base (SPEC.md §7.23.4).
                let types: Vec<Option<Ty>> = operands
                    .iter()
                    .map(|o| self.peek(cx, scope, o).map(|t| t.erased()))
                    .collect();
                // An operator of a type parameter's shape, or one written
                // once for a shape (SPEC.md §7.24).
                if types.iter().flatten().any(|t| matches!(t, Ty::ValueRef(_)))
                    && let Some(all) = types.iter().cloned().collect::<Option<Vec<Ty>>>()
                    && let Some(found) = self.find_operator(cx, symbol, &all, 0)
                {
                    return found.result;
                }
                if types.iter().flatten().any(|t| self.own_value(t)) {
                    let fits = |types: &[Option<Ty>]| {
                        cx.operators
                            .iter()
                            .filter(|o| {
                                o.symbol == symbol
                                    && o.params.len() == types.len()
                                    && types
                                        .iter()
                                        .zip(&o.params)
                                        .all(|(t, p)| t.as_ref().is_none_or(|t| t == p))
                            })
                            .collect::<Vec<_>>()
                    };
                    let mut found = fits(&types);
                    if found.len() > 1 {
                        // As a use is matched (SPEC.md §7.20.4): a
                        // literal is then read as on its own.
                        let types: Vec<Option<Ty>> = types
                            .into_iter()
                            .zip(&operands)
                            .map(|(t, o)| t.or_else(|| natural(o)))
                            .collect();
                        found = fits(&types);
                    }
                    let [operator] = found.as_slice() else {
                        return None;
                    };
                    return cx.signatures.get(operator.name)?.result.clone();
                }
                match symbol {
                    "+" | "-" | "*" => types.into_iter().flatten().next(),
                    _ => Some(Ty::Bool),
                }
            }
            _ => None,
        }
    }

    /// Whether `e` uses an operator of the program: the program declares
    /// one for that operator and number of operands, and an operand is
    /// seen to be a value of the program (SPEC.md §7.20.4).
    fn uses_operator(&self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr) -> bool {
        operator_use(e).is_some_and(|(symbol, _, operands)| {
            self.operator_applies(cx, scope, symbol, &operands)
        })
    }

    fn operator_applies(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        operands: &[&ValueExpr],
    ) -> bool {
        cx.operators
            .iter()
            .any(|o| o.symbol == symbol && o.params.len() == operands.len())
            && operands
                .iter()
                .any(|o| self.peek(cx, scope, o).is_some_and(|t| self.own_value(&t)))
    }

    /// A use of an operator of the program (SPEC.md §7.20.4): a call of
    /// the operator whose parameter types are the types of the operands.
    /// `None` when the built-in meaning applies.
    fn user_operator(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        span: Span,
        operands: &[&ValueExpr],
        quiet: bool,
    ) -> Option<Typed> {
        if !self.operator_applies(cx, scope, symbol, operands) {
            return None;
        }
        // An operand that is not a literal says its own type.
        let mut typed: Vec<Option<Typed>> = operands
            .iter()
            .map(|o| (!flexible(o)).then(|| self.infer(cx, scope, o, quiet)))
            .collect();
        let fits = |operator: &&Operator<'a>, typed: &[Option<Typed>]| {
            operator.symbol == symbol
                && operator.params.len() == typed.len()
                && typed.iter().zip(&operator.params).all(|(t, p)| {
                    t.as_ref()
                        .is_none_or(|t| t.ty.as_ref().map(Ty::erased).as_ref() == Some(p))
                })
        };
        let reported = |typed: &[Option<Typed>]| typed.iter().flatten().any(|t| t.ty.is_none());
        let mut candidates: Vec<&Operator<'a>> = Vec::new();
        if !reported(&typed) {
            candidates = cx.operators.iter().filter(|o| fits(o, &typed)).collect();
            if candidates.len() > 1 {
                // Several fit: a literal is read as what it is on its own.
                for (slot, operand) in typed.iter_mut().zip(operands) {
                    if slot.is_none() {
                        *slot = Some(self.infer(cx, scope, operand, quiet));
                    }
                }
                candidates.retain(|o| fits(o, &typed));
            }
        }
        // A literal operand is read as the parameter's type, which must
        // then be one a literal can have.
        let literal_fits = |operator: &Operator<'a>, typed: &[Option<Typed>]| {
            typed.iter().zip(&operator.params).all(|(t, p)| {
                t.is_some()
                    || matches!(
                        p,
                        Ty::Int | Ty::Decimal | Ty::String | Ty::Date | Ty::Instant
                    )
            })
        };
        candidates.retain(|o| literal_fits(o, &typed));
        let Some(operator) = candidates.first().copied() else {
            for (slot, operand) in typed.iter().zip(operands) {
                if slot.is_none() {
                    self.infer(cx, scope, operand, true);
                }
            }
            if !reported(&typed) {
                let types: Vec<String> = typed
                    .iter()
                    .zip(operands)
                    .map(
                        |(t, operand)| match t.as_ref().and_then(|t| t.ty.as_ref()) {
                            Some(ty) => format!("`{}`", ty_text(ty)),
                            None => describe(operand).to_string(),
                        },
                    )
                    .collect();
                let text = operator_text(symbol, &types);
                self.report(
                    Diagnostic::new(
                        Code::OperatorNotDeclared,
                        scope.path,
                        span,
                        format!("the program has no operator {text}"),
                    )
                    .with_expected("an operator of the program")
                    .with_found(text),
                );
            }
            return Some(Typed::failed());
        };
        self.chose(scope.path, span, symbol, operator.name);
        let signature = cx.signatures.get(operator.name)?;
        let args: Option<Vec<Expr>> = typed
            .into_iter()
            .zip(operands)
            .zip(&operator.params)
            .map(|((typed, operand), param)| match typed {
                Some(typed) => typed.expr,
                None => self.check(cx, scope, operand, param).expr,
            })
            .collect::<Vec<_>>()
            .into_iter()
            .collect();
        Some(Typed {
            ty: signature.result.clone(),
            expr: args.map(|args| {
                self.at(
                    span,
                    Expr::Call {
                        function: signature.index,
                        args,
                    },
                )
            }),
        })
    }

    /// A use of an operator that the standard library writes in Entia
    /// (SPEC.md §7.21.4): its body, with the operands in place of the
    /// parameters, to be checked where the use is. `None` for any other
    /// expression. In the standard library itself the operators keep the
    /// meaning the compiler gives them, so that no body uses itself.
    fn written_in_entia(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
    ) -> Option<ValueExpr> {
        if self.standard {
            return None;
        }
        let (symbol, op_span, operands): (&str, Span, Vec<&ValueExpr>) = match &e.kind {
            ValueExprKind::Unary { op, op_span, of } => (
                match op {
                    UnaryOp::Not => "not",
                    UnaryOp::Neg => "-",
                },
                *op_span,
                vec![of],
            ),
            ValueExprKind::Binary {
                op,
                op_span,
                left,
                right,
            } => (op.text(), *op_span, vec![left, right]),
            _ => return None,
        };
        let mut bodies = self.library.bodies(symbol, operands.len()).peekable();
        bodies.peek()?;
        if self.uses_operator(cx, scope, e) {
            return None;
        }
        let types: Vec<Option<Ty>> = operands.iter().map(|o| self.peek(cx, scope, o)).collect();
        let (_, template) = self
            .library
            .bodies(symbol, operands.len())
            .find(|(params, _)| match params {
                None => true,
                Some(params) => {
                    types.iter().any(Option::is_some)
                        && types
                            .iter()
                            .zip(params.iter())
                            .all(|(t, p)| t.as_ref().is_none_or(|t| t == p))
                }
            })?;
        self.chose_template(scope.path, op_span, symbol, template);
        Some(template.apply(&operands, e.span, op_span))
    }

    /// Why an operator of the standard library is missing, as an
    /// expected text: the types it is declared for (`` `Int` or
    /// `Decimal` ``).
    fn operand_text(&self, symbol: &str, count: usize) -> String {
        let types: Vec<String> = self
            .library
            .operand_types(symbol, count)
            .into_iter()
            .map(|t| format!("`{}`", ty_text(t)))
            .collect();
        match types.as_slice() {
            [] => format!("a type with `{symbol}`"),
            [one] => one.clone(),
            [rest @ .., last] => format!("{} or {last}", rest.join(", ")),
        }
    }

    /// An operator the standard library does not declare for these
    /// operand types, though the operands fit what it takes.
    fn not_in_standard(&mut self, scope: &Scope<'_>, span: Span, symbol: &str, types: &[&Ty]) {
        let types: Vec<String> = types.iter().map(|t| format!("`{}`", ty_text(t))).collect();
        let text = operator_text(symbol, &types);
        self.report(
            Diagnostic::new(
                Code::OperatorNotDeclared,
                scope.path,
                span,
                format!("the standard library has no operator {text}"),
            )
            .with_expected("an operator of the standard library")
            .with_found(text),
        );
    }

    /// The two operands of a comparison or of an arithmetic operator: the
    /// side that is not a literal says the type for the other
    /// (SPEC.md §7.17.5).
    fn operands(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        left: &ValueExpr,
        right: &ValueExpr,
        quiet: bool,
    ) -> (Typed, Typed) {
        // The other side is read as the base: operators and comparisons
        // come from it (SPEC.md §7.23.4).
        // A combination is read as the side the other operand is, and
        // next to a literal as its side without fields (SPEC.md §7.31.5).
        if flexible(left) && !flexible(right) {
            let mut right_typed = self.infer(cx, scope, right, quiet);
            if let Some(side) = right_typed.ty.as_ref().and_then(|t| self.plain_side(t)) {
                right_typed = self.as_side(right.span, right_typed, &side);
            }
            let right = right_typed;
            let base = right.ty.as_ref().map(read_as);
            let left = self.expr(cx, scope, left, Self::expect_of(&base));
            (left, right)
        } else {
            let mut left_typed = self.infer(cx, scope, left, quiet);
            if let Some(ty) = left_typed.ty.clone()
                && self.combination(&ty).is_some()
            {
                let other = match flexible(right) {
                    true => self.plain_side(&ty),
                    false => self.peek(cx, scope, right).filter(|other| *other != ty),
                };
                if let Some(other) = other {
                    left_typed = self.as_side(left.span, left_typed, &other);
                }
            }
            let left = left_typed;
            let base = left.ty.as_ref().map(read_as);
            let right = self.expr(cx, scope, right, Self::expect_of(&base));
            (left, right)
        }
    }

    /// An expression whose place does not say its type. `quiet`: the place
    /// would have said it, but that was reported already, so a literal that
    /// needs it is not reported.
    fn infer(&mut self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr, quiet: bool) -> Typed {
        if let Some(typed) = self.siblings_compared(cx, scope, e) {
            return typed;
        }
        if let Some((symbol, span, operands)) = operator_use(e) {
            // What is written once for a shape, then what a type
            // parameter's shape asks for (SPEC.md §7.24.3, §7.24.4).
            if let Some(template) = self.shape_template(cx, scope, symbol, &operands) {
                self.chose_template(scope.path, span, symbol, template);
                let body = template.apply(&operands, e.span, span);
                return self.infer(cx, scope, &body, quiet);
            }
            if let Some(typed) = self.limit_operator(cx, scope, symbol, span, &operands, quiet) {
                self.chose(scope.path, span, symbol, "");
                return typed;
            }
        }
        if let Some((symbol, span, operands)) = operator_use(e)
            && let Some(typed) = self.user_operator(cx, scope, symbol, span, &operands, quiet)
        {
            return typed;
        }
        if let Some(body) = self.written_in_entia(cx, scope, e) {
            return self.infer(cx, scope, &body, quiet);
        }
        if let Some((symbol, span, operands)) = operator_use(e)
            && let Some(typed) = self.shape_miss(cx, scope, symbol, span, &operands)
        {
            return typed;
        }
        match &e.kind {
            ValueExprKind::Constant { owner, name } => {
                self.constant_use(cx, scope, e, owner, name, quiet)
            }
            // Nothing says the type of `constantsOf()` (SPEC.md §7.42.9).
            ValueExprKind::Call { name, args, close }
                if self.is_constants_of(cx, scope, name, args) =>
            {
                self.constants_of(cx, scope, e, name, args, *close, None, quiet)
            }
            ValueExprKind::New {
                name,
                fields,
                start,
                ..
            } => {
                let made = self.new_entity(cx, scope, name, fields, start);
                Typed::of(self.whole(&name.text), made)
            }
            ValueExprKind::Group(inner) => self.infer(cx, scope, inner, quiet),
            ValueExprKind::Integer(_) => self.check(cx, scope, e, &Ty::Int),
            ValueExprKind::Decimal(_) => self.check(cx, scope, e, &Ty::Decimal),
            ValueExprKind::String(text) => Typed::of(Ty::String, Some(Expr::Text(text.clone()))),
            // A text with names inside (SPEC.md §7.30): each name is an
            // `Int`, a `String` or a `Bool`, or a refinement of one, or the
            // id of an aggregate (§7.28.2).
            ValueExprKind::Template(parts) => {
                let mut joined = Some(Vec::new());
                // What the text was made of, for a `StructuredString`
                // (SPEC.md §7.31.7): the text as written, the names and
                // their values.
                let mut written = String::new();
                let mut names = Vec::new();
                let mut values = Vec::new();
                for part in parts {
                    let mut typed = self.infer(cx, scope, part, quiet);
                    // A combination is its side without fields (§7.31.4).
                    if let Some(side) = typed.ty.as_ref().and_then(|t| self.plain_side(t)) {
                        typed = self.as_side(part.span, typed, &side);
                    }
                    match &part.kind {
                        ValueExprKind::String(text) => {
                            written.push_str(&text.replace('\\', "\\\\").replace('{', "\\{"))
                        }
                        ValueExprKind::Name(name) => {
                            written.push_str(&format!("{{{name}}}"));
                            names.push(Expr::Text(name.clone()));
                            if let (Some(ty), Some(expr)) = (&typed.ty, &typed.expr) {
                                values.push((ty.clone(), expr.clone()));
                            }
                        }
                        _ => {}
                    }
                    // An identity is never a `String`: its `.value` is
                    // shown through a `let` (SPEC.md §7.14.9).
                    if let Some(ty) = &typed.ty
                        && !match ty.plain() {
                            _ if identity_base(ty).is_some() => false,
                            Ty::Int | Ty::String | Ty::Bool => true,
                            _ => false,
                        }
                    {
                        if !quiet {
                            self.type_mismatch(
                                scope,
                                part,
                                "an `Int`, a `String` or a `Bool`",
                                &match ty {
                                    Ty::Identity { .. } => format!(
                                        "`{}`; an identity is never a `String`: name a `let` of \
                                         its `.value` instead",
                                        ty_text(ty)
                                    ),
                                    _ => format!("`{}`", ty_text(ty)),
                                },
                            );
                        }
                        joined = None;
                        continue;
                    }
                    match (typed.expr, &mut joined) {
                        (Some(e), Some(items)) => items.push(e),
                        _ => joined = None,
                    }
                }
                let Some(joined) = joined else {
                    return Typed::of(self.structured_string().unwrap_or(Ty::String), None);
                };
                self.structured(Expr::Join(joined), written, names, values)
            }
            ValueExprKind::Bool(b) => Typed::of(Ty::Bool, Some(Expr::Bool(*b))),
            ValueExprKind::None => {
                if !quiet {
                    self.report(
                        Diagnostic::new(
                            Code::TypeNotKnown,
                            scope.path,
                            e.span,
                            "nothing here says which `Option` this `none` is; give it where a \
                             type is expected (a parameter, a field, the result)",
                        )
                        .with_found("none"),
                    );
                }
                Typed::failed()
            }
            ValueExprKind::List(items) => {
                let Some((first, rest)) = items.split_first() else {
                    if !quiet {
                        self.report(
                            Diagnostic::new(
                                Code::TypeNotKnown,
                                scope.path,
                                e.span,
                                "nothing here says what this empty list holds; give it where \
                                 a type is expected (a parameter, a field, the result)",
                            )
                            .with_found("[]"),
                        );
                    }
                    return Typed::failed();
                };
                let first = self.infer(cx, scope, first, quiet);
                let rest: Vec<Typed> = rest
                    .iter()
                    .map(|item| self.expr(cx, scope, item, Self::expect_of(&first.ty)))
                    .collect();
                let Some(element) = first.ty.clone() else {
                    return Typed::failed();
                };
                let exprs: Option<Vec<Expr>> =
                    std::iter::once(first).chain(rest).map(|t| t.expr).collect();
                Typed::of(
                    Ty::List(Box::new(element.clone())),
                    exprs.map(|items| Expr::List {
                        element: element.erased(),
                        items,
                    }),
                )
            }
            // `option else fallback` (SPEC.md §7.27.8).
            ValueExprKind::Else { of, otherwise } => {
                let option = self.infer(cx, scope, of, quiet);
                let inner = match option.ty.clone() {
                    Some(Ty::Option(inner)) => *inner,
                    Some(other) => {
                        if !quiet {
                            self.type_mismatch(
                                scope,
                                of,
                                "an option",
                                &format!("`{}`", ty_text(&other)),
                            );
                        }
                        self.infer(cx, scope, otherwise, true);
                        return Typed::failed();
                    }
                    None => {
                        self.infer(cx, scope, otherwise, true);
                        return Typed::failed();
                    }
                };
                let whole = Ty::Option(Box::new(inner.clone()));
                // The fallback is an option too: the result stays one.
                let keep = matches!(otherwise.ungrouped().kind, ValueExprKind::None)
                    || self
                        .peek(cx, scope, otherwise)
                        .is_some_and(|t| matches!(t, Ty::Option(_)));
                let (ty, fallback) = if keep {
                    (whole.clone(), self.check(cx, scope, otherwise, &whole))
                } else {
                    (inner.clone(), self.check(cx, scope, otherwise, &inner))
                };
                match (option.expr, fallback.expr) {
                    (Some(of), Some(otherwise)) => Typed::of(
                        ty,
                        Some(Expr::Else {
                            of: Box::new(of),
                            otherwise: Box::new(otherwise),
                            keep,
                        }),
                    ),
                    _ if fallback.ty.is_none() => Typed::failed(),
                    _ => Typed::of(ty, None),
                }
            }
            // `lifecycle is Draft`, `line.status is Open` (SPEC.md §7.7):
            // an ordinary `Bool`.
            ValueExprKind::IsStates { of, states } => self.states_test(cx, scope, e, of, states),
            // `name is none` (SPEC.md §7.27.3).
            ValueExprKind::IsNone(of) => {
                // Any expression of an option (SPEC.md §7.27.3); a name
                // also tells what it holds after the test (§7.27.4).
                let named = match &of.ungrouped().kind {
                    ValueExprKind::Name(name) => scope.named(name).map(|at| (name, at)),
                    _ => None,
                };
                let Some((name, (place, ty))) = named else {
                    let typed = self.infer(cx, scope, of, quiet);
                    return match typed.ty {
                        Some(Ty::Option(_)) => {
                            Typed::of(Ty::Bool, typed.expr.map(|of| Expr::IsNone(Box::new(of))))
                        }
                        Some(ty) => {
                            self.type_mismatch(
                                scope,
                                of,
                                "an option",
                                &format!("`{}`", ty_text(&ty)),
                            );
                            Typed::of(Ty::Bool, None)
                        }
                        None => Typed::of(Ty::Bool, None),
                    };
                };
                // A `var` is tested like any expression: it can change
                // after the test, so the test tells nothing after it.
                if matches!(place, Place::Let(k) if scope.vars.contains(&k)) {
                    return match ty {
                        Some(Ty::Option(_)) => {
                            Typed::of(Ty::Bool, Some(Expr::IsNone(Box::new(place.expr()))))
                        }
                        Some(ty) => {
                            self.type_mismatch(
                                scope,
                                of,
                                "an option",
                                &format!("`{}`", ty_text(&ty)),
                            );
                            Typed::of(Ty::Bool, None)
                        }
                        None => Typed::of(Ty::Bool, None),
                    };
                }
                match ty {
                    Some(Ty::Option(_)) if !scope.known.contains(&place) => {
                        Typed::of(Ty::Bool, Some(Expr::IsNone(Box::new(place.expr()))))
                    }
                    Some(ty) => {
                        // Where a test told what it holds, it is that.
                        let found = match (scope.known.contains(&place), &ty) {
                            (true, Ty::Option(inner)) => format!(
                                "`{}`: here `{name}` is known to hold something",
                                ty_text(inner)
                            ),
                            _ => format!("`{}`", ty_text(&ty)),
                        };
                        self.type_mismatch(scope, of, "an option", &found);
                        Typed::of(Ty::Bool, None)
                    }
                    None => Typed::of(Ty::Bool, None),
                }
            }
            ValueExprKind::Name(name) => {
                // A deleted aggregate is gone (SPEC.md §7.16.3).
                if self.effects.is_some()
                    && let Some((Place::Let(k), _)) = scope.named(name)
                    && let Some(deleted) = self.deleted_lets.get(&k).copied()
                {
                    self.report(
                        Diagnostic::new(
                            Code::UsedAfterDelete,
                            scope.path,
                            e.span,
                            format!("`{name}` was deleted before this"),
                        )
                        .with_found(name.to_string())
                        .with_related(scope.path, deleted, "deleted here"),
                    );
                    return Typed::failed();
                }
                if let Some((place, ty)) = scope.named(name) {
                    // Inside `is Case { }` a choice is that case (SPEC.md
                    // §7.29.5).
                    if let Some((case, ty)) = scope.cases.get(&place) {
                        return Typed::of(
                            ty.clone(),
                            Some(Expr::CaseOf {
                                of: Box::new(place.expr()),
                                case: *case,
                            }),
                        );
                    }
                    // After a test, an option is what it holds (SPEC.md
                    // §7.27.4).
                    return match ty {
                        Some(Ty::Option(inner)) if scope.known.contains(&place) => {
                            Typed::of(*inner, Some(Expr::Held(Box::new(place.expr()))))
                        }
                        ty => Typed {
                            ty,
                            expr: Some(place.expr()),
                        },
                    };
                }
                let as_name = Name {
                    text: name.clone(),
                    span: e.span,
                };
                // A field of the aggregate an action changes (SPEC.md
                // §7.12.11).
                if let Some(aggregate) = scope.fields
                    && self
                        .declared
                        .get(aggregate)
                        .is_some_and(|d| d.decl.fields.iter().any(|f| f.name.text == *name))
                {
                    if let Some(acting) = &scope.acting {
                        let now = Typed::of(self.whole(aggregate), Some(acting.own.clone()));
                        return match now.ty {
                            Some(Ty::EntityRef(_)) => {
                                self.entity_field(scope, now, aggregate, &as_name)
                            }
                            _ => self.aggregate_field(scope, now, aggregate, e, &as_name),
                        };
                    }
                    let before =
                        Typed::of(Ty::Aggregate(aggregate.to_string()), Some(Expr::Param(0)));
                    return self.aggregate_field(scope, before, aggregate, e, &as_name);
                }
                if let Some((ty, e)) = self.state_field(scope, name) {
                    return Typed::of(ty, Some(e));
                }
                // A parameter that takes a function is called or given on
                // (SPEC.md §7.39.1).
                if scope.function(name).is_some() {
                    if !quiet {
                        self.report(
                            Diagnostic::new(
                                Code::TypeMismatch,
                                scope.path,
                                e.span,
                                format!(
                                    "`{name}` takes a function: call it (`{name}(...)`) or give \
                                     it to a parameter that takes a function; it is not a value"
                                ),
                            )
                            .with_expected("a value")
                            .with_found(name.clone()),
                        );
                    }
                    return Typed::failed();
                }
                let candidates = scope
                    .params
                    .iter()
                    .chain(&scope.lets)
                    .map(|(n, _)| *n)
                    .filter(|n| !n.is_empty())
                    .collect::<Vec<_>>();
                if scope.fields.is_some() {
                    // In an action (SPEC.md §7.12.11).
                    self.report(
                        Diagnostic::new(
                            Code::UnknownParameter,
                            scope.path,
                            e.span,
                            format!("`{name}` is not a parameter, `let` or field of this action"),
                        )
                        .with_expected("a parameter, `let` or field of this action")
                        .with_found(name.clone())
                        .with_fix(suggestion(&as_name, candidates)),
                    );
                    return Typed::failed();
                }
                self.report(
                    Diagnostic::new(
                        Code::UnknownName,
                        scope.path,
                        e.span,
                        format!("`{name}` is not {}", scope.names),
                    )
                    .with_expected(scope.names)
                    .with_found(name.clone())
                    .with_fix(suggestion(&as_name, candidates)),
                );
                Typed::failed()
            }
            // A call of an operation inside an expression (SPEC.md §7.26.4).
            ValueExprKind::Operation {
                effect, name, args, ..
            } => {
                let found = self.operation_of(scope.path, effect, name);
                for arg in args {
                    self.infer(cx, scope, arg, true);
                }
                match found {
                    Some((_, Some(_))) => self.report(
                        Diagnostic::new(
                            Code::NotYetSupported,
                            scope.path,
                            effect.span,
                            "a call of an operation that gives a value is the whole \
                             expression of a `let`, a `var` or an assignment so far",
                        )
                        .with_found("operation inside an expression"),
                    ),
                    Some((_, None)) => {
                        let operation = format!("{}.{}", effect.text, name.text);
                        self.report(
                            Diagnostic::new(
                                Code::TypeMismatch,
                                scope.path,
                                e.span,
                                format!("`{operation}` gives no value"),
                            )
                            .with_expected("a value")
                            .with_found(format!("{operation}(...), which gives none")),
                        )
                    }
                    None => {}
                }
                Typed::failed()
            }
            // An action gives no value: it is a statement of its own
            // (SPEC.md §7.28.2).
            ValueExprKind::FieldCall {
                of,
                field,
                args,
                close,
            } => self.field_call(cx, scope, e, of, field, args, *close, quiet),
            // A field that keeps a function, named alone in the rules of its
            // value (SPEC.md §7.50.3).
            ValueExprKind::Call { name, args, close }
                if matches!(
                    scope.named(&name.text),
                    Some((_, Some(Ty::Function { .. })))
                ) =>
            {
                let Some((place, ty)) = scope.named(&name.text) else {
                    return Typed::failed();
                };
                let held = Typed {
                    ty,
                    expr: Some(place.expr()),
                };
                self.call_kept(cx, scope, held, name, args, *close)
            }
            ValueExprKind::ActionCall { target, args, .. } => {
                for arg in args {
                    self.infer(cx, scope, arg, true);
                }
                self.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        scope.path,
                        target.span,
                        "an action is called as a statement of its own: `x.action(...)`",
                    )
                    .with_found("action inside an expression"),
                );
                Typed::failed()
            }
            // A call of a parameter that takes a function (SPEC.md
            // §7.39.1): in a use, a call of what was given.
            ValueExprKind::Call { name, args, close } if scope.function(&name.text).is_some() => {
                let Some(parameter) = scope.function(&name.text).cloned() else {
                    return Typed::failed();
                };
                if args.len() != parameter.params.len() {
                    self.report(
                        Diagnostic::new(
                            Code::ArgumentCount,
                            scope.path,
                            *close,
                            format!(
                                "`{}` takes {} argument(s), found {}",
                                name.text,
                                parameter.params.len(),
                                args.len()
                            ),
                        )
                        .with_expected(parameter.params.len().to_string())
                        .with_found(args.len().to_string()),
                    );
                    for arg in args {
                        self.infer(cx, scope, arg, true);
                    }
                    return Typed {
                        ty: Some(parameter.result),
                        expr: None,
                    };
                }
                let typed: Vec<Typed> = args
                    .iter()
                    .zip(&parameter.params)
                    .map(|(arg, param)| self.expr(cx, scope, arg, Expect::Type(param)))
                    .collect();
                let exprs: Option<Vec<Expr>> = typed.into_iter().map(|t| t.expr).collect();
                let expr = exprs
                    .zip(parameter.given)
                    .map(|(mut args, (given, places))| {
                        args.extend(places.into_iter().map(Expr::Param));
                        self.at(
                            name.span,
                            Expr::Call {
                                function: given.function,
                                args,
                            },
                        )
                    });
                Typed {
                    ty: Some(parameter.result),
                    expr,
                }
            }
            // A lambda is what a parameter that takes a function is given
            // (SPEC.md §7.39.2); a call types it.
            ValueExprKind::Lambda { .. } => {
                if !quiet {
                    self.report(
                        Diagnostic::new(
                            Code::NotYetSupported,
                            scope.path,
                            e.span,
                            "a lambda is written as an argument for a parameter that takes a \
                             function; it is not a value to keep or give back yet",
                        )
                        .with_found("lambda outside an argument"),
                    );
                }
                Typed::failed()
            }
            // `remainder` of the standard library (SPEC.md §7.26.7): its
            // rule is proved at each call.
            ValueExprKind::Call { name, args, close }
                if name.text == "remainder"
                    && self.library.is_function("remainder")
                    && !self.own(cx, scope, &name.text, args) =>
            {
                self.chose_provided(scope.path, name);
                let [a, b] = args.as_slice() else {
                    self.report(
                        Diagnostic::new(
                            Code::ArgumentCount,
                            scope.path,
                            *close,
                            format!("`remainder` takes 2 argument(s), found {}", args.len()),
                        )
                        .with_expected("2")
                        .with_found(args.len().to_string()),
                    );
                    for arg in args {
                        self.infer(cx, scope, arg, true);
                    }
                    return Typed {
                        ty: Some(Ty::Int),
                        expr: None,
                    };
                };
                let a = self.check(cx, scope, a, &Ty::Int).expr;
                let b = self.check(cx, scope, b, &Ty::Int).expr;
                let expr = a
                    .zip(b)
                    .map(|(a, b)| self.at(name.span, Expr::Remainder(Box::new(a), Box::new(b))));
                Typed::of(Ty::Int, expr)
            }
            // `count`, `at` and `append` of the standard library (SPEC.md
            // §7.40): for every list.
            ValueExprKind::Call { name, args, close }
                if self.library.of_list(&name.text) && !self.own(cx, scope, &name.text, args) =>
            {
                self.chose_provided(scope.path, name);
                let takes = match name.text.as_str() {
                    "count" => 1,
                    _ => 2,
                };
                if args.len() != takes {
                    self.report(
                        Diagnostic::new(
                            Code::ArgumentCount,
                            scope.path,
                            *close,
                            format!(
                                "`{}` takes {takes} argument(s), found {}",
                                name.text,
                                args.len()
                            ),
                        )
                        .with_expected(takes.to_string())
                        .with_found(args.len().to_string()),
                    );
                    for arg in args {
                        self.infer(cx, scope, arg, true);
                    }
                    return match name.text.as_str() {
                        "count" => Typed::of(Ty::Int, None),
                        _ => Typed::failed(),
                    };
                }
                let list = self.infer(cx, scope, &args[0], quiet);
                let element = match &list.ty {
                    Some(Ty::List(element)) => Some((**element).clone()),
                    Some(other) => {
                        let found = format!("`{}`", ty_text(other));
                        self.type_mismatch(scope, &args[0], "a list", &found);
                        None
                    }
                    None => None,
                };
                match name.text.as_str() {
                    "count" => {
                        let expr = list
                            .expr
                            .filter(|_| element.is_some())
                            .map(|of| Expr::ListCount(Box::new(of)));
                        Typed::of(Ty::Int, expr)
                    }
                    // Its rule, `inRange`, is proved at the call (SPEC.md
                    // §7.40.2).
                    "at" => {
                        let position = self.check(cx, scope, &args[1], &Ty::Int).expr;
                        let Some(element) = element else {
                            return Typed::failed();
                        };
                        let expr = list.expr.zip(position).map(|(of, position)| {
                            self.at(
                                name.span,
                                Expr::ListAt {
                                    element: element.erased(),
                                    of: Box::new(of),
                                    position: Box::new(position),
                                },
                            )
                        });
                        Typed::of(element, expr)
                    }
                    _ => {
                        let Some(element) = element else {
                            self.infer(cx, scope, &args[1], true);
                            return Typed::failed();
                        };
                        let item = self.check(cx, scope, &args[1], &element).expr;
                        let expr = list.expr.zip(item).map(|(of, item)| Expr::ListAppend {
                            element: element.erased(),
                            of: Box::new(of),
                            item: Box::new(item),
                        });
                        Typed::of(Ty::List(Box::new(element)), expr)
                    }
                }
            }
            ValueExprKind::Call { name, args, close }
                if matches!(name.text.as_str(), "length" | "trim" | "isInt" | "toInt")
                    && self.library.is_function(&name.text)
                    && !self.own(cx, scope, &name.text, args) =>
            {
                self.chose_provided(scope.path, name);
                // `length`, `trim`, `isInt` and `toInt` of the standard
                // library (SPEC.md §7.23.7, §7.23.8, §7.27.2).
                let result = match name.text.as_str() {
                    "length" | "toInt" => Ty::Int,
                    "trim" => Ty::String,
                    _ => Ty::Bool,
                };
                let [text] = args.as_slice() else {
                    self.report(
                        Diagnostic::new(
                            Code::ArgumentCount,
                            scope.path,
                            *close,
                            format!("`{}` takes 1 argument(s), found {}", name.text, args.len()),
                        )
                        .with_expected("1")
                        .with_found(args.len().to_string()),
                    );
                    for arg in args {
                        self.infer(cx, scope, arg, true);
                    }
                    return Typed {
                        ty: Some(result),
                        expr: None,
                    };
                };
                let typed = self.check(cx, scope, text, &Ty::String);
                let expr = typed.expr.map(|e| match name.text.as_str() {
                    "length" => Expr::Length(Box::new(e)),
                    "trim" => Expr::Trim(Box::new(e)),
                    "isInt" => Expr::IsInt(Box::new(e)),
                    // Its rule, `isNumber`, is proved at the call (SPEC.md
                    // §7.27.2).
                    _ => self.at(name.span, Expr::ToInt(Box::new(e))),
                });
                Typed::of(result, expr)
            }
            ValueExprKind::Call { name, args, close } => {
                if let Some(typed) = self.limit_call(cx, scope, name, args) {
                    self.chose(scope.path, name.span, &name.text, "");
                    return typed;
                }
                // One of several functions of this name: the types of the
                // arguments say which (SPEC.md §7.24.5).
                let mut key = name.text.as_str();
                if Self::is_overloaded(cx, key) {
                    let found = self.overload_of(cx, scope, key, args);
                    match found {
                        Some(found) => key = found,
                        None => {
                            let before = self.out.len();
                            let typed: Vec<Typed> = args
                                .iter()
                                .map(|a| self.infer(cx, scope, a, false))
                                .collect();
                            if self.out.len() == before {
                                let types: Vec<String> = typed
                                    .iter()
                                    .map(|t| match &t.ty {
                                        Some(ty) => format!("`{}`", ty_text(ty)),
                                        None => "an expression".to_string(),
                                    })
                                    .collect();
                                let found = match types.is_empty() {
                                    true => "no arguments".to_string(),
                                    false => types.join(" and "),
                                };
                                let several = self.fitting(cx, scope, key, args);
                                let message = match several.is_empty() {
                                    true => format!(
                                        "the program has no function `{}` for {found}",
                                        name.text
                                    ),
                                    false => format!(
                                        "more than one function `{}` fits {found}: {}",
                                        name.text,
                                        several.join(", ")
                                    ),
                                };
                                self.report(
                                    Diagnostic::new(
                                        Code::UnknownFunction,
                                        scope.path,
                                        name.span,
                                        message,
                                    )
                                    .with_expected(format!("a function `{}`", name.text))
                                    .with_found(found),
                                );
                            }
                            return Typed::failed();
                        }
                    }
                }
                if cx.signatures.contains_key(key) {
                    self.chose(scope.path, name.span, &name.text, key);
                }
                let Some(signature) = cx.signatures.get(key) else {
                    if self.commands.contains_key(&name.text) {
                        // A command is called only where SPEC.md §7.52.3 says.
                        let diagnostic = match self.effects {
                            None => Diagnostic::new(
                                Code::EffectInFunction,
                                scope.path,
                                name.span,
                                format!(
                                    "`{}` is a command, and functions are pure: call it from a command",
                                    name.text
                                ),
                            )
                            .with_expected("a command")
                            .with_found(format!("command {}", name.text)),
                            Some(_) => Diagnostic::new(
                                Code::UnknownFunction,
                                scope.path,
                                name.span,
                                format!(
                                    "`{}` is a command, not a function: call it as a statement of \
                                     its own, or as the whole value of a `let`, a `var` or an assignment",
                                    name.text
                                ),
                            )
                            .with_expected("a function")
                            .with_found(format!("command {}", name.text)),
                        };
                        self.report(diagnostic);
                        if let Some((caller, path)) = &self.calling {
                            self.command_calls.push((
                                caller.clone(),
                                name.text.clone(),
                                path.clone(),
                                name.span,
                            ));
                        }
                        for arg in args {
                            self.infer(cx, scope, arg, true);
                        }
                        return Typed::failed();
                    }
                    if !cx.broken.contains(name.text.as_str()) {
                        self.report(
                            Diagnostic::new(
                                Code::UnknownFunction,
                                scope.path,
                                name.span,
                                format!("the program has no function `{}`", name.text),
                            )
                            .with_expected("a function")
                            .with_found(name.text.clone())
                            .with_fix(suggestion(
                                name,
                                // An operator is not called by name.
                                cx.signatures.keys().copied().filter(|k| !k.contains('.')),
                            )),
                        );
                    }
                    for arg in args {
                        self.infer(cx, scope, arg, true);
                    }
                    return Typed::failed();
                };
                if args.len() != signature.params.len() {
                    self.report(
                        Diagnostic::new(
                            Code::ArgumentCount,
                            scope.path,
                            *close,
                            format!(
                                "`{}` takes {} argument(s), found {}",
                                name.text,
                                signature.params.len(),
                                args.len()
                            ),
                        )
                        .with_expected(signature.params.len().to_string())
                        .with_found(args.len().to_string()),
                    );
                    for arg in args {
                        self.infer(cx, scope, arg, true);
                    }
                    return Typed {
                        ty: signature.result.clone(),
                        expr: None,
                    };
                }
                if !signature.type_parameters.is_empty()
                    || signature
                        .params
                        .iter()
                        .any(|p| matches!(p, Some(Ty::Function { .. })))
                {
                    return self.call_with_type_parameters(cx, scope, name, key, args, signature);
                }
                let typed: Vec<Typed> = args
                    .iter()
                    .zip(&signature.params)
                    .map(|(arg, param)| match param {
                        Some(Ty::ValueRef(shape))
                            if self.is_shape(shape) && !self.limits.contains_key(shape) =>
                        {
                            self.fit(cx, scope, arg, shape)
                        }
                        _ => self.expr(cx, scope, arg, Self::expect_of(param)),
                    })
                    .collect();
                let exprs: Option<Vec<Expr>> = typed.into_iter().map(|t| t.expr).collect();
                Typed {
                    ty: signature.result.clone(),
                    expr: exprs.map(|args| {
                        self.at(
                            name.span,
                            Expr::Call {
                                function: signature.index,
                                args,
                            },
                        )
                    }),
                }
            }
            ValueExprKind::Record {
                name,
                args: Some(args),
                fields,
            } if self.generic_value(&name.text).is_none() => {
                self.identity_record(cx, scope, name, args, fields)
            }
            ValueExprKind::Record { name, args, fields }
                if let Some(generic) = self.generic_value(&name.text) =>
            {
                self.generic_record(cx, scope, name, args.as_deref(), fields, generic, None)
            }
            ValueExprKind::Record { name, fields, .. } => {
                let Some(declared) = self.declared.get(name.text.as_str()) else {
                    if !self.unknown_ok.contains(&name.text) {
                        let candidates: Vec<&str> = self
                            .declared
                            .iter()
                            .filter(|(_, d)| d.kind == DeclKind::Value)
                            .map(|(n, _)| *n)
                            .collect();
                        self.report(
                            Diagnostic::new(
                                Code::UnknownType,
                                scope.path,
                                name.span,
                                format!("unknown type `{}`", name.text),
                            )
                            .with_expected("a value")
                            .with_found(name.text.clone())
                            .with_fix(suggestion(name, candidates)),
                        );
                    }
                    for (_, value) in fields {
                        self.infer(cx, scope, value, true);
                    }
                    return Typed::failed();
                };
                let decl = declared.decl;
                if decl.refines.is_some() {
                    return self.refined_record(cx, scope, e, name, fields, quiet);
                }
                if !decl.cases.is_empty() {
                    let cases: Vec<&str> =
                        decl.cases.iter().map(|c| c.name.text.as_str()).collect();
                    self.report(
                        Diagnostic::new(
                            Code::TypeMismatch,
                            scope.path,
                            name.span,
                            format!(
                                "`{}` is a choice; give one of its cases: {}",
                                name.text,
                                cases
                                    .iter()
                                    .map(|c| format!("`{c}`"))
                                    .collect::<Vec<_>>()
                                    .join(", ")
                            ),
                        )
                        .with_expected(cases.join(", "))
                        .with_found(name.text.clone()),
                    );
                    for (_, value) in fields {
                        self.infer(cx, scope, value, true);
                    }
                    return Typed::failed();
                }
                // An entity is made by a constructor (SPEC.md §7.25.1).
                if declared.kind == DeclKind::Entity {
                    let candidates = self.constructors_of(&name.text);
                    let example = candidates.first().map(String::as_str).unwrap_or("create");
                    self.report(
                        Diagnostic::new(
                            Code::EntityLiteral,
                            scope.path,
                            name.span,
                            format!(
                                "an entity is made by one of its constructors, as in \
                                 `{}.{example}(...)`{}",
                                name.text,
                                if candidates.is_empty() {
                                    format!(
                                        "; declare one in `{}.{example}.constructor.entia`",
                                        name.text
                                    )
                                } else {
                                    String::new()
                                }
                            ),
                        )
                        .with_expected(format!("a constructor of `{}`", name.text))
                        .with_found(format!("`{} {{ }}`", name.text)),
                    );
                    for (_, value) in fields {
                        self.infer(cx, scope, value, true);
                    }
                    return Typed::failed();
                }
                if declared.kind != DeclKind::Value {
                    let kind = match declared.kind {
                        DeclKind::Aggregate => "an aggregate",
                        DeclKind::Shape if self.limits.contains_key(&name.text) => {
                            "a type parameter"
                        }
                        DeclKind::Shape => "a shape",
                        _ => "an entity",
                    };
                    self.report(
                        Diagnostic::new(
                            Code::TypeMismatch,
                            scope.path,
                            name.span,
                            format!(
                                "`{}` is {kind}; only a value is written `Name {{ ... }}` in an \
                                 expression",
                                name.text
                            ),
                        )
                        .with_expected("a value")
                        .with_found(name.text.clone()),
                    );
                    for (_, value) in fields {
                        self.infer(cx, scope, value, true);
                    }
                    return Typed::failed();
                }
                self.plain_record(cx, scope, name.span, &name.text, decl, fields)
            }
            ValueExprKind::With { base, fields } => {
                let typed = self.infer(cx, scope, base, quiet);
                // A shape is read-only: there is no copy of it (SPEC.md §7.18.4).
                let value = match &typed.ty {
                    Some(Ty::ValueRef(shape)) if self.is_shape(shape) => {
                        let found = match self.limits.contains_key(shape) {
                            true => format!(
                                "`{shape}`, a type parameter: nothing is known of its fields"
                            ),
                            false => format!("the shape `{shape}`"),
                        };
                        self.type_mismatch(scope, base, "a value", &found);
                        None
                    }
                    _ => self.value_of(scope, base, &typed),
                };
                let Some((name, decl)) = value else {
                    for (_, value) in fields {
                        self.infer(cx, scope, value, true);
                    }
                    return Typed::failed();
                };
                let given = self.field_values(cx, scope, &name, decl, fields);
                let exprs: Option<Vec<(usize, Expr)>> = given
                    .into_iter()
                    .map(|(index, value)| Some((index, value?)))
                    .collect();
                let value = self.value_index(&name);
                let mut expr = match (typed.expr, exprs) {
                    (Some(base), Some(fields)) => Some(self.at(
                        e.span,
                        Expr::With {
                            base: Box::new(base),
                            value,
                            fields,
                        },
                    )),
                    _ => None,
                };
                // A copy of a refinement is that refinement again, proved
                // for the copy (SPEC.md §7.23.3).
                let ty = typed.ty.unwrap_or(Ty::ValueRef(name.clone()));
                let steps = self
                    .narrowing(&Ty::ValueRef(name), &ty)
                    .expect("a refinement narrows its base");
                if let Some(of) = expr {
                    expr = Some(self.refine(e.span, of, steps));
                }
                Typed::of(ty, expr)
            }
            ValueExprKind::Field { of, field } => {
                let typed = self.infer(cx, scope, of, quiet);
                // `id.value`: the value an identity holds (SPEC.md §7.14.9).
                if let Some(ty) = &typed.ty
                    && let Some(base) = identity_base(ty)
                {
                    if field.text == IDENTITY_VALUE {
                        // An identity is its base in the run form.
                        return Typed {
                            ty: Some(base),
                            expr: typed.expr,
                        };
                    }
                    let found = typed.ty.as_ref().map(ty_text).unwrap_or_default();
                    self.report(
                        Diagnostic::new(
                            Code::UnknownField,
                            scope.path,
                            field.span,
                            format!("`{found}` has no field `{}`; it has `value`", field.text),
                        )
                        .with_expected("value")
                        .with_found(field.text.clone()),
                    );
                    return Typed::failed();
                }
                // A field of an aggregate (SPEC.md §7.28.2).
                if let Some(Ty::Aggregate(aggregate) | Ty::Unidentified(aggregate)) =
                    typed.ty.clone()
                {
                    return self.aggregate_field(scope, typed, &aggregate, of, field);
                }
                // A field of an entity (SPEC.md §7.45.8).
                if let Some(Ty::EntityRef(entity)) = typed.ty.clone() {
                    return self.entity_field(scope, typed, &entity, field);
                }
                let Some((name, decl)) = self.value_of(scope, of, &typed) else {
                    return Typed::failed();
                };
                let Some(index) = decl.fields.iter().position(|f| f.name.text == field.text) else {
                    if !decl.has_broken_members {
                        self.report(
                            Diagnostic::new(
                                Code::UnknownField,
                                scope.path,
                                field.span,
                                format!("`{name}` has no field `{}`", field.text),
                            )
                            .with_expected(format!("a field of `{name}`"))
                            .with_found(field.text.clone())
                            .with_fix(suggestion(
                                field,
                                decl.fields.iter().map(|f| f.name.text.as_str()),
                            )),
                        );
                    }
                    return Typed::failed();
                };
                let value = self.value_index(&name);
                Typed {
                    ty: self.resolve(&decl.fields[index].ty),
                    expr: typed.expr.map(|of| Expr::Field {
                        of: Box::new(of),
                        value,
                        field: index,
                    }),
                }
            }
            ValueExprKind::Unary {
                op: UnaryOp::Not,
                of,
                op_span,
            } => {
                let of = self.check(cx, scope, of, &Ty::Bool);
                self.chose_standard(scope.path, *op_span, "not", &[Ty::Bool]);
                if self.library.intrinsic("not", &[Ty::Bool]) != Some(Intrinsic::Not) {
                    self.not_in_standard(scope, *op_span, "not", &[&Ty::Bool]);
                    return Typed::of(Ty::Bool, None);
                }
                Typed::of(Ty::Bool, of.expr.map(|of| Expr::Not(Box::new(of))))
            }
            ValueExprKind::Unary {
                op: UnaryOp::Neg,
                of,
                op_span,
            } => {
                let typed = self.infer(cx, scope, of, quiet);
                if let Some(ty) = typed.ty.as_ref().map(Ty::plain) {
                    let ty = ty.clone();
                    self.chose_standard(scope.path, *op_span, "-", &[ty]);
                }
                let neg = |ty: &Ty| match self.library.intrinsic("-", std::slice::from_ref(ty)) {
                    Some(Intrinsic::Neg { dec }) => Some(dec),
                    _ => None,
                };
                match typed.ty.as_ref().map(Ty::plain) {
                    Some(ty) if let Some(dec) = neg(ty) => Typed::of(
                        ty.clone(),
                        typed.expr.map(|of| Expr::Neg {
                            dec,
                            of: Box::new(of),
                        }),
                    ),
                    Some(other) => {
                        let found = format!("`{}`", ty_text(other));
                        let expected = self.operand_text("-", 1);
                        self.type_mismatch(scope, of, &expected, &found);
                        Typed::failed()
                    }
                    None => Typed::failed(),
                }
            }
            ValueExprKind::Binary {
                op: op @ (BinaryOp::And | BinaryOp::Or | BinaryOp::Implies),
                left,
                right,
                op_span,
            } => {
                let left = self.check(cx, scope, left, &Ty::Bool);
                let right = self.check(cx, scope, right, &Ty::Bool);
                self.chose_standard(scope.path, *op_span, op.text(), &[Ty::Bool, Ty::Bool]);
                let intrinsic = self.library.intrinsic(op.text(), &[Ty::Bool, Ty::Bool]);
                let expr = match (intrinsic, left.expr, right.expr) {
                    (None, ..) => {
                        self.not_in_standard(scope, *op_span, op.text(), &[&Ty::Bool, &Ty::Bool]);
                        None
                    }
                    (Some(intrinsic), Some(left), Some(right)) => {
                        let (left, right) = (Box::new(left), Box::new(right));
                        match intrinsic {
                            Intrinsic::And => Some(Expr::And(left, right)),
                            Intrinsic::Or => Some(Expr::Or(left, right)),
                            Intrinsic::Implies => Some(Expr::Implies(left, right)),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                Typed::of(Ty::Bool, expr)
            }
            ValueExprKind::Binary {
                op: op @ (BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul),
                left: left_expr,
                right: right_expr,
                op_span,
            } => {
                let (left, right) = self.operands(cx, scope, left_expr, right_expr, quiet);
                let ty = left.ty.clone().or(right.ty.clone()).map(|t| t.erased());
                if let Some(ty) = &ty {
                    self.chose_standard(scope.path, *op_span, op.text(), &[ty.clone(), ty.clone()]);
                }
                let intrinsic = ty
                    .as_ref()
                    .and_then(|ty| self.library.intrinsic(op.text(), &[ty.clone(), ty.clone()]));
                match (ty, intrinsic) {
                    (Some(ty), Some(Intrinsic::Arith { op, dec })) => {
                        Typed::of(ty, arith(op, dec, left.expr, right.expr))
                    }
                    (Some(other), _) => {
                        let found = format!("`{}`", ty_text(&other));
                        let at = if left.ty.is_some() {
                            left_expr
                        } else {
                            right_expr
                        };
                        let expected = self.operand_text(op.text(), 2);
                        self.type_mismatch(scope, at, &expected, &found);
                        Typed::failed()
                    }
                    (None, _) => Typed::failed(),
                }
            }
            ValueExprKind::Binary {
                op:
                    op @ (BinaryOp::Less
                    | BinaryOp::LessEqual
                    | BinaryOp::Greater
                    | BinaryOp::GreaterEqual),
                op_span,
                left: left_expr,
                right: right_expr,
            } => {
                let (left, right) = self.operands(cx, scope, left_expr, right_expr, quiet);
                let ty = left.ty.clone().or(right.ty.clone()).map(|t| t.erased());
                if let Some(ty) = &ty {
                    self.chose_standard(scope.path, *op_span, op.text(), &[ty.clone(), ty.clone()]);
                }
                let intrinsic = ty
                    .as_ref()
                    .and_then(|ty| self.library.intrinsic(op.text(), &[ty.clone(), ty.clone()]));
                if let Some(Intrinsic::Order { op, dec }) = intrinsic {
                    let expr = match (left.expr, right.expr) {
                        (Some(left), Some(right)) => Some(Expr::Order {
                            op,
                            dec,
                            left: Box::new(left),
                            right: Box::new(right),
                        }),
                        _ => None,
                    };
                    return Typed::of(Ty::Bool, expr);
                }
                match ty {
                    Some(Ty::String | Ty::Date | Ty::Instant) => {
                        self.report(
                            Diagnostic::new(
                                Code::NotYetSupported,
                                scope.path,
                                *op_span,
                                format!(
                                    "`{}` on text, dates and instants is not supported yet",
                                    op.text()
                                ),
                            )
                            .with_found("ordering"),
                        );
                        Typed::of(Ty::Bool, None)
                    }
                    Some(other) => {
                        let found = format!("`{}`", ty_text(&other));
                        let at = if left.ty.is_some() {
                            left_expr
                        } else {
                            right_expr
                        };
                        let expected = self.operand_text(op.text(), 2);
                        self.type_mismatch(scope, at, &expected, &found);
                        Typed::of(Ty::Bool, None)
                    }
                    None => Typed::of(Ty::Bool, None),
                }
            }
            ValueExprKind::Binary {
                op: op @ (BinaryOp::Equal | BinaryOp::NotEqual),
                left,
                right,
                op_span,
            } => {
                let (left_expr, right_expr) = (left, right);
                if let Some(typed) =
                    self.compared_functions(cx, scope, *op, left_expr, right_expr, *op_span, quiet)
                {
                    return typed;
                }
                let (left, right) = self.operands(cx, scope, left, right, quiet);
                // Shapes are not compared: compare their fields (SPEC.md §7.18.4).
                if let Some(ty) = left.ty.as_ref().or(right.ty.as_ref())
                    && let Some(why) = self.not_compared(ty)
                {
                    let found = format!("`{}`; {why}", ty_text(ty));
                    let at = if left.ty.is_some() {
                        left_expr
                    } else {
                        right_expr
                    };
                    self.type_mismatch(scope, at, "something that can be compared", &found);
                    return Typed::of(Ty::Bool, None);
                }
                // `/=` is written in Entia, and was applied before; a
                // standard library without it has no `/=`.
                let ty = left.ty.or(right.ty).map(|t| t.erased());
                if let Some(ty) = &ty {
                    self.chose_standard(scope.path, *op_span, op.text(), &[ty.clone(), ty.clone()]);
                }
                if let Some(ty) = &ty
                    && self.library.intrinsic(op.text(), &[ty.clone(), ty.clone()])
                        != Some(Intrinsic::Equal)
                {
                    self.not_in_standard(scope, *op_span, op.text(), &[ty, ty]);
                    return Typed::of(Ty::Bool, None);
                }
                let expr = match (ty, left.expr, right.expr) {
                    (Some(ty), Some(left), Some(right)) => Some(Expr::Equal {
                        ty,
                        left: Box::new(left),
                        right: Box::new(right),
                    }),
                    _ => None,
                };
                Typed::of(Ty::Bool, expr)
            }
        }
    }

    /// `Identity<OrderLine> { value := code }` (SPEC.md §7.14.9): an
    /// identity made from a value of its base. No other type is written
    /// with type arguments in an expression.
    fn identity_record(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &Name,
        args: &[entia_syntax::ast::TypeRef],
        fields: &[(Name, ValueExpr)],
    ) -> Typed {
        let written = entia_syntax::ast::TypeRef {
            name: name.clone(),
            args: Some(args.to_vec()),
        };
        let Some(ty) = self
            .resolve(&written)
            .filter(|t| identity_base(t).is_some())
        else {
            self.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    scope.path,
                    name.span,
                    format!(
                        "`{}` is not written `Name<...> {{ ... }}`; only an identity is: \
                         `Identity<Order> {{ value := ... }}`",
                        crate::actions::type_text(&written)
                    ),
                )
                .with_expected("`Identity<Order> { value := ... }`")
                .with_found(crate::actions::type_text(&written)),
            );
            for (_, value) in fields {
                self.infer(cx, scope, value, true);
            }
            return Typed::failed();
        };
        let base = identity_base(&ty).expect("an identity");
        let mut made: Option<Option<Expr>> = None;
        for (field, value) in fields {
            if field.text != IDENTITY_VALUE {
                self.report(
                    Diagnostic::new(
                        Code::UnknownField,
                        scope.path,
                        field.span,
                        format!(
                            "`{}` has no field `{}`; it has `value`",
                            ty_text(&ty),
                            field.text
                        ),
                    )
                    .with_expected("value")
                    .with_found(field.text.clone()),
                );
                self.infer(cx, scope, value, true);
                continue;
            }
            if made.is_some() {
                self.report(
                    Diagnostic::new(
                        Code::ConflictingChange,
                        scope.path,
                        field.span,
                        "`value` is given twice".to_string(),
                    )
                    .with_found(field.text.clone()),
                );
                self.infer(cx, scope, value, true);
                continue;
            }
            made = Some(self.check(cx, scope, value, &base).expr);
        }
        match made {
            Some(expr) => Typed { ty: Some(ty), expr },
            None => {
                self.report(
                    Diagnostic::new(
                        Code::MissingField,
                        scope.path,
                        name.span,
                        format!(
                            "`{} {{ }}` must give its field; missing: value",
                            ty_text(&ty)
                        ),
                    )
                    .with_expected("value"),
                );
                Typed::of(ty, None)
            }
        }
    }

    /// `Name { }` where `Name` is a refinement (SPEC.md §7.23.3): for a
    /// refinement of a value, that value built and proved to meet the
    /// refinement; a refinement of a built-in type is not built this way.
    fn refined_record(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        name: &Name,
        fields: &[(Name, ValueExpr)],
        quiet: bool,
    ) -> Typed {
        let target = self.resolve(&entia_syntax::ast::TypeRef {
            name: name.clone(),
            args: None,
        });
        let base = target.as_ref().map(|t| t.plain().clone());
        let Some(Ty::ValueRef(base)) = base else {
            if let Some(base) = base {
                let base = ty_text(&base);
                self.report(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        scope.path,
                        name.span,
                        format!(
                            "`{}` refines `{base}` and is not written `Name {{ ... }}`; write \
                             the `{base}` itself where a `{}` is expected",
                            name.text, name.text
                        ),
                    )
                    .with_expected("a value with fields")
                    .with_found(name.text.clone()),
                );
            }
            for (_, value) in fields {
                self.infer(cx, scope, value, true);
            }
            return Typed::failed();
        };
        let inner = ValueExpr {
            kind: ValueExprKind::Record {
                name: Name {
                    text: base.clone(),
                    span: name.span,
                },
                args: None,
                fields: fields.to_vec(),
            },
            span: e.span,
        };
        let typed = self.infer(cx, scope, &inner, quiet);
        let target = target.expect("a refinement of a value resolves");
        let steps = self
            .narrowing(&Ty::ValueRef(base), &target)
            .expect("a refinement narrows its base");
        let expr = typed.expr.map(|of| self.refine(name.span, of, steps));
        Typed {
            ty: typed.ty.map(|_| target),
            expr,
        }
    }

    /// The value type of an expression that must be a value (before
    /// `.field` or `with`).
    fn value_of(
        &mut self,
        scope: &Scope<'_>,
        e: &ValueExpr,
        typed: &Typed,
    ) -> Option<(String, &'a entia_syntax::ast::Decl)> {
        // A refinement of a value has its base's fields (SPEC.md §7.23.3).
        match typed.ty.as_ref()?.plain() {
            Ty::ValueRef(name) => {
                let decl = self.declared.get(name.as_str())?.decl;
                Some((name.clone(), decl))
            }
            other => {
                let found = format!("`{}`", ty_text(other));
                self.type_mismatch(scope, e, "a value", &found);
                None
            }
        }
    }

    /// `Name { field := ... }` of a value with fields: `name` as the
    /// literal says it, `value` the value it makes (SPEC.md §7.17.3).
    fn plain_record(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        span: Span,
        value: &str,
        decl: &'a entia_syntax::ast::Decl,
        fields: &[(Name, ValueExpr)],
    ) -> Typed {
        let given = self.field_values(cx, scope, value, decl, fields);
        let missing: Vec<&str> = decl
            .fields
            .iter()
            .enumerate()
            .filter(|(i, _)| !given.iter().any(|(k, _)| k == i))
            .map(|(_, f)| f.name.text.as_str())
            .collect();
        let ty = Ty::ValueRef(value.to_string());
        if !missing.is_empty() {
            if !decl.has_broken_members {
                self.report(
                    Diagnostic::new(
                        Code::MissingField,
                        scope.path,
                        span,
                        format!(
                            "`{} {{ }}` must give every field; missing: {}",
                            value,
                            missing.join(", ")
                        ),
                    )
                    .with_expected(missing.join(", ")),
                );
            }
            return Typed::of(ty, None);
        }
        let mut ordered: Vec<Option<Expr>> = vec![None; decl.fields.len()];
        for (index, expr) in given {
            ordered[index] = expr;
        }
        let exprs: Option<Vec<Expr>> = ordered.into_iter().collect();
        let value = self.value_index(value);
        Typed::of(
            ty,
            exprs.map(|fields| self.at(span, Expr::Record { value, fields })),
        )
    }

    /// The fields of a `Name { }` or a `with { }`: each a field of the
    /// value, named once. Returns the field indices with their values, in
    /// the order written.
    fn field_values(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &str,
        decl: &'a entia_syntax::ast::Decl,
        fields: &[(Name, ValueExpr)],
    ) -> Vec<(usize, Option<Expr>)> {
        let mut seen: HashMap<&str, Span> = HashMap::new();
        let mut out = Vec::new();
        for (field, value) in fields {
            if let Some(first) = seen.get(field.text.as_str()) {
                self.report(
                    Diagnostic::new(
                        Code::ConflictingChange,
                        scope.path,
                        field.span,
                        format!("the field `{}` is given twice", field.text),
                    )
                    .with_found(field.text.clone())
                    .with_related(scope.path, *first, "first given here"),
                );
                self.infer(cx, scope, value, true);
                continue;
            }
            seen.insert(&field.text, field.span);
            match decl.fields.iter().position(|f| f.name.text == field.text) {
                Some(index) => {
                    let expected = self.resolve(&decl.fields[index].ty);
                    // A field that keeps a function (SPEC.md §7.50.2).
                    if let Some(kept @ Ty::Function { .. }) = &expected {
                        let typed = self.kept_value(cx, scope, field, value, kept);
                        out.push((index, typed.expr));
                        continue;
                    }
                    let typed = self.expr(cx, scope, value, Self::expect_of(&expected));
                    out.push((index, typed.expr));
                }
                None => {
                    if !decl.has_broken_members {
                        self.report(
                            Diagnostic::new(
                                Code::UnknownField,
                                scope.path,
                                field.span,
                                format!("`{name}` has no field `{}`", field.text),
                            )
                            .with_expected(format!("a field of `{name}`"))
                            .with_found(field.text.clone())
                            .with_fix(suggestion(
                                field,
                                decl.fields.iter().map(|f| f.name.text.as_str()),
                            )),
                        );
                    }
                    self.infer(cx, scope, value, true);
                }
            }
        }
        out
    }
}

/// The value of the standard library a text with names inside is
/// (SPEC.md §7.31.7).
const STRUCTURED_STRING: &str = "StructuredString";

/// The value of the standard library that holds a name inside a text and
/// its value (SPEC.md §7.31.7).
const PLACEHOLDER: &str = "StructuredStringPlaceholder";

/// The choice of the standard library that holds the value of a name
/// inside a text (SPEC.md §7.31.7).
const TEXT_VALUE: &str = "Primitive";

/// One step from a combination to one of its sides (SPEC.md §7.31.4).
enum Take {
    /// A side with fields: those fields of the combination, as that value.
    Shape { shape: usize, fields: Vec<usize> },
    /// The side without fields: the combination's field `value`.
    Field { value: usize, field: usize },
}

/// `of` with each side taken in turn.
fn take_sides(of: Expr, takes: Vec<Take>) -> Expr {
    takes.into_iter().fold(of, |of, take| match take {
        Take::Shape { shape, fields } => Expr::Shape {
            of: Box::new(of),
            shape,
            fields,
        },
        Take::Field { value, field } => Expr::Field {
            of: Box::new(of),
            value,
            field,
        },
    })
}

struct Cx<'c, 'a> {
    signatures: &'c HashMap<&'a str, Signature>,
    /// The functions by the name a call uses (SPEC.md §7.24.5).
    overloads: &'c HashMap<&'a str, Vec<&'a str>>,
    /// The functions that state `requires`.
    requires: &'c HashSet<&'a str>,
    broken: &'c HashSet<&'c str>,
    /// The operators of the program (SPEC.md §7.20).
    operators: &'c [Operator<'a>],
}

fn mentions_entity(ty: &Ty) -> bool {
    match ty {
        Ty::EntityRef(_) => true,
        Ty::List(inner) | Ty::Option(inner) => mentions_entity(inner),
        _ => false,
    }
}

fn arith(op: ArithOp, dec: bool, left: Option<Expr>, right: Option<Expr>) -> Option<Expr> {
    Some(Expr::Arith {
        op,
        dec,
        left: Box::new(left?),
        right: Box::new(right?),
    })
}

/// Whether `e` reads only what no statement can change: a parameter, a
/// `let` that is not a `var`, or fields of those.
fn unchanging(e: &Expr, vars: &HashSet<usize>) -> bool {
    match e {
        Expr::Param(_) => true,
        Expr::Let(slot) => !vars.contains(slot),
        Expr::Field { of, .. } | Expr::At { of, .. } => unchanging(of, vars),
        _ => false,
    }
}
