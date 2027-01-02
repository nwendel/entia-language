//! Functions and their expressions (SPEC.md §7.17): names, types, and the
//! typed form the run form carries (SPEC.md §11.3). One pass does both, so
//! that what is checked is what is compiled.

use crate::core::Ty;
use crate::dates::{is_date, is_instant, one_way};
use crate::run::{
    ArithOp, Expr, FnStmt as Stmt, Function as RunFunction, LoopInvariant, Looped, Near, Places,
    Requires as RunRequires, Role, Written, is_one_word,
};
use crate::standard::Intrinsic;
use crate::steps;
use crate::texts::STRUCTURED_STRING;
use crate::{Checker, File, file_stem, strongly_connected, suggestion};
use entia_diagnostics::{Code, Diagnostic, Edit, Fix, Span, unmarked, written};
use entia_syntax::ast::{
    ActionKind, BinaryOp, Command, CommandBody, DeclKind, Function, InText, Name, OWN,
    OperationKind, Statement, TypeRef, UnaryOp, ValueExpr, ValueExprKind, called_name,
    constant_function_name, constant_text, is_constant_name, operator_word,
};
use std::collections::{HashMap, HashSet};

mod agree;
mod bodies;
mod constants;
mod failures;
mod few;
mod fitting;
mod generic_values;
mod holding;
mod kept;
mod known;
mod limits;
mod meant;
pub(crate) use fitting::{CalledAs, Fitted};
use fitting::{Search, Way};
pub(crate) use holding::Holds;
pub(crate) use kept::{KeptCase, KeptRun, KeptType};
pub(crate) use tested::Tested;
pub(crate) use written::NamedFunction;
mod seen;
pub(crate) use seen::Seen;
mod shapes;
mod stores;
mod tested;
mod unmade;
mod written;

pub(crate) use known::Known;
use limits::{Limited, Owner};
use meant::Meant;

/// What is known of a function from its header.
struct Signature {
    /// Its index among the program's functions, in path order.
    index: usize,
    params: Vec<Option<Ty>>,
    result: Option<Ty>,
    /// Its type parameters (SPEC.md §7.22): in `params` and `result` each
    /// is the value type of its name.
    type_parameters: Vec<Limited>,
    /// Those of them that the header puts in a value (SPEC.md §7.49.3).
    held_in_values: HashSet<String>,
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
    /// A constructor (SPEC.md §7.25.1), by its place among them.
    constructor: Option<usize>,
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

/// What the parameters that take a function were given, as the proofs read it
/// ([`crate::run::Refined::given`]).
fn given_to(functions: &[FunctionParameter<'_>]) -> Vec<(usize, Vec<usize>)> {
    (functions.iter())
        .filter_map(|f| f.given.as_ref())
        .map(|(given, places)| (given.function, places.clone()))
        .collect()
}

/// The parameters of a function in a scope and in the run form.
pub(super) struct Parameters<'s> {
    params: Vec<(&'s str, Option<Ty>)>,
    /// The names in the run form, of as many.
    names: Vec<String>,
    functions: Vec<FunctionParameter<'s>>,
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
        type_parameters: &[Limited],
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
            // `Identity<Item>` says what `Item` is, and so does
            // `Unidentified<Item>` (SPEC.md §7.22.4). In the use that stands for
            // every type each of them is a `String` (§7.22.6).
            (Ty::Identity { entity: name, .. } | Ty::Unidentified(name), Ty::String)
                if self.for_every =>
            {
                self.bind(&Ty::ValueRef(name.clone()), found, type_parameters, bound)
            }
            (Ty::Identity { entity: name, .. }, Ty::Identity { entity: of, .. })
            | (Ty::Unidentified(name), Ty::Unidentified(of)) => {
                let of = match self.declared.get(of.as_str()).map(|d| d.kind) {
                    Some(DeclKind::Entity) => Ty::EntityRef(of.clone()),
                    Some(DeclKind::Aggregate) => Ty::Aggregate(of.clone()),
                    _ => Ty::ValueRef(of.clone()),
                };
                self.bind(&Ty::ValueRef(name.clone()), &of, type_parameters, bound)
            }
            // A value fits an option of it (SPEC.md §7.17.5).
            (Ty::Option(pattern), _) => self.bind(pattern, found, type_parameters, bound),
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

    /// As `bind` for what is given: where a type parameter stands for another
    /// type already, a function is given that can be read as what is then asked
    /// (SPEC.md §7.63.5).
    fn bind_given(
        &self,
        pattern: &Ty,
        found: &Ty,
        parameters: &[Limited],
        bound: &mut HashMap<String, Ty>,
    ) -> bool {
        let mut each = |pattern: &Ty, found: &Ty, gives: bool| {
            let mut with = bound.clone();
            if self.bind(pattern, found, parameters, &mut with).is_ok() {
                *bound = with;
                return true;
            }
            let asked = self.stands_for(pattern, bound);
            self.all_bound(pattern, parameters, bound)
                && match gives {
                    true => self.fits_as_held(found, &asked),
                    false => self.fits_as_held(&asked, found),
                }
        };
        match (pattern, found) {
            (
                Ty::Function { params, result },
                Ty::Function {
                    params: own,
                    result: given,
                },
            ) => {
                (params.iter().zip(own)).all(|(pattern, own)| each(pattern, own, false))
                    && each(result, given, true)
            }
            _ => each(pattern, found, true),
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
            // One that is beyond the limit is told at the call.
            Ty::Identity { entity, .. } => (bound.get(entity))
                .and_then(|of| self.identity_of(of))
                .unwrap_or_else(|| ty.clone()),
            Ty::Unidentified(name) => match bound.get(name) {
                Some(Ty::Aggregate(of) | Ty::ValueRef(of)) => Ty::Unidentified(of.clone()),
                Some(Ty::String) if self.for_every => Ty::String,
                _ => ty.clone(),
            },
            _ => ty.clone(),
        }
    }

    /// Whether every type parameter in `pattern` has what it stands for.
    fn all_bound(
        &self,
        pattern: &Ty,
        type_parameters: &[Limited],
        bound: &HashMap<String, Ty>,
    ) -> bool {
        match pattern {
            Ty::ValueRef(name) | Ty::Identity { entity: name, .. } | Ty::Unidentified(name)
                if type_parameters.iter().any(|(n, _)| n == name) =>
            {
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

/// `Identity<Item>` of a type parameter: what it holds has a type of its own.
fn unknown_identity(of: &str) -> Ty {
    Ty::Identity {
        entity: of.to_string(),
        base: Box::new(Ty::ValueRef(format!("{IDENTITY_VALUE} of {of}"))),
    }
}

/// Whether the function is a constant (SPEC.md §7.42.6).
pub(crate) fn is_constant(function: &Function) -> bool {
    function.operator.is_none() && is_constant_name(&function.name.text)
}

/// What a name that begins with a lower case letter is declared as: a program
/// has one of the three (SPEC.md §7.17.1, §7.42.4).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Named {
    Function,
    Constant,
    Command,
}

/// The names an expression reads and the functions it calls, by name, in
/// the order they are written; the names of its own lambdas included.
pub(crate) fn names_read<'e>(e: &'e ValueExpr, out: &mut Vec<&'e str>) {
    match &e.kind {
        ValueExprKind::Name(name) => out.push(name),
        ValueExprKind::Call { name, .. } => out.push(&name.text),
        _ => {}
    }
    e.parts().into_iter().for_each(|e| names_read(e, out));
}

fn type_names<'t>(ty: &'t TypeRef, out: &mut Vec<&'t str>) {
    out.push(&ty.name.text);
    for arg in ty.args.iter().flatten() {
        type_names(arg, out);
    }
}

/// What a use of an operator means (SPEC.md §7.20.4).
pub(crate) enum OperatorUse<'a> {
    /// What the standard library says of it.
    Standard,
    /// A call of this operator of the program, by its name among the
    /// signatures.
    Own(&'a str),
    /// The program has the operator, but none for these operands, or these
    /// that fit them equally well.
    Missing(Vec<&'a str>),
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
    typed_inside(e, &mut |e| called(e, out));
}

fn called(e: &Expr, out: &mut Vec<usize>) {
    if let Expr::Call { function, .. } = e {
        out.push(*function);
    }
}

pub(crate) fn typed_block_calls(block: &[Stmt], out: &mut Vec<usize>) {
    typed_each(block, &mut |e| called(e, out));
}

fn typed_inside<'e>(e: &'e Expr, out: &mut dyn FnMut(&'e Expr)) {
    out(e);
    e.children().into_iter().for_each(|e| typed_inside(e, out));
}

/// Every expression of a typed body, each before those inside it.
pub(crate) fn typed_each<'e>(block: &'e [Stmt], out: &mut dyn FnMut(&'e Expr)) {
    for statement in block {
        match statement {
            Stmt::Let { value, .. } => typed_inside(value, out),
            Stmt::For {
                from,
                to,
                invariants,
                body,
                ..
            } => {
                typed_inside(from, out);
                typed_inside(to, out);
                invariants.iter().for_each(|i| typed_inside(&i.expr, out));
                typed_each(body, out);
            }
            Stmt::If {
                cond,
                then,
                otherwise,
            } => {
                typed_inside(cond, out);
                typed_each(then, out);
                typed_each(otherwise, out);
            }
            Stmt::Return(value) | Stmt::Write(value) | Stmt::Fail { value, .. } => {
                typed_inside(value, out)
            }
            Stmt::Try { body, .. } => typed_each(body, out),
            Stmt::Defer(call) => typed_each(std::slice::from_ref(call), out),
            Stmt::Ask { question, .. } => typed_inside(question, out),
            Stmt::Stop => {}
            Stmt::Check { cond: e, .. } => typed_inside(e, out),
            Stmt::Repeat { body } => typed_each(body, out),
            Stmt::Command { args, .. } => args.iter().for_each(|a| typed_inside(a, out)),
            Stmt::Make { value, .. } => typed_inside(value, out),
            Stmt::Act { args, .. } => args.iter().for_each(|a| typed_inside(a, out)),
            Stmt::Store { id, .. } => id.iter().for_each(|i| typed_inside(i, out)),
            Stmt::Identify { identity, .. } => typed_inside(identity, out),
            Stmt::Match { of, arms } => {
                typed_inside(of, out);
                arms.iter().for_each(|arm| typed_each(arm, out));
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
    /// What its body can do to a caller; `None` until it is checked, and
    /// when something is wrong in it.
    outcomes: Option<failures::Outcomes>,
}

/// What `is` says of `ty`, or of what it holds as an `Option`.
fn inside_options<T>(ty: &Ty, is: &dyn Fn(&Ty) -> Option<T>) -> Option<T> {
    is(ty).or_else(|| match ty {
        Ty::Option(inner) => inside_options(inner, is),
        _ => None,
    })
}

/// The type inside any nesting of `List` and `Option`: where a function
/// may read a whole entity or aggregate (SPEC.md §7.58.1).
pub(crate) fn whole_inside(ty: &TypeRef) -> &TypeRef {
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

    /// Its type is known. It may have no run form and nothing be wrong: what a
    /// generic function calls has one only in each use (SPEC.md §7.22.3).
    fn known(&self) -> bool {
        self.ty.is_some()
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
    /// What the tests around the expression told of the places it reads
    /// (SPEC.md §7.61.3).
    known: Known,
    /// The let slots that hold which case a `try` gave: the types of its
    /// cases and the slot each is in, what the call gives, then what it can
    /// fail with (SPEC.md §7.60.4).
    tried: HashMap<usize, Vec<(Ty, usize)>>,
    /// In the rules of an aggregate or an entity: its name. Its fields are
    /// read by their names alone, from parameter 0 (SPEC.md §7.12.11).
    fields: Option<&'s str>,
    /// There, and in the body of an action or a deletion, whose `self` it
    /// is: how it is read.
    acting: Option<bodies::Acting>,
    /// The parameters that take a function (SPEC.md §7.39.1); they are not
    /// among `params`.
    functions: Vec<FunctionParameter<'s>>,
}

/// What is known at a line, to go on from elsewhere.
#[derive(Clone)]
pub(crate) struct Here {
    acting: Option<bodies::Acting>,
    known: Known,
}

impl Scope<'_> {
    /// The parameter or let that `name` names here, with its type as
    /// declared. What `try` gave is the case it is known to be.
    fn named(&self, name: &str) -> Option<(Place, Option<Ty>)> {
        if let Some(k) = self.lets.iter().rposition(|(n, _)| *n == name) {
            if let Some(cases) = self.tried.get(&k)
                && let Some(one) = self.known.one(&Expr::Let(k))
            {
                let (ty, slot) = &cases[one];
                return Some((Place::Let(*slot), Some(ty.clone())));
            }
            return Some((Place::Let(k), self.lets[k].1.clone()));
        }
        let k = self.params.iter().position(|(n, _)| *n == name)?;
        Some((Place::Param(k), self.params[k].1.clone()))
    }

    /// Without what places were set to; `None` when that is the same.
    fn asked(&self) -> Option<Self> {
        Some(self.with(self.known.asked()?))
    }

    /// Here, with this known.
    fn with(&self, known: Known) -> Self {
        Scope {
            known,
            path: self.path,
            names: self.names,
            params: self.params.clone(),
            lets: self.lets.clone(),
            vars: self.vars.clone(),
            tried: self.tried.clone(),
            fields: self.fields,
            acting: self.acting.clone(),
            functions: self.functions.clone(),
        }
    }

    /// How a loop here is written whose name `name` is in `slot`.
    fn looped(&self, name: &Name, slot: usize) -> Looped {
        let mut names: Vec<String> = self.lets.iter().map(|(n, _)| (*n).to_string()).collect();
        names[slot].clone_from(&name.text);
        Looped {
            at: Some(name.span),
            names,
        }
    }

    fn here(&self) -> Here {
        Here {
            acting: self.acting.clone(),
            known: self.known.clone(),
        }
    }

    fn go_on(&mut self, here: Here) {
        self.acting = here.acting;
        self.known = here.known;
    }

    /// What is known after either of two ways here.
    fn or(&mut self, other: &Here) {
        if let (Some(acting), Some(other)) = (&mut self.acting, &other.acting) {
            acting.or(other);
        }
        self.known.or(&other.known);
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
        Some(Statement::Return(_) | Statement::Stop(_) | Statement::Fail { .. }) => true,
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
pub(crate) fn widens(found: &Ty, target: &Ty) -> bool {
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
/// with itself or a literal (SPEC.md §7.14.9), and a function type is its own
/// (§7.50.8); also inside a list or an option.
fn read_as(ty: &Ty) -> Ty {
    match ty {
        Ty::Identity { .. } | Ty::Function { .. } => ty.clone(),
        Ty::Refined { base, .. } => read_as(base),
        Ty::List(of) => Ty::List(Box::new(read_as(of))),
        Ty::Option(of) => Ty::Option(Box::new(read_as(of))),
        other => other.erased(),
    }
}

/// Whether a value of this type is one plain word and no identity: what a text
/// shows (SPEC.md §7.30.2) and an enumeration refines (§7.53.1).
pub(crate) fn is_own_word(ty: &Ty) -> bool {
    identity_base(ty).is_none() && is_one_word(ty)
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
        (_, Ty::Identity { .. }) if widens(found, &read_as(&identity_base(expected)?)) => {
            Some(format!(
                "; a `{}` never becomes an `{}`: make one with `{} {{ value := ... }}`, \
             or write a literal",
                ty_text(found),
                ty_text(expected),
                ty_text(expected),
            ))
        }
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
        } => flexible(left) && flexible(right) && is_number(left) && is_number(right),
        _ => false,
    }
}

/// A text or a whole number written out, also one below 0.
fn one_literal(e: &ValueExpr) -> bool {
    match &e.kind {
        ValueExprKind::Integer(_) | ValueExprKind::String(_) => true,
        ValueExprKind::Group(inner) => one_literal(inner),
        ValueExprKind::Unary {
            op: UnaryOp::Neg,
            of,
            ..
        } => matches!(of.ungrouped().kind, ValueExprKind::Integer(_)),
        _ => false,
    }
}

/// The literals that `e` itself may give, also as an item of a list or
/// after `else`, and the groups around them.
fn literals_given(e: &ValueExpr, out: &mut Vec<Span>) {
    if flexible(e) {
        out.push(e.span);
    }
    match &e.kind {
        ValueExprKind::Group(inner) => literals_given(inner, out),
        ValueExprKind::List(items) => items.iter().for_each(|i| literals_given(i, out)),
        ValueExprKind::Else { of, otherwise } => {
            literals_given(of, out);
            literals_given(otherwise, out);
        }
        _ => {}
    }
}

/// The name and the fields of `Open` or `Held { by := 3 }`.
fn state_written(e: &ValueExpr) -> Option<(Name, &[(Name, ValueExpr)])> {
    match &e.kind {
        ValueExprKind::Name(name) if name.starts_with(char::is_uppercase) => {
            let name = Name {
                text: name.clone(),
                span: e.span,
            };
            Some((name, &[]))
        }
        ValueExprKind::Record {
            name,
            args: None,
            fields,
            ..
        } => Some((name.clone(), fields)),
        _ => None,
    }
}

/// What a report adds to what it found, where each of `cases` takes it.
fn several_cases(cases: &[Ty]) -> String {
    let cases: Vec<String> = cases.iter().map(|c| format!("`{}`", ty_text(c))).collect();
    format!(
        ", which more than one case takes ({}); make it one of them first, in a `let` with \
         that type",
        cases.join(", ")
    )
}

/// The type a number or a string has where its place says nothing
/// (SPEC.md §7.17.5), also for arithmetic on only numbers.
fn natural(e: &ValueExpr) -> Option<Ty> {
    match &e.kind {
        ValueExprKind::Integer(_) => Some(Ty::Int),
        ValueExprKind::Decimal(_) => Some(Ty::Decimal),
        ValueExprKind::String(_) | ValueExprKind::Template { .. } => Some(Ty::String),
        ValueExprKind::Group(inner) => natural(inner),
        ValueExprKind::Unary {
            op: UnaryOp::Neg,
            of,
            ..
        } => natural(of),
        ValueExprKind::Binary {
            op: BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul,
            left,
            right,
            ..
        } if is_number(left) && is_number(right) => {
            // Of two numbers, the type that both can be read as.
            let (left, right) = (natural(left)?, natural(right)?);
            Some(if right == Ty::Decimal { right } else { left })
        }
        _ => None,
    }
}

/// A number written out, or arithmetic on only such.
fn is_number(e: &ValueExpr) -> bool {
    matches!(natural(e), Some(Ty::Int | Ty::Decimal))
}

fn describe(e: &ValueExpr) -> &'static str {
    match &e.ungrouped().kind {
        ValueExprKind::Integer(_) => "an integer",
        ValueExprKind::Decimal(_) => "a decimal",
        ValueExprKind::String(_) | ValueExprKind::Template { .. } => "a string",
        ValueExprKind::Bool(_) => "a `Bool`",
        ValueExprKind::None => "`none`",
        ValueExprKind::List(_) => "a list",
        _ => "an expression",
    }
}

/// The functions called in an expression, by name.
/// The lengths and copies `Checker::save` keeps.
struct Saved {
    added: Added,
    unusable: HashSet<String>,
    choices: crate::Choices,
}

/// The lengths `Checker::save` keeps of what is only added to.
struct Added {
    out: usize,
    instances: usize,
    lambdas: usize,
    kept_types: usize,
    kept_cases: usize,
    named_functions: usize,
    named_at: usize,
    called_as: usize,
    fitted: usize,
    holding: usize,
    tested: usize,
    agreements: usize,
    invariants: usize,
    given_as_limit: usize,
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

/// The names of the functions `e` calls. What a field holds is called
/// through the function of its type (SPEC.md §7.50.6), and counted where it
/// is made; what a lambda calls, the function it is written in calls
/// (§7.39.7).
fn calls(e: &ValueExpr, out: &mut Vec<String>) {
    match &e.kind {
        ValueExprKind::Call { name, .. } => out.push(name.text.clone()),
        // A constant is a call of the function it is (SPEC.md §7.42.6).
        ValueExprKind::Constant { owner, name } => {
            out.push(constant_function_name(owner.as_ref(), name))
        }
        _ => {}
    }
    e.parts().into_iter().for_each(|e| calls(e, out));
}

/// `name` as an expression.
fn named(name: &Name) -> ValueExpr {
    ValueExpr {
        kind: ValueExprKind::Name(name.text.clone()),
        span: name.span,
    }
}

/// The names a function gives to values: its parameters, what its body names
/// and the names of its lambdas.
fn names_of_its_own(function: &Function) -> HashSet<&str> {
    fn of_lambdas<'e>(e: &'e ValueExpr, out: &mut HashSet<&'e str>) {
        if let ValueExprKind::Lambda { params, .. } = &e.kind {
            out.extend(params.iter().map(|(name, _)| name.text.as_str()));
        }
        e.parts().into_iter().for_each(|e| of_lambdas(e, out));
    }
    let mut out: HashSet<&str> = (function.params.iter())
        .map(|p| p.name.text.as_str())
        .collect();
    bodies::each_statement(&function.body, &mut |statement| match statement {
        Statement::Let { name, .. }
        | Statement::Var { name, .. }
        | Statement::Try { name, .. }
        | Statement::For { name, .. }
        | Statement::ForList { name, .. } => {
            out.insert(&name.text);
        }
        _ => {}
    });
    let mut exprs = Vec::new();
    Statement::exprs(&function.body, &mut exprs);
    exprs.into_iter().for_each(|e| of_lambdas(e, &mut out));
    out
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
        // `Identity<Item>` of a type parameter (SPEC.md §7.22.3).
        if t.name.text == "Identity"
            && let Some([one]) = t.args.as_deref()
            && one.args.is_none()
            && (self.type_parameters.contains_key(&one.name.text)
                || self.limits.contains_key(&one.name.text))
        {
            return self.identity_of(&self.resolve(one)?);
        }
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
                    && self.declared.contains_key(one.name.text.as_str()) =>
            {
                self.identity_of(&self.resolve(one)?)
            }
            // Of a whole aggregate (SPEC.md §7.34, §7.16.3).
            name @ ("Unidentified" | "Deleted") => match *arg()? {
                Ty::Aggregate(of) if name == "Deleted" => Some(Ty::Deleted(of)),
                Ty::Aggregate(of) => Some(Ty::Unidentified(of)),
                Ty::String if self.for_every && name == "Unidentified" => Some(Ty::String),
                Ty::ValueRef(of) if self.kind_of_parameter(&of) == Some("Aggregate") => {
                    Some(Ty::Unidentified(of))
                }
                _ => None,
            },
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
                plain(match kind {
                    DeclKind::State => return self.state_type(name),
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

    /// `Identity<...>` of `ty`: of an entity or an aggregate that declares an
    /// identity (SPEC.md §7.14.9), or of a type parameter that stands for one,
    /// whose identities hold nothing that is known (§7.22.3).
    pub(crate) fn identity_of(&self, ty: &Ty) -> Option<Ty> {
        let (entity, base) = match ty {
            Ty::EntityRef(name) | Ty::Aggregate(name) => {
                let declared = self.declared.get(name.as_str())?;
                let field = declared.decl.fields.iter().find(|f| f.identity.is_some())?;
                // An identity that is one itself is `E0233`.
                if shapes::mentions(&field.ty, "Identity") {
                    return None;
                }
                (name, self.resolve(&field.ty)?)
            }
            Ty::String if self.for_every => return Some(Ty::String),
            Ty::ValueRef(name) => {
                let kind = self.kind_of_parameter(name)?;
                return matches!(kind, "Entity" | "Aggregate").then(|| unknown_identity(name));
            }
            _ => return None,
        };
        Some(Ty::Identity {
            entity: entity.clone(),
            base: Box::new(base),
        })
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
        if declared.kind == DeclKind::State {
            return (self.state_names(name).into_iter())
                .map(|s| Some(Ty::ValueRef(crate::generics::state_value(name, s))))
                .collect();
        }
        declared
            .decl
            .cases
            .iter()
            .map(|case| self.resolve(case))
            .collect()
    }

    /// Where a choice is expected and `e` alone does not say of which case it
    /// is, as `3` or `[]` does not: the choice, and the cases that take `e`
    /// (SPEC.md §7.29.4). `None` where its own type says which it is, and
    /// where none takes it.
    fn case_meant(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        expected: &Ty,
    ) -> Option<(Ty, Vec<Ty>)> {
        let choice = match (&e.ungrouped().kind, expected) {
            // Of an option that holds a choice, `none` is the option's own.
            (ValueExprKind::None, Ty::Choice(choice)) => choice.clone(),
            (ValueExprKind::None, _) => return None,
            _ => inside_options(expected, &|ty| match ty {
                Ty::Choice(choice) if !self.is_state(choice) => Some(choice.clone()),
                _ => None,
            })?,
        };
        let cases = self.choice_cases(&choice);
        // A case that takes it only as this choice again, which the case
        // holds, is none that says which it is.
        let mut found = Search::default();
        let mut takes =
            |case: &Ty| self.takes_in(cx, scope, e, case, &mut vec![choice.clone()], &mut found);
        let own = self.alone(cx, scope, e);
        let written = matches!(e.ungrouped().kind, ValueExprKind::List(_));
        // One that is of the choice is what it is, whatever a case holds.
        if (own.as_ref()).is_some_and(|own| *own.plain() == Ty::Choice(choice.clone())) {
            return None;
        }
        if let Some(own) = own.as_ref().and_then(|own| self.case_of(own, &choice))
            && (!written || cases[own].as_ref().is_some_and(&mut takes))
        {
            return None;
        }
        let takes: Vec<Ty> = (cases.into_iter().flatten()).filter(takes).collect();
        // What says its own type becomes the choice as any value of that does
        // (SPEC.md §7.63) where a case leads back to the choice: read as that
        // case, it would be asked of the choice again.
        if takes
            .iter()
            .any(|case| self.leads_to(case).contains(&choice))
            && let Some(own) = self.peek(cx, scope, e).filter(|_| !flexible(e))
            && (takes.len() == 1 || self.becomes(&own, expected))
        {
            return None;
        }
        (!takes.is_empty()).then_some((Ty::Choice(choice), takes))
    }

    /// Whether `e` is a function written where a function type, or a refinement
    /// of one, is asked for.
    fn function_for(&self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr, ty: &Ty) -> bool {
        matches!(ty.plain(), Ty::Function { .. }) && self.writes_function(cx, scope, e)
    }

    /// Whether `e` can be read as a value of type `ty`, as far as what is
    /// written says.
    fn takes(&self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr, ty: &Ty) -> bool {
        self.takes_in(cx, scope, e, ty, &mut Vec::new(), &mut Search::default())
    }

    /// [`Self::takes`], where `looked` are the choices it was asked of on the
    /// way: one that is reached again, as a case of its own, takes nothing more.
    /// `found` is what was found of the types on the way.
    fn takes_in(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        ty: &Ty,
        looked: &mut Vec<String>,
        found: &mut Search,
    ) -> bool {
        match (&e.kind, ty) {
            (ValueExprKind::Group(inner), _) => {
                return self.takes_in(cx, scope, inner, ty, looked, found);
            }
            (ValueExprKind::None, Ty::Option(_)) => return true,
            (ValueExprKind::Else { of, otherwise }, _)
                if self.else_as(cx, scope, of, otherwise, ty) =>
            {
                return true;
            }
            _ if self.function_for(cx, scope, e, ty) => {
                return self.function_fits(cx, scope, e, ty.plain(), &|_| false, true);
            }
            (_, Ty::Option(inner)) if self.takes_in(cx, scope, e, inner, looked, found) => {
                return true;
            }
            (_, Ty::Choice(choice)) if self.is_state(choice) => {
                if self.written_state(scope, e, ty).is_some() {
                    return true;
                }
            }
            (_, Ty::Choice(choice)) => {
                if looked.contains(choice) {
                    return false;
                }
                looked.push(choice.clone());
                let cases = self.choice_cases(choice);
                if (cases.iter().flatten())
                    .any(|case| self.takes_in(cx, scope, e, case, looked, found))
                {
                    return true;
                }
            }
            (ValueExprKind::List(items), Ty::List(inner)) => {
                return items.iter().all(|item| self.takes(cx, scope, item, inner));
            }
            (
                ValueExprKind::Record {
                    name,
                    args: None,
                    fields,
                    ..
                },
                Ty::ValueRef(value),
            ) if self.generic_value(&name.text).is_some() => {
                let declared = self.declared.get(value.as_str());
                return declared.is_some_and(|d| {
                    d.decl.instance_of.as_ref() == Some(&name.text)
                        && fields.iter().all(|(field, value)| {
                            let of = d.decl.fields.iter().find(|f| f.name.text == field.text);
                            of.and_then(|f| self.resolve(&f.ty))
                                .is_none_or(|ty| self.takes(cx, scope, value, &ty))
                        })
                });
            }
            // A literal for an identity is one of what it holds (SPEC.md
            // §7.14.9).
            (_, Ty::Identity { base, .. }) if one_literal(e) => {
                return self.identity_of_parameter(ty).is_none() && self.takes(cx, scope, e, base);
            }
            (ValueExprKind::String(text), _) => match ty.plain() {
                Ty::Date => return is_date(text),
                Ty::Instant => return is_instant(text),
                _ => {}
            },
            _ => {}
        }
        let own = self.alone(cx, scope, e);
        own.is_some_and(|own| {
            // A choice that is asked for was asked of each of its cases above.
            let beside: Vec<String> = (looked.iter())
                .filter(|choice| !matches!(ty.plain(), Ty::Choice(own) if own == *choice))
                .cloned()
                .collect();
            self.becomes_beside(&own, ty, &beside, found)
                || flexible(e) && own == Ty::Int && *ty.plain() == Ty::Decimal
        }) || self.given_as(cx, scope, e, ty) == Some(true)
    }

    /// That several cases of the choice `target` take a value of type `found`.
    fn cases_note(&self, found: &Ty, target: &Ty) -> Option<String> {
        let Ty::Choice(choice) = target else {
            return None;
        };
        let cases = self.choice_cases(choice).into_iter().flatten();
        let takes: Vec<Ty> = cases.filter(|case| self.becomes(found, case)).collect();
        (takes.len() > 1).then(|| several_cases(&takes))
    }

    /// Whether the choice `name` is a `state`, whose cases are its states.
    fn is_state(&self, name: &str) -> bool {
        self.declared
            .get(name)
            .is_some_and(|d| d.kind == DeclKind::State)
    }

    /// The names of the states of the declared `state` `name`, in order.
    pub(crate) fn state_names(&self, name: &str) -> Vec<&'a str> {
        (self
            .declared
            .get(name)
            .filter(|d| d.kind == DeclKind::State))
        .map(|d| d.decl.dimensions.iter().flat_map(|d| &d.states))
        .into_iter()
        .flatten()
        .map(|s| s.name.text.as_str())
        .collect()
    }

    /// `Open` or `Held { by := 3 }`, where a value of a `state` is expected
    /// that has such a state: the name of the `state`, and the value it
    /// makes (SPEC.md §7.1.3).
    fn written_state(
        &self,
        scope: &Scope<'_>,
        e: &ValueExpr,
        expected: &Ty,
    ) -> Option<(String, ValueExpr)> {
        let state = inside_options(expected, &|ty| match ty.plain() {
            Ty::Choice(choice) if self.is_state(choice) => Some(choice.clone()),
            _ => None,
        })?;
        let (named, fields) = state_written(e)?;
        let of = written(&named.text);
        if scope.named(of).is_some() || !self.state_names(&state).contains(&of) {
            return None;
        }
        let kind = ValueExprKind::Record {
            name: Name {
                text: crate::generics::state_value(&state, of),
                span: named.span,
            },
            args: None,
            fields: fields.to_vec(),
        };
        Some((state, ValueExpr { kind, span: e.span }))
    }

    /// Whether `e` can only be a state, whose `state` its place says.
    fn names_a_state(&self, scope: &Scope<'_>, e: &ValueExpr) -> bool {
        !self.states_named(scope, e).is_empty()
    }

    /// Each `state` that has the state `e` names, where nothing else has that
    /// name.
    fn states_named(&self, scope: &Scope<'_>, e: &ValueExpr) -> Vec<&'a str> {
        let Some((name, _)) = state_written(e) else {
            return Vec::new();
        };
        let name = name.text.as_str();
        if scope.named(name).is_some() || self.declared.contains_key(name) {
            return Vec::new();
        }
        let has = |state: &&str| self.state_names(state).contains(&written(name));
        let mut states: Vec<&'a str> = self.declared.keys().copied().filter(has).collect();
        states.sort_unstable();
        states
    }

    /// The declared `state` `name` as the type of a value (SPEC.md §7.1.3):
    /// a choice of its states. Asked for when its values are not made yet.
    pub(crate) fn state_type(&self, name: &str) -> Option<Ty> {
        let first = crate::generics::state_value(name, self.state_names(name).first()?);
        if self.declared.contains_key(first.as_str()) {
            return Some(Ty::Choice(name.to_string()));
        }
        (self.requests.borrow_mut())
            .entry(name.to_string())
            .or_insert_with(|| crate::generics::Request {
                generic: name.to_string(),
                args: Vec::new(),
                stand_in: false,
            });
        None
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
        let mut seen = Vec::new();
        let mut next = self.refinements_in(base);
        while let Some(named) = next.pop() {
            if named == name {
                return None;
            }
            if !seen.contains(&named) {
                seen.push(named);
                let decl = self.declared[named].decl;
                next.extend(decl.refines.iter().flat_map(|ty| self.refinements_in(ty)));
            }
        }
        match self.resolve(base)? {
            Ty::List(_) | Ty::Option(_) | Ty::EntityRef(_) => None,
            Ty::ValueRef(name) if self.is_shape(&name) => None,
            ty => Some(ty),
        }
    }

    /// The refinements that the type `ty` names, also inside another, as in
    /// `function(Positive): Int`.
    pub(crate) fn refinements_in(&self, ty: &TypeRef) -> Vec<&'a str> {
        let inner = ty.args.iter().flatten();
        let mut found: Vec<&'a str> = inner.flat_map(|ty| self.refinements_in(ty)).collect();
        if let Some((name, declared)) = self.declared.get_key_value(ty.name.text.as_str())
            && declared.decl.refines.is_some()
        {
            found.push(name);
        }
        found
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

    /// The sides of a combination (SPEC.md §7.31.4), each with how it is
    /// taken; none of any other type.
    fn sides_of(&self, found: &Ty) -> Vec<(Take, Ty)> {
        let mut sides = Vec::new();
        let Some((name, decl)) = self.combination(found) else {
            return sides;
        };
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
            sides.push((take, side_ty));
        }
        sides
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
    fn as_side(&mut self, path: &str, span: Span, typed: Typed, target: &Ty) -> Typed {
        let Some(found) = &typed.ty else {
            return typed;
        };
        let Some(way) = self.as_side_way(found, target) else {
            return typed;
        };
        self.taken(path, span, typed.expr, &way, target)
    }

    /// `StructuredString`, when the program has it (SPEC.md §7.31.7): the
    /// standard library declares it in Entia.
    fn structured_string(&self) -> Option<Ty> {
        let ty = Ty::ValueRef(STRUCTURED_STRING.to_string());
        self.combination(&ty)?;
        Some(ty)
    }

    /// A text with expressions inside as a `StructuredString` (SPEC.md
    /// §7.31.7): the finished text `joined`, the text as written, the
    /// expressions, and their values as `Primitive`s. A `String` when the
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
                written: Places::default(),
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
                    written: Places::default(),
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
                written: Places::default(),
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
        let problems = self.field_misses(&from.fields, &to.fields, |have, want| {
            self.becomes(have, want)
        });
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
        match self.becomes(found, &wanted) {
            true => self.coerce(scope, arg, typed, &wanted),
            // The type of a field has a report of its own.
            false => Typed::failed(),
        }
    }

    /// Checks every function of the program and returns the typed form of
    /// those without a diagnostic, in path order (all of them, in an
    /// accepted program).
    pub(crate) fn functions(&mut self, files: &[File<'a>]) -> Vec<RunFunction> {
        // Function and command names are unique together (SPEC.md §7.17.1).
        let mut first: HashMap<&str, (&str, Span)> = HashMap::new();
        let mut named: HashMap<(Named, &str), (&str, Span)> = HashMap::new();
        for file in files {
            let (name, kind) = match (&file.syntax.function, &file.syntax.command) {
                // What is in the quotes is not an operator: it has no name.
                (Some(function), _)
                    if function
                        .operator
                        .as_ref()
                        .is_some_and(|o| operator_word(&o.text).is_none()) =>
                {
                    continue;
                }
                (Some(function), _) => match &file.syntax.constant {
                    Some(constant) if constant.owner.is_none() => (&function.name, Named::Constant),
                    _ => (&function.name, Named::Function),
                },
                (None, Some(command)) => (&command.name, Named::Command),
                _ => continue,
            };
            let library = file.path.starts_with(".entia/libraries/");
            // A command, or a constant on its own, is not any of the functions
            // of a name, nor is one the other (SPEC.md §7.17.1, §7.42.4); one
            // of a library counts where it is imported (§1.5.3).
            let called = written(called_name(&name.text));
            let other = ([Named::Function, Named::Constant, Named::Command].into_iter())
                .filter(|other| *other != kind && !library)
                .find_map(|other| Some((other, *named.get(&(other, called))?)));
            if !library {
                (named.entry((kind, called))).or_insert((file.path, name.span));
            }
            let same = (kind != Named::Command)
                .then(|| first.get(name.text.as_str()).copied())
                .flatten()
                .map(|first| (kind, first));
            match other.or(same) {
                Some((of, (path, span))) => {
                    let of_kind = match of {
                        _ if file.syntax.constant.is_some() && other.is_none() => "constant",
                        Named::Constant => "constant",
                        Named::Command => "command",
                        Named::Function if name.text.contains(".operator") => "operator",
                        Named::Function => "function",
                    };
                    let shown = match other {
                        Some(_) => called,
                        None => constant_text(&name.text),
                    };
                    self.report(
                        Diagnostic::new(
                            Code::DuplicateDeclaration,
                            file.path,
                            name.span,
                            format!("the {of_kind} `{shown}` is already declared in {path}"),
                        )
                        .with_found(constant_text(&name.text).to_string())
                        .with_related(path, span, "first declared here"),
                    );
                }
                None if kind != Named::Command => {
                    first.insert(&name.text, (file.path, name.span));
                }
                None => {}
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
        // The constructors come first of those made later: each is a function
        // that is called by its place.
        self.constructors = (files.iter())
            .filter_map(|f| Some((f.path, f.syntax.action.as_ref()?)))
            .filter(|(path, a)| a.kind == ActionKind::New && !self.misplaced.contains(path))
            .collect();
        self.gives_known = false;
        self.gives = vec![None; self.constructors.len()];
        for (k, (_, action)) in self.constructors.iter().enumerate() {
            self.instances.push(Instance {
                generic: String::new(),
                types: Vec::new(),
                given: Vec::new(),
                name: action.dotted_name(),
                made: None,
                constructor: Some(k),
            });
        }
        self.lambdas.clear();
        self.kept_types.clear();
        self.kept_cases.clear();
        self.named_functions.clear();
        self.named_at.clear();
        self.called_as.clear();
        self.fitted.clear();
        self.holding.clear();
        self.tested.clear();
        self.unusable.clear();
        let mut signatures: HashMap<&'a str, Signature> = HashMap::new();
        for (index, (path, function)) in declared.iter().enumerate() {
            let before_header = self.out.len();
            let entered = self.enter_type_parameters(path, function);
            self.operator_header(path, function);
            let stem = file_stem(path);
            let named = function
                .operator
                .as_ref()
                .is_none_or(|o| operator_word(&o.text).is_some());
            let required = match &function.operator {
                Some(_) => written(&function.name.text).to_string(),
                None if is_constant(function) => {
                    let name = unmarked(&function.name.text);
                    format!("{}.constant", constant_text(&name))
                }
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
                if is_param && ty.args.is_none() && self.is_shape(&ty.name.text) {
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
                let before = self.out.len();
                self.type_ref(path, ty);
                if is_constant(function) {
                    if self.out.len() == before {
                        self.constant_type_written(path, ty);
                    }
                    continue;
                }
                // A function reads a whole entity or aggregate given to it
                // (SPEC.md §7.55, §7.58), inside any nesting of `List` and
                // `Option`. One rule for both concepts.
                let inner = whole_inside(ty);
                self.line_type_use(path, inner, true, false);
                self.aggregate_type_use(path, inner, true);
            }
            signatures
                .entry(function.name.text.as_str())
                .or_insert_with(|| Signature {
                    index,
                    params: function
                        .params
                        .iter()
                        .map(|p| self.resolve(&p.ty))
                        .collect(),
                    // A constant without its type written has the type of
                    // its value, worked out below (SPEC.md §7.42.1).
                    result: match function.result_inferred {
                        true => None,
                        false => self.resolve(&function.result),
                    },
                    type_parameters: limits::limits_of(&function.type_parameters),
                    held_in_values: self.held_in_values(function),
                });
            if entered {
                self.leave_type_parameters(function);
            }
            if index >= plain && (!entered || self.out.len() != before_header) {
                self.unusable.insert(function.name.text.clone());
            }
        }
        // A file named after a function whose header, or a constant that, did not parse: calls
        // of it are not reported (SPEC.md §3.4).
        let broken: HashSet<&str> = files
            .iter()
            .filter(|f| f.syntax.broken_function || f.syntax.broken_constant)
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
                    },
                );
                let clean = self.out.len() == saved.added.out;
                self.restore(saved);
                if let Some(result) = typed.filter(|_| clean).and_then(|t| t.refined.result)
                    && let Some(signature) = signatures.get_mut(function.name.text.as_str())
                {
                    signature.result = Some(result);
                    progress = true;
                }
            }
            // What the constructors give, in the same way: a constant may
            // call one, and one may name a constant.
            progress |= self.what_constructors_give(&Cx {
                signatures: &signatures,
                overloads: &overloads,
                requires: &requires,
                broken: &broken,
            });
            if !progress {
                break;
            }
        }
        let cx = Cx {
            signatures: &signatures,
            overloads: &overloads,
            requires: &requires,
            broken: &broken,
        };
        self.left_without_type(&cx);
        for &index in &order {
            let (path, function) = declared[index];
            if let Some(signature) = signatures.get(function.name.text.as_str())
                && signature.index == index
                && let Some(ty) = &signature.result
                && let [Statement::Return(value)] = function.body.as_slice()
            {
                self.constant_type(path, value.span, ty);
            }
        }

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
            } else if !self.limited_by_a_shape(&signatures[name.as_str()])
                && !function.params.iter().any(|p| p.ty.name.text == "function")
                && !function.type_parameters.is_empty()
            {
                // Proved for every type: a `String` is as unknown to the
                // proofs as any type, so the use with `String` stands
                // for them all (SPEC.md §7.22.6), also where an entity is
                // asked: the body knows as little of it. A `String` need not
                // fit a shape: such a function is proved for each use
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
                        // Also there with `String`, used or not, as a
                        // function is.
                        self.value_for_every_type(decl);
                        let saved = self.save();
                        self.enter_value_type_parameters(file.path, decl);
                        self.value_invariants(file.path, decl, &cx);
                        self.leave_value_type_parameters(decl);
                        // What is reported stays; the functions they use for
                        // a type that is not known yet are not in the program.
                        let reported = self.save();
                        self.restore(Saved {
                            added: Added {
                                out: reported.added.out,
                                ..saved.added
                            },
                            ..reported
                        });
                    }
                    continue;
                }
                self.value_invariants(file.path, decl, &cx);
                self.note_one_use(decl);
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
        let mut out = Vec::new();
        for (path, function) in &declared[..plain] {
            if function.has_broken_members {
                continue;
            }
            let before = self.out.len();
            match self.function(path, function, &cx) {
                Some(typed) if self.out.len() == before => out.push(typed),
                Some(_) => {}
                None => self.unread(before, path, &function.name),
            }
        }
        // The commands (SPEC.md §7.26), before the uses of
        // generic functions, which their calls may add.
        let commands: Vec<(&'a str, &'a Command)> = (files.iter())
            .filter_map(|file| Some((file.path, file.syntax.command.as_ref()?)))
            .collect();
        self.actions = (files.iter())
            .filter_map(|f| Some((f.path, f.syntax.action.as_ref()?)))
            .filter(|(path, _)| !self.misplaced.contains(path))
            .collect();
        let mut typed_commands = HashMap::new();
        for (path, command) in self.commands_callees_first(commands.clone()) {
            let before = self.out.len();
            let typed = self.effect_command(path, command, &command.body, &cx);
            if self.out.len() == before && typed.is_some() {
                self.every_try_asked(path, &command.body.body);
            }
            if self.out.len() == before
                && !command.has_broken_members
                && let Some(mut typed) = typed
                && let Some(outcomes) = self.outcomes(&typed.body)
            {
                typed.fails = outcomes.fails.clone();
                if let Some(sig) = self.commands.get_mut(&command.name.text) {
                    sig.outcomes = Some(outcomes);
                }
                typed_commands.insert(path, typed);
            } else {
                self.unread(before, path, &command.name);
            }
        }
        // In the order of the files, whatever order they were checked in.
        (self.typed_commands)
            .extend((commands.iter()).filter_map(|(path, _)| typed_commands.remove(path)));
        self.command_cycles();
        self.bodies(&cx);
        self.agreements(&cx, &declared[..plain]);
        // Each use of a generic function, once for each list
        // of types (SPEC.md §7.22.5); a use may need further ones.
        let mut next = 0;
        while let Some(instance) = self.instances.get(next).cloned() {
            next += 1;
            // A lambda was made where it is written (SPEC.md §7.39.5).
            if let Some(mut made) = instance.made {
                made.requires = self.requires_of_made(self.instance_base + next - 1);
                out.push(*made);
                continue;
            }
            if let Some(k) = instance.constructor {
                let (path, action) = self.constructors[k];
                if self.unsound.contains(path) {
                    continue;
                }
                let before = self.out.len();
                match self.body_of(&cx, path, action) {
                    Some(made) => out.push(made),
                    None => {
                        self.unread(before, path, &action.name);
                        self.unsound.insert(path);
                    }
                }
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
            self.for_every =
                (function.type_parameters.iter())
                    .zip(&instance.types)
                    .any(|(p, ty)| {
                        matches!(self.kind_of_limit(&p.limit.text), "Entity" | "Aggregate")
                            && *ty == Ty::String
                    });
            self.given = instance.given.clone();
            self.run_name = Some(instance.name.clone());
            let before = self.out.len();
            let typed = self.function(path, function, &cx);
            if typed.is_none() {
                self.unread(before, path, &function.name);
            }
            let parameters = self.parameters_of(function, instance.given.clone());
            self.given.clear();
            self.for_every = false;
            self.type_parameters.clear();
            if let Some(mut typed) = typed {
                typed.name = instance.name;
                let every_type = (function.type_parameters.iter().zip(&instance.types))
                    .all(|(p, ty)| self.stands_for_every(&p.limit.text, ty));
                // One that is given by its name may be one that the rules call
                // themselves; a lambda has no name, and only the parameters
                // it is given to call it.
                let mut given = HashSet::new();
                let every_function = (instance.given.iter()).all(|g| {
                    given.insert(g.function) && self.lambdas.iter().any(|l| l.3 == g.function)
                });
                if !every_type || !every_function {
                    self.one_use.insert(typed.name.clone());
                }
                self.agreement_of(&cx, path, function, &typed.name, parameters);
                out.push(typed);
            }
        }
        // What a call of a field that keeps a function calls (SPEC.md
        // §7.50.5), now that every function kept so is known.
        self.kept_bodies(&mut out);
        self.test_bodies(&mut out);
        self.operator_cycles(&declared, &signatures, &cyclic, &out);
        out
    }

    /// The compiler could not make `name` and reported nothing since
    /// `before`: said, so that nothing is left out of a program without a
    /// word. Another error anywhere may be why, and is then the one to read
    /// ([`crate::only_reasons`]).
    pub(super) fn unread(&mut self, before: usize, path: &str, name: &Name) {
        if self.out.len() > before {
            return;
        }
        self.report(
            Diagnostic::new(
                Code::NotRead,
                path,
                name.span,
                format!(
                    "the compiler does not understand something in `{}` and cannot say what: \
                     this is a fault of the compiler, not of the program; please report it",
                    name.text
                ),
            )
            .with_found(name.text.clone()),
        );
    }

    /// What §7.22.1 and §7.22.2 ask of the type parameters of a function;
    /// then they are declared as shapes
    /// without fields until `leave_type_parameters`. `false` when they cannot
    /// be.
    fn enter_type_parameters(&mut self, path: &'a str, function: &'a Function) -> bool {
        if function.type_parameters.is_empty() {
            return true;
        }
        self.held_in_values = self.held_in_values(function);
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
            } else if self.names().sees_upper(path, name) {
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
            let limit = self.limit_problem(type_parameter, Owner::Function);
            let unused = (!in_params.contains(&name)).then(|| {
                (
                    Code::TypeParameterNotInParameters,
                    type_parameter.name.span,
                    format!(
                        "no parameter has `{name}` in its type, so a use cannot tell what \
                         `{name}` stands for"
                    ),
                    name.to_string(),
                )
            });
            // Reported with the header: a function with any of these is
            // not entered again.
            let problem =
                problem.map(|(code, span, message)| (code, span, message, name.to_string()));
            for (code, span, message, found) in [problem, limit, unused].into_iter().flatten() {
                self.report(Diagnostic::new(code, path, span, message).with_found(found));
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
                type_parameter.limit.text.clone(),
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
        self.held_in_values.clear();
        for (name, hidden) in std::mem::take(&mut self.hidden) {
            self.declared.insert(name, hidden);
        }
    }

    /// The index in the run form of a function that is made already.
    fn made_instance(&mut self, name: String, made: RunFunction) -> usize {
        self.instances.push(Instance {
            generic: String::new(),
            types: Vec::new(),
            given: Vec::new(),
            made: Some(Box::new(RunFunction {
                name: name.clone(),
                ..made
            })),
            name,
            constructor: None,
        });
        self.instance_base + self.instances.len() - 1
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
                    constructor: None,
                });
                self.instances.len() - 1
            }
        };
        self.instance_base + index
    }

    /// The type of an argument whose type `peek` does not know: a literal
    /// as on its own, a list by its items.
    fn guess(&self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr) -> Option<Ty> {
        match &e.ungrouped().kind {
            ValueExprKind::List(items) => {
                (self.item_type(cx, scope, items)).map(|item| Ty::List(Box::new(item)))
            }
            _ => natural(e),
        }
    }

    /// Whether what stands after `else` is an option too, so that the whole
    /// is one (SPEC.md §7.27.8).
    fn keeps_option(&self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, otherwise: &ValueExpr) -> bool {
        matches!(otherwise.ungrouped().kind, ValueExprKind::None)
            || matches!(self.peek(cx, scope, otherwise), Some(Ty::Option(_)))
    }

    /// The result type of a call of a generic function, from
    /// the types of the arguments alone; nothing is reported.
    fn peek_type_parameters(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        signature: &Signature,
        args: &[&ValueExpr],
    ) -> HashMap<String, Ty> {
        let mut bound = self.arguments_say(cx, scope, signature, args);
        // What each says on its own: where the first that is said does not
        // suit another, one that suits all is meant, in whatever order.
        let mut said = self.each_alone_says(cx, scope, signature, args);
        let mut read: Vec<(&ValueExpr, &Ty)> = (args.iter().copied())
            .zip(signature.params.iter().flatten())
            .filter(|(_, param)| !matches!(param, Ty::Function { .. }))
            .collect();
        // Then the functions given, in order (SPEC.md §7.39.4): what a
        // lambda gives back says what the result of its parameter is.
        for (arg, param) in args.iter().zip(&signature.params) {
            let Some(pattern_of @ Ty::Function { params, result }) = param else {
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
                    let types: Vec<Ty> = (params.iter())
                        .map(|pattern| self.stands_for(pattern, &tried))
                        .collect();
                    self.in_lambda(scope, arg.ungrouped(), &types, |inner| {
                        self.alone(cx, inner, body)
                    })
                    .map(|found| (result.as_ref().clone(), found))
                }
                ValueExprKind::Name(name) if scope.named(name).is_none() => {
                    match scope.function(name) {
                        Some(parameter) => Some(Ty::Function {
                            params: parameter.params.clone(),
                            result: Box::new(parameter.result.clone()),
                        }),
                        None => self.function_seen(cx, scope, arg).or_else(|| {
                            // Of several, or one with type parameters: what the
                            // types it is given say.
                            let known = (params.iter())
                                .all(|p| self.all_bound(p, &signature.type_parameters, &tried));
                            let params: Vec<Ty> = (known.then_some(params)?.iter())
                                .map(|p| self.stands_for(p, &tried))
                                .collect();
                            self.named_gives(cx, scope, name, arg.span, &params)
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
                    })
                }
                // What a field keeps (SPEC.md §7.50).
                _ => (self.peek(cx, scope, arg)).map(|found| {
                    let (params, result) = (params.clone(), result.clone());
                    (Ty::Function { params, result }, found.plain().clone())
                }),
            };
            read.push((arg, pattern_of));
            let Some((pattern, found)) = found else {
                continue;
            };
            let mut says = HashMap::new();
            if self.bind_given(&pattern, &found, &signature.type_parameters, &mut says) {
                said.push(says);
            }
            if self.bind_given(&pattern, &found, &signature.type_parameters, &mut tried) {
                bound = tried;
                continue;
            }
            let suits = |bound: &HashMap<String, Ty>| {
                self.all_suit(cx, scope, &signature.type_parameters, &read, bound)
            };
            if !suits(&bound) {
                let others = said.iter().rev().map(|says| {
                    let mut all = bound.clone();
                    all.extend(says.clone());
                    all
                });
                if let Some(all) = others.into_iter().find(suits) {
                    bound = all;
                }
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
        let peeked: Vec<Option<Ty>> = args.iter().map(|a| self.peek(cx, scope, a)).collect();
        let read: Vec<&ValueExpr> = args.iter().collect();
        let mut bound = self.peek_type_parameters(cx, scope, signature, &read);
        if let (Some((_, asked)), Some(result)) = (self.asked.take(), &signature.result) {
            let given: Vec<(&ValueExpr, Ty)> = (args.iter().zip(&signature.params))
                .filter_map(|(arg, param)| Some((arg, param.clone()?)))
                .collect();
            let parameters = &signature.type_parameters;
            self.place_says(cx, scope, parameters, &given, result, &asked, &mut bound);
        }
        // Two arguments that give one type parameter two types.
        for ((arg, found), param) in args.iter().zip(peeked).zip(&signature.params) {
            let (Some(param), Some(found)) = (param, found) else {
                continue;
            };
            let mut again = bound.clone();
            if let Err((type_parameter, first)) =
                self.bind(param, &found, &signature.type_parameters, &mut again)
                && !self.takes(cx, scope, arg, &self.stands_for(param, &bound))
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
        for (type_parameter, limit) in &signature.type_parameters {
            let ty = &bound[type_parameter];
            let why = self.stands_for_misses(cx, signature, type_parameter, limit, ty, 0);
            if !why.is_empty() {
                let limited = (type_parameter.as_str(), limit.as_str());
                self.beyond_limit(scope.path, name.span, ty, limited, &name.text, &why);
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
            let takes = matches!(param, Some(Ty::Function { .. }));
            let param = param.as_ref().map(|p| self.stands_for(p, &bound));
            match &param {
                Some(asked @ Ty::Function { params, result }) if takes => {
                    // A function calls itself with the functions it was
                    // given, or with one kept in a value, so that its uses are
                    // finitely many.
                    let on = matches!(&arg.ungrouped().kind, ValueExprKind::Name(n)
                        if scope.named(n).is_none() && scope.function(n).is_some());
                    if own && !on {
                        let held = self.kept_value(cx, scope, name, arg, asked);
                        functions.push(match held.expr {
                            Some(held) if make => Some(self.kept_argument(asked, held)),
                            _ => None,
                        });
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
        // Each with where it is written.
        let written = |function: bool| {
            (args.iter().zip(&signature.params))
                .filter(move |(_, p)| matches!(p, Some(Ty::Function { .. })) == function)
                .map(|(arg, _)| arg.span.start)
        };
        let exprs: Option<Vec<_>> = (written(false).zip(typed))
            .map(|(at, typed)| Some((at, typed.ty?, typed.expr?)))
            .collect();
        let functions: Option<Vec<(Given, Vec<Expr>)>> = functions.into_iter().collect();
        let (Some(mut exprs), Some(functions)) = (exprs, functions) else {
            return Typed {
                ty: result,
                expr: None,
            };
        };
        let mut given = Vec::new();
        for (at, (function, captured)) in written(true).zip(functions) {
            let types = function.captures.iter().map(|(_, ty)| ty.clone());
            exprs.extend(types.zip(captured).map(|(ty, e)| (at, ty, e)));
            given.push(function);
        }
        let function = self.instance(key, types, given);
        let takes_function = |p: &Option<Ty>| matches!(p, Some(Ty::Function { .. }));
        let written = (args.iter().zip(&signature.params))
            .filter(|(_, p)| !takes_function(p))
            .map(|(arg, _)| arg.span);
        let written = self.places(written);
        Typed {
            ty: result,
            expr: Some(Expr::in_turn(exprs, |args| {
                let call = Expr::Call {
                    function,
                    args,
                    written,
                };
                self.at(name.span, call)
            })),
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
        // One written for other types than those asked.
        if let Some(own) = self.own_type(scope, arg, params, result)
            && own != asked
            && self.becomes(&own, &asked)
            && let Ty::Function { params, result } = &own
        {
            let (given, held) =
                self.function_argument(cx, scope, callee, arg, params, result, make)?;
            return Some(self.called_as(scope.path, arg.span, (given, held), &own, &asked));
        }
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
                // Whether it reads the aggregate or entity around it.
                let mut own = false;
                for name in read {
                    if names.iter().any(|(n, _)| n.text == name)
                        || captured.iter().any(|(n, ..)| *n == name)
                    {
                        continue;
                    }
                    if scope.named(name).is_none() {
                        own |= self.reads_own(scope, name);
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
                // It reads all of what is around it by the same names.
                let fields = scope.fields.filter(|_| own);
                if let (Some(owner), Some(acting)) = (fields, &scope.acting) {
                    captured.push((owner, self.whole(owner), acting.own.clone()));
                }
                let around = |(name, ..): &(&str, Ty, Expr)| *name == OWN || Some(*name) == fields;
                let around = captured.iter().position(around);
                let acting = (scope.acting.as_ref()).map(|acting| match around {
                    Some(at) => acting.inside(Expr::Param(names.len() + at)),
                    // Nothing in it reads this.
                    None => acting.inside(Expr::Bool(false)),
                });
                // What is known around it is known in it (SPEC.md §7.61.3).
                let known = scope.known.carried(&|e| {
                    let at = (captured.iter())
                        .position(|(.., outside)| outside.without_places() == *e)?;
                    Some(Expr::Param(names.len() + at))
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
                    known,
                    tried: HashMap::new(),
                    fields,
                    acting,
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
                let sites = std::mem::take(&mut self.sites);
                let refine_sites = std::mem::take(&mut self.refine_sites);
                let typed = self.expr(cx, &inner, body, Expect::Type(result));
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
                            fails: Vec::new(),
                            pasted: Vec::new(),
                            read_names: Default::default(),
                            declared: None,
                            role: Role::Plain,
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
                                new: Vec::new(),
                                given: given_to(&inner.functions),
                                as_written: None,
                            },
                        };
                        self.instances.push(Instance {
                            generic: self.checking.clone().unwrap_or_default(),
                            types: Vec::new(),
                            given: Vec::new(),
                            name,
                            made: Some(Box::new(made)),
                            constructor: None,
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
                if !self.writes_function(cx, scope, arg) {
                    return self.held_argument(cx, scope, arg, &asked, make);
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
                let (keys, provided) = self.named_in(cx, scope.path, name);
                let key = match keys.as_slice() {
                    [one] if !provided => Some(*one),
                    _ => self.overload(cx, scope.path, name, params),
                };
                // Which one it is, is decided once for every type, as for a call.
                let used = (scope.path.to_string(), arg.span, name.clone());
                let key = match (self.witnessing.is_some(), self.decided.get(&used)) {
                    _ if self.limit_asks(name) => None,
                    (true, _) => {
                        if let Some(key) = key {
                            self.decided.insert(used, key);
                        }
                        key
                    }
                    (false, Some(decided)) if !self.type_parameters.is_empty() => {
                        key.filter(|key| key == decided)
                    }
                    (false, _) => key,
                };
                let plain = key.and_then(|k| Some((k, cx.signatures.get(k)?)));
                let plain = plain.filter(|(key, s)| {
                    let takes = |p: &Option<Ty>| matches!(p, Some(Ty::Function { .. }));
                    s.type_parameters.is_empty()
                        && !s.params.iter().any(takes)
                        && !cx.requires.contains(*key)
                });
                // One that is made for each use, is of the standard library or
                // states `requires`: what a lambda that calls it is.
                let Some((key, signature)) = plain else {
                    // Every one of the program with that name takes another number
                    // of arguments.
                    let mut counts: Vec<usize> = (keys.iter())
                        .filter_map(|k| cx.signatures.get(k))
                        .map(|s| s.params.len())
                        .collect();
                    counts.sort_unstable();
                    counts.dedup();
                    if !provided && !counts.is_empty() && !counts.contains(&params.len()) {
                        let counts: Vec<String> = counts.iter().map(usize::to_string).collect();
                        let found =
                            format!("`{name}`, which takes {} argument(s)", counts.join(" or "));
                        self.type_mismatch(scope, arg, &expected, &found);
                        return None;
                    }
                    return self.function_named(cx, scope, name, arg.span, &asked, make);
                };
                self.chose(scope.path, arg.span, name, key);
                let found = Ty::Function {
                    params: signature
                        .params
                        .iter()
                        .cloned()
                        .collect::<Option<Vec<Ty>>>()?,
                    result: Box::new(signature.result.clone()?),
                };
                if found != asked {
                    if self.function_fits(cx, scope, arg, &asked, &|_| false, true) {
                        return self.function_named(cx, scope, name, arg.span, &asked, make);
                    }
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
            _ => self.held_argument(cx, scope, arg, &asked, make),
        }
    }

    /// A value that is a function, given where a parameter takes one (SPEC.md
    /// §7.50.3): the function that calls it, with the value itself.
    fn held_argument(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        arg: &ValueExpr,
        asked: &Ty,
        make: bool,
    ) -> Option<(Given, Vec<Expr>)> {
        let typed = self.infer_for(cx, scope, arg, asked);
        let found = typed.ty.as_ref()?;
        let Some(way) = self.way(found, asked) else {
            let expected = format!("a function (`{}`)", ty_text(asked));
            self.type_mismatch(scope, arg, &expected, &format!("`{}`", ty_text(found)));
            return None;
        };
        let held = typed.expr.filter(|_| make)?;
        let place = fitting::Place {
            path: scope.path,
            span: arg.span,
            proves: true,
        };
        let held = self.follow(place, &way, held);
        Some(self.kept_argument(asked, held))
    }

    /// The type of a lambda whose names have types written, where it is asked
    /// for with these; `None` for any other expression.
    fn lambda_type(&self, e: &ValueExpr, params: &[Ty], result: &Ty) -> Option<Ty> {
        let ValueExprKind::Lambda { params: names, .. } = &e.ungrouped().kind else {
            return None;
        };
        if names.len() != params.len() {
            return None;
        }
        let params = (names.iter().zip(params))
            .map(|((_, written), asked)| match written {
                Some(written) => self.resolve(written),
                None => Some(asked.clone()),
            })
            .collect::<Option<Vec<Ty>>>()?;
        Some(Ty::Function {
            params,
            result: Box::new(result.clone()),
        })
    }

    /// What §7.24.5 asks of functions that share a name.
    fn overload_rules(
        &mut self,
        declared: &[(&'a str, &'a Function)],
        overloads: &HashMap<&'a str, Vec<&'a str>>,
    ) {
        for (path, function) in declared {
            if function.operator.is_some()
                || is_constant(function)
                || path.starts_with(".entia/libraries/")
            {
                continue;
            }
            let name = function.name.text.as_str();
            let called = called_name(name);
            // Beside one of a library that the file sees, the import is what
            // is reported (SPEC.md §1.5.3).
            let other = (overloads.get(called).into_iter().flatten())
                .find(|k| **k != name && !self.of_library(k));
            let Some(other) = other.copied() else {
                continue;
            };
            if name == called {
                // A file not named after the function (E0213).
                continue;
            }
            if function.params.is_empty() {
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

    /// What §7.20.2 and §7.20.3 ask of the header of an operator.
    fn operator_header(&mut self, path: &'a str, function: &'a Function) {
        let Some(operator) = &function.operator else {
            return;
        };
        let symbol = operator.text.as_str();
        if self.standard {
            return;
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
            return;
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
        }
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
        // The call of a kept type has none.
        let node: Vec<Option<usize>> = (0..plain)
            .map(Some)
            .chain(self.instances.iter().map(|instance| {
                declared
                    .iter()
                    .position(|(_, f)| f.name.text == instance.generic)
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
            let kept = self.kept_types.iter().find(|k| k.call == index);
            // A function that is a value was made before the call, so its
            // calls end where its type is in none of its own types: then no
            // function is ever given to itself (SPEC.md §7.50.6).
            if kept.is_none_or(|kept| self.takes_itself(&kept.ty)) {
                typed_block_calls(&function.body, &mut targets);
            }
            // Also where a rule is wrong and the function has no body.
            let rules = self.called_by_rules(index);
            let tested = rules.is_some();
            targets.extend(rules.into_iter().flatten());
            // What is made into a value here may be called here; what is read
            // as another type was made before.
            if !matches!(function.role, Role::Reads { .. }) {
                self.made_functions(&function.body, &mut targets);
            }
            // A function or an operator may use itself in its body
            // (SPEC.md §7.19.6), not in its `requires`; a constant never
            // uses itself, also not through `constantsOf()` (§7.42.9).
            // Neither does a constructor (§7.25.1).
            let itself = match index.checked_sub(plain) {
                _ if tested => false,
                Some(k) => self.instances[k].constructor.is_none(),
                None => !is_constant(declared[index].1),
            };
            if itself {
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
            if is_cycle && self.rules_cycle(&component) {
                continue;
            }
            if is_cycle && self.constructor_cycle(declared, &node, &component) {
                continue;
            }
            let mut members: Vec<usize> = component.iter().filter_map(|&i| node[i]).collect();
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
            // One that only names say was reported by them.
            if !is_cycle || members.iter().any(|i| cyclic.contains(i)) {
                continue;
            }
            if members.is_empty() {
                // Lambdas of what is no function: an action, a rule.
                let lambda = (component.iter())
                    .find_map(|&i| self.lambdas.iter().find(|(.., index)| *index == i));
                if let Some((_, path, span, _)) = lambda.cloned() {
                    self.report(
                        Diagnostic::new(
                            Code::RecursiveFunction,
                            path,
                            span,
                            "this function is given to itself, so its calls never end",
                        )
                        .with_found("a function that calls itself through a value"),
                    );
                }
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
                        true => {
                            format!("the constant `{}`", constant_text(&declared[i].1.name.text))
                        }
                        false => declared_text(declared[i].1),
                    })
                    .collect();
                format!(
                    "{} may be called again through a function that is a value and may be given \
                     to itself; such a function must not call one of its own type, also not \
                     through others",
                    names.join(", ")
                )
            } else if constants && members.len() == 1 {
                format!(
                    "the constant `{}` uses itself; its value must be worked out without it",
                    constant_text(&declared[members[0]].1.name.text)
                )
            } else if constants {
                let names: Vec<String> = members
                    .iter()
                    .map(|&i| match is_constant(declared[i].1) {
                        true => {
                            format!("the constant `{}`", constant_text(&declared[i].1.name.text))
                        }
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
                    "{} {} called again through a function that is given as an argument or kept in a \
                     value; a \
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

    /// Reports `component`, whose functions call each other, when a
    /// constructor is in it (SPEC.md §7.25.1).
    fn constructor_cycle(
        &mut self,
        declared: &[(&'a str, &'a Function)],
        node: &[Option<usize>],
        component: &[usize],
    ) -> bool {
        let plain = self.instance_base;
        let made = |i: usize| -> Option<(&'a str, Span, String)> {
            let k = self.instances.get(i.checked_sub(plain)?)?.constructor?;
            let (path, action) = self.constructors[k];
            Some((
                path,
                action.name.span,
                format!("`{}`", action.dotted_name()),
            ))
        };
        let mut members: Vec<(&str, Span, String)> = Vec::new();
        for i in component {
            members.extend(made(*i));
        }
        if members.is_empty() {
            return false;
        }
        let constructors = members.len();
        for i in component.iter().filter(|i| made(**i).is_none()) {
            // What a lambda is written in is in the cycle itself.
            let own = (self.instances.get(i.wrapping_sub(plain)))
                .is_none_or(|f| f.made.is_none() && f.given.is_empty());
            if own && let Some(declaration) = node[*i] {
                let (path, function) = declared[declaration];
                members.push((path, function.name.span, declared_text(function)));
            }
        }
        members[..constructors].sort_by_key(|(path, ..)| *path);
        members[constructors..].sort_by_key(|(path, ..)| *path);
        members.dedup();
        let names: Vec<&str> = members.iter().map(|(.., name)| name.as_str()).collect();
        let message = match names.split_last() {
            Some((only, [])) => format!(
                "the constructor {only} calls itself; what it makes would never be finished"
            ),
            Some((last, rest)) => format!(
                "{} and {last} call each other; a constructor does not call itself, also not \
                 through others",
                rest.join(", ")
            ),
            None => unreachable!("a cycle has members"),
        };
        let (path, span, _) = members[0];
        let mut diagnostic = Diagnostic::new(Code::RecursiveFunction, path, span, message);
        for (path, span, _) in &members[1..] {
            diagnostic = diagnostic.with_related(*path, *span, "in the cycle");
        }
        self.report(diagnostic);
        true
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
                // A name of its own that keeps a function calls that one (SPEC.md
                // §7.50.3). What is left out here where such a name is not in
                // scope is seen in what is typed.
                let own = names_of_its_own(function);
                names.retain(|n| !own.contains(&n.as_str()));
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
                .map(|&i| format!("`{}`", constant_text(&declared[i].1.name.text)))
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

    /// The parameters of a function whose parameters that take a function are
    /// `given` these. Those are not parameters of the run form: in a use, what each
    /// was given is called by its name, and what its calls get after their own
    /// arguments comes in parameters after the others (SPEC.md §7.39.5).
    fn parameters_of(&self, function: &'a Function, given: Vec<Given>) -> Parameters<'a> {
        let mut params: Vec<(&'a str, Option<Ty>)> = Vec::new();
        let mut names: Vec<String> = Vec::new();
        let mut functions: Vec<FunctionParameter<'a>> = Vec::new();
        for p in &function.params {
            let takes = p.ty.name.text == "function";
            match self.resolve(&p.ty) {
                Some(Ty::Function { params, result }) if takes => {
                    functions.push(FunctionParameter {
                        name: p.name.text.as_str(),
                        params,
                        result: *result,
                        given: None,
                    })
                }
                ty => {
                    params.push((p.name.text.as_str(), ty));
                    names.push(p.name.text.clone());
                }
            }
        }
        for (parameter, given) in functions.iter_mut().zip(given) {
            let mut places = Vec::new();
            for (name, ty) in &given.captures {
                places.push(params.len());
                params.push(("", Some(ty.clone())));
                names.push(format!("{}.{name}", parameter.name));
            }
            parameter.given = Some((given, places));
        }
        Parameters {
            params,
            names,
            functions,
        }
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
        let given = std::mem::take(&mut self.given);
        let run_name = self
            .run_name
            .take()
            .unwrap_or_else(|| function.name.text.clone());
        self.run_name = Some(run_name.clone());
        self.checking = Some(function.name.text.clone());
        let Parameters {
            params,
            names: param_names,
            functions,
        } = self.parameters_of(function, given);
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
            known: Known::default(),
            tried: HashMap::new(),
            fields: None,
            acting: None,
            functions,
        };
        // A constant without its type written gets the type of its value
        // below (SPEC.md §7.42.1).
        let mut result = match function.result_inferred {
            true => None,
            false => self.resolve(&function.result),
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
            requires.push((name, self.rule(cx, &scope, e)));
        }
        self.told(&mut scope, requires.iter().filter_map(|(_, e)| e.as_ref()));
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
                let expr = self.rule(cx, &scope, e);
                self.sites.push(name.span);
                let site = self.sites.len() - 1;
                ensures.push(expr.map(|expr| crate::run::Ensures {
                    name: name.text.clone(),
                    expr,
                    site,
                }));
            }
            scope.params.pop();
        }
        self.promises = !ensures.is_empty();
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
        self.promises = false;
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
            new: Vec::new(),
            given: given_to(&scope.functions),
            as_written: None,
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
                .map(|(name, expr)| {
                    Some(RunRequires {
                        name: name.text.clone(),
                        of: None,
                        expr: expr?,
                        at: Some(name.span),
                    })
                })
                .collect::<Option<Vec<_>>>()?,
            path: path.to_string(),
            sites: std::mem::take(&mut self.sites),
            let_types: let_types.iter().map(Ty::erased).collect(),
            body: body?,
            commits: Vec::new(),
            fails: Vec::new(),
            pasted: Vec::new(),
            read_names: Default::default(),
            declared: Some(function.name.span),
            role: Role::Plain,
            refined,
        })
    }

    /// What checking a function adds to the checker, so that working out a
    /// constant's type can be undone (SPEC.md §7.42.1).
    fn save(&self) -> Saved {
        Saved {
            added: self.added(),
            unusable: self.unusable.clone(),
            choices: self.choices.clone(),
        }
    }

    fn added(&self) -> Added {
        Added {
            out: self.out.len(),
            instances: self.instances.len(),
            lambdas: self.lambdas.len(),
            kept_types: self.kept_types.len(),
            kept_cases: self.kept_cases.len(),
            named_functions: self.named_functions.len(),
            named_at: self.named_at.len(),
            called_as: self.called_as.len(),
            fitted: self.fitted.len(),
            holding: self.holding.len(),
            tested: self.tested.len(),
            agreements: self.agreements.len(),
            invariants: self.invariants.len(),
            given_as_limit: self.given_as_limit.len(),
        }
    }

    fn restore(&mut self, saved: Saved) {
        self.without_added(saved.added);
        self.unusable = saved.unusable;
        self.choices = saved.choices;
    }

    fn without_added(&mut self, saved: Added) {
        self.out.truncate(saved.out);
        self.instances.truncate(saved.instances);
        self.lambdas.truncate(saved.lambdas);
        self.kept_types.truncate(saved.kept_types);
        self.kept_cases.truncate(saved.kept_cases);
        self.named_functions.truncate(saved.named_functions);
        self.named_at.truncate(saved.named_at);
        self.called_as.truncate(saved.called_as);
        self.fitted.truncate(saved.fitted);
        self.holding.truncate(saved.holding);
        self.tested.truncate(saved.tested);
        self.agreements.truncate(saved.agreements);
        self.invariants.truncate(saved.invariants);
        self.given_as_limit.truncate(saved.given_as_limit);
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
                        name = constant_text(&function.name.text)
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
            params.push((param.name.text.as_str(), ty));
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
        self.unlisted.clear();
        self.read_names.clear();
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
            known: Known::default(),
            tried: HashMap::new(),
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
            self.resolve(written)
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
                let expr = self.rule(cx, &scope, e);
                self.sites.push(name.span);
                let site = self.sites.len() - 1;
                ensures.push(expr.map(|expr| crate::run::Ensures {
                    name: name.text.clone(),
                    expr,
                    site,
                }));
            }
            scope.params.pop();
        }
        self.promises = !ensures.is_empty();
        let mut first: HashMap<&str, Span> = body
            .params
            .iter()
            .map(|p| (p.name.text.as_str(), p.name.span))
            .collect();
        let mut let_types: Vec<Option<Ty>> = Vec::new();
        // A parameter that may hold an aggregate is a `let` of the body: an
        // action changes what it holds here, not what the caller has.
        let mut kept = Vec::new();
        for (k, (name, ty)) in scope.params.iter_mut().enumerate() {
            if ty.as_ref().is_some_and(|ty| self.has_aggregate(ty)) {
                let (slot, value) = (scope.lets.len(), Expr::Param(k));
                scope.lets.push((std::mem::take(name), ty.clone()));
                let_types.push(ty.clone());
                kept.push(Stmt::Let { slot, value });
            }
        }
        self.calling = Some((command.name.text.clone(), path.to_string()));
        let mut typed = self.block(
            cx,
            &mut scope,
            &mut first,
            &mut let_types,
            result.as_ref(),
            &body.body,
        );
        if let Some(typed) = &mut typed {
            typed.splice(0..0, kept);
        }
        self.calling = None;
        self.promises = false;
        for (slot, aggregate) in std::mem::take(&mut self.unlisted) {
            let_types[slot] = aggregate
                .clone()
                .map(|a| Ty::List(Box::new(Ty::Aggregate(a))));
            if let (Some(body), Some(aggregate)) = (&mut typed, aggregate) {
                stores::now_listed(body, slot, &aggregate);
            }
        }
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
            new: Vec::new(),
            given: Vec::new(),
            as_written: None,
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
            fails: Vec::new(),
            pasted: Vec::new(),
            read_names: std::mem::take(&mut self.read_names),
            declared: None,
            role: Role::Plain,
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
            outcomes: None,
        }
    }

    /// Whether `e` is a call of a command: a call by a name that is a
    /// command and no function that the file sees (SPEC.md §7.52.3).
    fn is_command_call(&self, scope: &Scope<'_>, e: &ValueExpr) -> bool {
        matches!(&e.ungrouped().kind, ValueExprKind::Call { name, .. }
            if self.means_command(scope, &name.text))
    }

    /// Whether a call by `name` is of a command.
    fn means_command(&self, scope: &Scope<'_>, name: &str) -> bool {
        self.commands.contains_key(name)
            && (!crate::names::is_library_function(name)
                || self.names().is_command(scope.path, name))
    }

    fn command_in_function(&mut self, path: &str, name: &Name) {
        self.report(
            Diagnostic::new(
                Code::EffectInFunction,
                path,
                name.span,
                format!(
                    "`{}` is a command, and functions are pure: call it from a command",
                    name.text
                ),
            )
            .with_expected("a command")
            .with_found(format!("command {}", name.text)),
        );
    }

    /// A step in what only computes, though it is written in a command
    /// (SPEC.md §7.26.4): everywhere else each step is in front of its
    /// statement by now (`crate::steps`).
    fn only_computes(&mut self, path: &str, span: Span, step: &str, found: String) {
        self.report(
            Diagnostic::new(
                Code::EffectInFunction,
                path,
                span,
                format!(
                    "a `lambda`, an invariant and what `ensures` promises only compute, and \
                     `{step}` does more: call it in a line before, and keep what it gives in a \
                     `let`"
                ),
            )
            .with_expected("a name, or a call of a function")
            .with_found(found),
        );
    }

    /// A call of a command, on its own or `named`, by a `let` (SPEC.md
    /// §7.52.3): its arguments and the type of the value it gives; `None` when it is reported.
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
            self.command_in_function(scope.path, name);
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
                Some(ty) => {
                    let given = self.check(cx, scope, arg, ty).expr?;
                    // Where an aggregate is given away (`crate::held`), or an
                    // entity (`crate::belongs`).
                    Some(match given {
                        Expr::At { .. } => given,
                        given if self.has_own(ty) => self.at(arg.span, given),
                        given => given,
                    })
                }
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
    /// at the first call of each (SPEC.md §7.52.4).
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
    }

    /// Whether `e` is a call of an operation of an effect: a constructor's,
    /// written the same way, is a function's (SPEC.md §7.25.1).
    fn is_operation(&self, e: &ValueExpr) -> bool {
        matches!(&e.ungrouped().kind, ValueExprKind::Operation { effect, .. }
            if !self.is_aggregate(&effect.text) && !self.is_entity(&effect.text))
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
        // Which aggregate one of a store is of, its call says (SPEC.md
        // §7.28.3).
        if self.library.is_store(&effect.text) {
            self.store_operation(path, effect, name);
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
        // A constructor's is a function's.
        let kind = self.is_operation(e).then_some(&e.kind);
        let Some(ValueExprKind::Operation {
            effect,
            name,
            args,
            close,
        }) = kind
        else {
            // A value that nothing uses (SPEC.md §7.17.2).
            if let Some(ty) = self.infer(cx, scope, e, false).ty {
                self.report(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        scope.path,
                        e.span,
                        "this call gives a value that nothing uses; name it with `let`, or give \
                         it back with `return`",
                    )
                    .with_expected("a call that gives nothing")
                    .with_found(format!("`{}`", ty_text(&ty))),
                );
            }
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

    /// Whether `e` is a call of an operation of a store.
    fn of_a_store(&self, e: &ValueExpr) -> bool {
        matches!(&e.ungrouped().kind, ValueExprKind::Operation { effect, .. }
            if self.library.is_store(&effect.text))
    }

    /// A call of a command or of an operation that gives a value, but for a
    /// store's: the statement that puts the value in `slot`, and its type
    /// (SPEC.md §7.26.4, §7.52.3).
    fn answer(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        slot: usize,
    ) -> Option<(Stmt, Ty)> {
        if self.is_command_call(scope, e) {
            let (command, args, ty) = self.command_call(cx, scope, e, true)?;
            let slot = Some(slot);
            return Some((
                Stmt::Command {
                    slot,
                    command,
                    args,
                    at: self.site(e.ungrouped().span),
                    near: Near::default(),
                },
                ty?,
            ));
        }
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
        let question = args.pop()?;
        Some((Stmt::Ask { slot, question }, result.clone()))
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
                    format!("`{}` is already a parameter or a `let` here", name.text),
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
        let mut out = Some(Vec::new());
        let push = |out: &mut Option<Vec<Stmt>>, stmt: Option<Stmt>| match (out.as_mut(), stmt) {
            (Some(list), Some(stmt)) => list.push(stmt),
            _ => *out = None,
        };
        // `let a, b := x, y` is a `let` for each, with no name in scope
        // before the last value (SPEC.md §7.17.2).
        let lines = block.iter().flat_map(|statement| match statement {
            Statement::LetMany(lets) => &lets[..],
            one => std::slice::from_ref(one),
        });
        let goes_on: Vec<bool> = block
            .iter()
            .flat_map(|statement| match statement {
                Statement::LetMany(lets) => (0..lets.len()).map(|i| i > 0).collect(),
                _ => vec![false],
            })
            .collect();
        let mut hidden: Vec<(usize, &'a str)> = Vec::new();
        let mut seen = start;
        let mut lent: Option<(usize, usize, bool)> = None;
        // It holds the one that was worked on from there on.
        let put_back = |scope: &mut Scope<'a>, lent: (usize, usize, bool)| {
            let (slot, own, stays) = lent;
            scope.lets[slot].0 = std::mem::take(&mut scope.lets[own].0);
            let value = Expr::Some(Box::new(Expr::Let(own)));
            stays.then_some(Stmt::Let { slot, value })
        };
        // The slot of what the line before worked on, which changed.
        let mut worked: Option<usize> = None;
        for (statement, goes_on) in lines.zip(goes_on) {
            if let Some(slot) = worked.take() {
                scope.known.forget(slot, &[]);
            }
            if let Some(back) = lent.take().and_then(|lent| put_back(scope, lent)) {
                push(&mut out, Some(back));
            }
            if goes_on {
                for (slot, (name, _)) in scope.lets.iter_mut().enumerate().skip(seen) {
                    if !steps::is_made(name) {
                        hidden.push((slot, std::mem::take(name)));
                    }
                }
            } else {
                for (slot, name) in hidden.drain(..) {
                    scope.lets[slot].0 = name;
                }
            }
            seen = scope.lets.len();
            // What a line of an action does to the aggregate: a loop over
            // an owned list, another action.
            let own = match statement {
                Statement::ForList {
                    name,
                    list,
                    invariants,
                    body,
                } => self.each_owned(cx, scope, first, let_types, name, list, invariants, body),
                Statement::Do(call)
                    if !matches!(call.ungrouped().kind, ValueExprKind::Try { .. }) =>
                {
                    self.own_call(cx, scope, let_types, call)
                }
                _ => None,
            };
            if let Some(made) = own {
                match made {
                    Some(made) => made.into_iter().for_each(|s| push(&mut out, Some(s))),
                    None => out = None,
                }
                continue;
            }
            // What an `Option` that is known to hold an aggregate holds is
            // worked on in a slot of its own (SPEC.md §7.27.4, §7.28.2).
            if let Some((name, slot, inner)) = self.held_option(scope, statement) {
                let own = scope.lets.len();
                let value = Expr::Held(Box::new(Expr::Let(slot)));
                scope.lets[slot].0 = "";
                scope.lets.push((name, Some(inner.clone())));
                let copied = scope.known.copied(&value, &Expr::Let(own), &|_| false);
                scope.known.tell(&copied);
                scope.known.forget_held(slot);
                lent = Some((slot, own, self.stays(&inner, statement)));
                let_types.push(Some(inner));
                push(&mut out, Some(Stmt::Let { slot: own, value }));
            }
            if self.effects.is_some() {
                worked = (steps::worked_on(statement, self.identifies(scope.path)))
                    .and_then(|name| scope.named(name))
                    .and_then(|(place, _)| match place {
                        Place::Let(slot) => Some(slot),
                        Place::Param(_) => None,
                    });
            }
            match statement {
                // A call of a command (SPEC.md §7.52.3).
                Statement::Do(value)
                    if matches!(value.ungrouped().kind, ValueExprKind::Try { .. }) =>
                {
                    let of = value.ungrouped();
                    self.tried_as_value(scope.path, of.span, "try".to_string());
                    self.infer(cx, scope, value, true);
                    out = None;
                }
                Statement::Do(value) if self.is_command_call(scope, value) => {
                    let call = self.command_call(cx, scope, value, false);
                    let at = self.site(value.ungrouped().span);
                    push(
                        &mut out,
                        call.map(|(command, args, _)| Stmt::Command {
                            slot: None,
                            command,
                            args,
                            at,
                            near: Near::default(),
                        }),
                    );
                }
                Statement::Let { name, value, .. }
                    if self.is_operation(value) && !self.of_a_store(value)
                        || self.is_command_call(scope, value) =>
                {
                    let slot = scope.lets.len();
                    let made = self.answer(cx, scope, value, slot);
                    self.fresh_name(scope, first, name);
                    let (stmt, ty) = made.unzip();
                    scope.lets.push((name.text.as_str(), ty.clone()));
                    let_types.push(ty);
                    push(&mut out, stmt);
                }
                Statement::Do(value) => {
                    // An action, `insert`, or another operation (SPEC.md
                    // §7.26.4, §7.28.2, §7.28.3).
                    let statements = match &value.ungrouped().kind {
                        ValueExprKind::FieldCall { of, .. }
                            if !matches!(self.peek(cx, scope, of), Some(Ty::ValueRef(_))) =>
                        {
                            self.action_call(cx, scope, value).map(|s| vec![s])
                        }
                        ValueExprKind::Operation { effect, .. }
                            if self.library.is_store(&effect.text) =>
                        {
                            self.store_statement(cx, scope, value).map(|s| vec![s])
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
                    let slot = scope.lets.len();
                    let names = (&mut *first, &mut *let_types);
                    let start = name.span.start;
                    let (kept, body) = self.rounds(scope, names, start, body, |c, scope, names| {
                        let kept = c.loop_invariants(cx, scope, invariants);
                        c.fresh_name(scope, names.0, name);
                        scope.lets.push((name.text.as_str(), element.clone()));
                        names.1.push(element.clone());
                        let body = c.block(cx, scope, names.0, names.1, result, body);
                        (kept, body)
                    });
                    first.remove(name.text.as_str());
                    scope.lets[slot].0 = "";
                    let read = (|| {
                        let item = self.at(
                            list.span,
                            Expr::ListAt {
                                element: element.clone()?.erased(),
                                of: Box::new(items.clone()?),
                                position: Box::new(Expr::Let(position)),
                                written: Places::default(),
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
                                    written: Written::default(),
                                },
                                invariants: kept?,
                                keeps: Vec::new(),
                                written: scope.looped(name, slot),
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
                                "`repeat` may not end, and only a command may go on without an \
                                 end; use `for each` here",
                            )
                            .with_expected("a statement that ends: `for each`, `if`, `let`")
                            .with_found("repeat"),
                        );
                    }
                    let names = (&mut *first, &mut *let_types);
                    let body = self.rounds(scope, names, span.start, body, |c, scope, names| {
                        c.block(cx, scope, names.0, names.1, result, body)
                    });
                    if self.effects.is_some()
                        && let Some(body) = &body
                        && !self.round_waits(body)
                    {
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
                    push(&mut out, body.map(|body| Stmt::Repeat { body }));
                }
                Statement::Stop(_) => {
                    self.stopped.push(scope.here());
                    push(&mut out, Some(Stmt::Stop))
                }
                Statement::Fail { span, value } => {
                    match self.fail_statement(cx, scope, let_types, *span, value) {
                        Some(made) => made.into_iter().for_each(|s| push(&mut out, Some(s))),
                        None => out = None,
                    }
                }
                Statement::Try {
                    span,
                    name,
                    ty,
                    call,
                } => {
                    let written = ty.as_ref();
                    match self.try_statement(
                        cx, scope, first, let_types, *span, name, written, call, block,
                    ) {
                        Some(made) => made.into_iter().for_each(|s| push(&mut out, Some(s))),
                        None => out = None,
                    }
                }
                Statement::Defer { span, call } => {
                    let stmt = self.deferred(cx, scope, *span, call);
                    push(&mut out, stmt);
                }
                Statement::When {
                    span,
                    subject,
                    arms,
                } => match self.when(cx, scope, first, let_types, result, *span, subject, arms) {
                    Some(made) => made.into_iter().for_each(|s| push(&mut out, Some(s))),
                    None => out = None,
                },
                Statement::Assign { place, value } => {
                    let (place, value) = (std::slice::from_ref(place), std::slice::from_ref(value));
                    match self.assign(cx, scope, let_types, place, value) {
                        Some(made) => made.into_iter().for_each(|s| push(&mut out, Some(s))),
                        None => out = None,
                    }
                }
                Statement::AssignMany { places, values } => {
                    match self.assign(cx, scope, let_types, places, values) {
                        Some(made) => made.into_iter().for_each(|s| push(&mut out, Some(s))),
                        None => out = None,
                    }
                }
                Statement::LetMany(_) => unreachable!("taken apart above"),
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
                    let names = (&mut *first, &mut *let_types);
                    let start = name.span.start;
                    let (kept, body) = self.rounds(scope, names, start, body, |c, scope, names| {
                        let kept = c.loop_invariants(cx, scope, invariants);
                        let body = c.block(cx, scope, names.0, names.1, result, body);
                        (kept, body)
                    });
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
                                keeps: Vec::new(),
                                written: scope.looped(name, slot),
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
                            if name.text == crate::standard::IDENTIFY)
                        && self.identifies(scope.path);
                    if identifies {
                        let slot = scope.lets.len();
                        let (stmt, ty) =
                            self.identify_let(cx, scope, value, declared.clone(), slot);
                        self.fresh_name(scope, first, name);
                        if var {
                            scope.vars.insert(slot);
                        }
                        scope.lets.push((name.text.as_str(), ty.clone()));
                        let_types.push(ty);
                        push(&mut out, stmt);
                        continue;
                    }
                    if let ValueExprKind::Operation { effect, .. } = &value.ungrouped().kind
                        && self.library.is_store(&effect.text)
                    {
                        let slot = scope.lets.len();
                        let (stmt, ty) = self.store_let(cx, scope, value, declared.clone(), slot);
                        // A `let` says its type itself.
                        if !steps::is_made(&name.text) && self.unlisted.remove(&slot).is_some() {
                            self.report(stores::which_aggregates(scope.path, value.span));
                            out = None;
                        }
                        self.fresh_name(scope, first, name);
                        if var {
                            scope.vars.insert(slot);
                        }
                        scope.lets.push((name.text.as_str(), ty.clone()));
                        let_types.push(ty);
                        push(&mut out, stmt);
                        continue;
                    }
                    // `let gone := order.purge()` (SPEC.md §7.16.3).
                    if let ValueExprKind::FieldCall { of, field, .. } = &value.ungrouped().kind
                        && let Some(Ty::Aggregate(aggregate)) = self.peek(cx, scope, of)
                        && self.is_deletion(&aggregate, &field.text)
                    {
                        let act = self.deletion_let(cx, scope, value, declared);
                        self.fresh_name(scope, first, name);
                        let slot = scope.lets.len();
                        if var {
                            scope.vars.insert(slot);
                        }
                        let ty = act.is_some().then_some(Ty::Deleted(aggregate));
                        scope.lets.push((name.text.as_str(), ty.clone()));
                        let_types.push(ty);
                        // It is the aggregate as it was, for the store to
                        // find.
                        if let Some((act, of)) = act {
                            let value = Expr::Let(of);
                            push(&mut out, Some(Stmt::Let { slot, value }));
                            push(&mut out, Some(act));
                        } else {
                            out = None;
                        }
                        continue;
                    }
                    let typed = match &declared {
                        None => self.expr(cx, scope, value, Expect::Free),
                        Some(Some(ty)) => self.expr(cx, scope, value, Expect::Type(ty)),
                        Some(None) => self.expr(cx, scope, value, Expect::Unknown),
                    };
                    // A name of a type that did not resolve has no type.
                    let typed = match &declared {
                        Some(None) => Typed::failed(),
                        // One that did is what it holds, also where the value
                        // has a report.
                        Some(Some(ty)) if typed.ty.is_none() => Typed::of(ty.clone(), None),
                        _ => typed,
                    };
                    self.fresh_name(scope, first, name);
                    // A let that repeats a name is still in scope under its
                    // slot, so that later lets keep their slots.
                    let slot = scope.lets.len();
                    if matches!(statement, Statement::Var { .. }) {
                        scope.vars.insert(slot);
                    }
                    self.put_in(scope, slot, typed.expr.as_ref());
                    let held = self.effects.is_some()
                        && !steps::is_computed(&name.text)
                        && matches!(typed.ty, Some(Ty::Aggregate(_) | Ty::Unidentified(_)));
                    let site = held.then(|| self.site(value.span));
                    scope.lets.push((name.text.as_str(), typed.ty.clone()));
                    let_types.push(typed.ty);
                    push(
                        &mut out,
                        typed.expr.map(|value| match site {
                            Some(site) => Stmt::Make { slot, value, site },
                            None => Stmt::Let { slot, value },
                        }),
                    );
                }
                Statement::If {
                    cond,
                    then,
                    otherwise,
                    ..
                } => {
                    let cond = self.expr(cx, scope, cond, Expect::Type(&Ty::Bool)).expr;
                    let said = self.said(scope, cond.as_ref());
                    let then_returns = returns(then);
                    let else_returns = otherwise.as_deref().is_some_and(returns);
                    let before = scope.here();
                    scope.known.tell(&said.yes);
                    let then = self.block(cx, scope, first, let_types, result, then);
                    let after_then = scope.here();
                    scope.go_on(before);
                    scope.known.tell(&said.no);
                    let otherwise = match otherwise {
                        Some(block) => self.block(cx, scope, first, let_types, result, block),
                        None => Some(Vec::new()),
                    };
                    match (then_returns, else_returns) {
                        (true, false) => {}
                        (false, true) => scope.go_on(after_then),
                        _ => scope.or(&after_then),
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
                Statement::Return(value) if self.returns_another(scope, value) => {
                    for part in value.ungrouped().parts() {
                        self.without_place(cx, scope, part);
                    }
                    out = None;
                }
                Statement::Return(value) => {
                    let expect = match result {
                        Some(ty) => Expect::Type(ty),
                        None => Expect::Unknown,
                    };
                    let before = self.out.len();
                    let typed = self.expr(cx, scope, value, expect);
                    match result {
                        Some(_) => self.returns_both(cx, scope, value, before),
                        None if self.returned.is_none() => self.returned = typed.ty,
                        None => {}
                    }
                    let made = typed
                        .expr
                        .map(|e| self.made(scope, let_types, (value.span, result), e));
                    match (out.as_mut(), made) {
                        (Some(out), Some(mut made)) => {
                            // What is promised is proved of it here (SPEC.md §7.43.3).
                            if self.promises
                                && let Some(Stmt::Return(given)) = made.last_mut()
                                && !matches!(given, Expr::At { .. })
                            {
                                let of = std::mem::replace(given, Expr::Bool(true));
                                *given = self.at(value.span, of);
                            }
                            out.extend(made);
                        }
                        _ => out = None,
                    }
                }
            }
        }
        if let Some(back) = lent.take().and_then(|lent| put_back(scope, lent)) {
            push(&mut out, Some(back));
        }
        if let Some(slot) = worked {
            scope.known.forget(slot, &[]);
        }
        Self::leave(scope, entered);
        // The lets of the block are out of scope; their names are free
        // again.
        for (slot, name) in hidden {
            scope.lets[slot].0 = name;
        }
        // What a step gave is read after an `if` it is in (`crate::steps`).
        for (name, _) in &mut scope.lets[start..] {
            if !steps::is_made(name) {
                first.remove(*name);
                *name = "";
            }
        }
        out
    }

    /// The name of an `Option` that is known to hold an aggregate, where the
    /// statement works on that one: its slot, and the type of what it holds.
    fn held_option(
        &self,
        scope: &Scope<'a>,
        statement: &Statement,
    ) -> Option<(&'a str, usize, Ty)> {
        self.effects.as_ref()?;
        let (place, ty) = scope.named(steps::worked_on(statement, self.identifies(scope.path))?)?;
        match (place, ty) {
            (Place::Let(slot), Some(Ty::Option(inner)))
                if scope.known.one(&place.expr()) == Some(1)
                    && matches!(*inner, Ty::Aggregate(_) | Ty::Unidentified(_)) =>
            {
                Some((scope.lets[slot].0, slot, *inner))
            }
            _ => None,
        }
    }

    /// Whether the aggregate of type `ty` that the statement works on is
    /// there after it: it is not when it is deleted or becomes another.
    fn stays(&self, ty: &Ty, statement: &Statement) -> bool {
        let (Statement::Do(e)
        | Statement::Let { value: e, .. }
        | Statement::Var { value: e, .. }
        | Statement::Try { call: e, .. }) = statement
        else {
            return false;
        };
        match (&e.ungrouped().kind, ty) {
            (ValueExprKind::FieldCall { field, .. }, Ty::Aggregate(of)) => {
                !self.is_deletion(of, &field.text)
            }
            (_, ty) => matches!(ty, Ty::Aggregate(_)),
        }
    }

    /// The invariants of a loop (SPEC.md §7.19.7): `Bool` expressions over
    /// what is in scope at the loop, with unique names.
    fn loop_invariants(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'a>,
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
            let expr = self.rule(cx, scope, e);
            self.sites.push(invariant.span);
            let site = self.sites.len() - 1;
            match (kept.as_mut(), expr) {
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
    /// `list[identity]` (SPEC.md §7.14.3): the entity of the list with that
    /// identity, which the proofs show there is, as for `at`.
    fn entity_with(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        of: &ValueExpr,
        key: &ValueExpr,
        quiet: bool,
    ) -> Typed {
        let list = self.infer(cx, scope, of, quiet);
        let found = list.ty.as_ref().and_then(|ty| self.entities_by(ty));
        let Some((entity, identity, ty)) = found else {
            if let Some(ty) = &list.ty {
                let found = format!("`{}`", ty_text(ty));
                self.type_mismatch(scope, of, "a list of entities", &found);
            }
            self.infer(cx, scope, key, true);
            return Typed::failed();
        };
        let key = self.check(cx, scope, key, &ty).expr;
        let element = Ty::EntityRef(entity.clone());
        let found = (list.expr.zip(key)).map(|(of, key)| {
            if of.still() {
                return self.at(e.span, by_identity(&entity, identity, of, key));
            }
            let key = key.map_params(&|p| p + 1);
            let read = by_identity(&entity, identity, Expr::Param(0), key);
            Expr::Once {
                ty: Ty::List(Box::new(Ty::EntityRef(entity.clone()))),
                of: Box::new(of),
                item: Box::new(self.at(e.span, read)),
            }
        });
        Typed::of(element, found)
    }

    /// The entity that `ty` is a list of, the index of its identity among
    /// its fields, and the type of that.
    fn entities_by(&self, ty: &Ty) -> Option<(String, usize, Ty)> {
        let Ty::List(element) = ty.plain() else {
            return None;
        };
        let Ty::EntityRef(entity) = element.as_ref() else {
            return None;
        };
        let decl = self.decl_of(entity)?;
        let identity = decl.fields.iter().position(|f| f.identity.is_some())?;
        let base = Box::new(self.resolve(&decl.fields[identity].ty)?);
        let entity = entity.clone();
        Some((entity.clone(), identity, Ty::Identity { entity, base }))
    }

    /// The value of the name at `span`. Of what may hold an aggregate in a
    /// command, the place is kept: whether it still is the one to use, all
    /// of the body says ([`crate::held`]).
    fn read(&mut self, span: Span, name: &str, place: Place, ty: Option<&Ty>) -> Expr {
        match (place, ty) {
            (Place::Let(_), Some(ty)) if self.effects.is_some() && self.has_aggregate(ty) => {
                let read = self.at(span, place.expr());
                self.read_names
                    .insert(self.sites.len() - 1, steps::called(name));
                read
            }
            _ => place.expr(),
        }
    }

    /// The place of the operator at `span`.
    fn written(&mut self, span: Span) -> Written {
        self.sites.push(span);
        Written(Some(self.sites.len() - 1))
    }

    /// The places of parts written at `spans`.
    fn places(&mut self, spans: impl IntoIterator<Item = Span>) -> Places {
        let first = self.sites.len();
        self.sites.extend(spans);
        Places((first..self.sites.len()).collect())
    }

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
                known: Known::default(),
                tried: HashMap::new(),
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
                known: Known::default(),
                tried: HashMap::new(),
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
                    known: Known::default(),
                    tried: HashMap::new(),
                    fields: None,
                    acting: None,
                    functions: Vec::new(),
                };
                self.sites.clear();
                self.refine_sites.clear();
                let before = self.out.len();
                let expr = self.rule(cx, &side_scope, &invariant.expr);
                if expr.is_none() {
                    self.unread(before, side_path, &invariant.name);
                }
                if let (Some(expr), true) = (expr, self.out.len() == before) {
                    self.invariants.push(crate::run::Invariant {
                        value: self.value_index(&name.text),
                        refinement: false,
                        refined: crate::run::Refined {
                            sites: std::mem::take(&mut self.refine_sites),
                            ..Default::default()
                        },
                        name: format!("{side}.{}", invariant.name.text),
                        expr,
                        at: invariant.name.span,
                        from_side: true,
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
            let expr = self.rule(cx, &scope, &invariant.expr);
            if expr.is_none() {
                self.unread(before, path, &invariant.name);
            }
            if let (Some(expr), true, false, true) = (
                expr,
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
                    at: invariant.name.span,
                    from_side: false,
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
        let ask = self.ask_whether_there(e, expected, found);
        self.report(
            Diagnostic::new(
                Code::TypeMismatch,
                scope.path,
                e.span,
                format!("expected {expected}, found {found}{ask}"),
            )
            .with_expected(expected.trim_matches('`'))
            .with_found(found.trim_matches('`')),
        );
    }

    /// Makes an expression of type `found` fit `expected`, where it can be read
    /// as that (SPEC.md §7.63.1).
    fn coerce(&mut self, scope: &Scope<'_>, e: &ValueExpr, typed: Typed, expected: &Ty) -> Typed {
        let Some(found) = &typed.ty else {
            return Typed::failed();
        };
        if let Some(way) = self.way(found, expected) {
            return self.taken(scope.path, e.span, typed.expr, &way, expected);
        }
        let mut target = expected;
        while let Ty::Option(inner) = target {
            target = inner;
        }
        let note = siblings(found, expected)
            .map(|s| sibling_note(&s))
            .or_else(|| identity_note(found, expected))
            .or_else(|| self.cases_note(found, target));
        let expected = format!("`{}`", ty_text(expected));
        let found = format!("`{}`{}", ty_text(found), note.unwrap_or_default());
        self.type_mismatch(scope, e, &expected, &found);
        Typed::failed()
    }

    /// `of` as a `target`, made as `way` says; without its run form where the
    /// body is only read for every type.
    fn taken(&mut self, path: &str, span: Span, of: Option<Expr>, way: &Way, target: &Ty) -> Typed {
        if self.witnessing.is_some() && self.item_by_item(way) {
            self.no_place(path, span);
        }
        let expr = of
            .filter(|_| self.witnessing.is_none() || !self.remakes(way))
            .map(|of| {
                let place = fitting::Place {
                    path,
                    span,
                    proves: true,
                };
                self.follow(place, way, of)
            });
        Typed::of(target.clone(), expr)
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
        if let Some((symbol, _, operands)) = operator_use(e)
            && self.is_for_siblings(cx, scope, symbol, &operands)
        {
            return None;
        }
        self.infer(cx, scope, left, false);
        self.infer(cx, scope, right, false);
        let expected = format!("`{}` or what it refines", ty_text(&a));
        let found = format!("`{}`{}", ty_text(&b), sibling_note(&s));
        self.type_mismatch(scope, right, &expected, &found);
        Some(Typed::of(Ty::Bool, None))
    }

    /// Whether the program has an operator for just such siblings, or the `<` that
    /// `symbol` stands for (SPEC.md §7.23.4): not one for what both refine.
    fn is_for_siblings(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        operands: &[&ValueExpr],
    ) -> bool {
        let key = match self.operator_for(cx, scope, symbol, operands, None) {
            OperatorUse::Own(key) => Some(key),
            _ => self.uses_own(cx, scope, symbol, operands),
        };
        key.is_some_and(|key| match &cx.signatures[key].params[..] {
            [Some(a), Some(b)] => siblings(a, b).is_some(),
            _ => false,
        })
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
            Expect::Free => self.asked_first(scope, e.span, Typed::known, |c, scope| {
                c.infer(cx, scope, e, false)
            }),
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
        self.asked_first(scope, e.span, Typed::known, |c, scope| {
            let reported = c.out.len();
            let typed = c.in_scope(scope, |c| c.checked(cx, scope, e, expected));
            match c.out.len() == reported {
                true => c.unmade(cx, scope, e, typed),
                false => typed,
            }
        })
    }

    fn checked(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        expected: &Ty,
    ) -> Typed {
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
        if let Some(body) = self.written_in_entia(cx, scope, e, Some(expected)) {
            return self.check(cx, scope, &body, expected);
        }
        let done = |expr: Expr| Typed::of(expected.clone(), Some(expr));
        match (&e.kind, expected) {
            (ValueExprKind::Group(inner), _) => self.check(cx, scope, inner, expected),
            // A function where one is expected (SPEC.md §7.50.2).
            (_, Ty::Function { .. }) => {
                let place = Name {
                    text: ty_text(expected),
                    span: e.span,
                };
                self.kept_value(cx, scope, &place, e, expected)
            }
            (_, Ty::Option(inner)) if self.writes_function(cx, scope, e) => {
                let typed = self.check(cx, scope, e, inner);
                Typed {
                    ty: typed.ty.map(|_| expected.clone()),
                    expr: typed.expr.map(|e| Expr::Some(Box::new(e))),
                }
            }
            // What `try` gives, where a choice of it all is expected
            // (SPEC.md §7.60.4).
            (ValueExprKind::Name(name), _)
                if let Some(tag) = self.is_tried(scope, name)
                    && let Some(choice) = inside_options(expected, &|ty| match ty {
                        Ty::Choice(choice) => Some(choice.clone()),
                        _ => None,
                    }) =>
            {
                let typed = self.tried_as_choice(scope, e, tag, &choice);
                self.coerce(scope, e, typed, expected)
            }
            // The place says which aggregates `FileDb.all()` gives (SPEC.md
            // §7.28.3).
            (ValueExprKind::Name(name), _)
                if let Some((Place::Let(slot), _)) = scope.named(name)
                    && self.unlisted.contains_key(&slot)
                    && let Some(aggregate) = inside_options(expected, &|ty| match ty {
                        Ty::List(of) => whole_aggregate(of),
                        _ => None,
                    }) =>
            {
                self.unlisted.insert(slot, Some(aggregate.clone()));
                let ty = Ty::List(Box::new(Ty::Aggregate(aggregate)));
                self.coerce(scope, e, Typed::of(ty, Some(Expr::Let(slot))), expected)
            }
            // Each side of an `else` is read as the place asks (SPEC.md
            // §7.27.8).
            (ValueExprKind::Else { of, otherwise }, _)
                if self.else_as(cx, scope, of, otherwise, expected) =>
            {
                let keep = self.keeps_option(cx, scope, otherwise);
                // Where the place asks for an option, this is what one holds.
                if let Ty::Option(inner) = expected
                    && !keep
                    && !matches!(self.peek(cx, scope, of), Some(Ty::Option(held))
                        if matches!(*held, Ty::Option(_)))
                {
                    let typed = self.check(cx, scope, e, inner);
                    return self.coerce(scope, e, typed, expected);
                }
                let whole = match keep {
                    true => expected.clone(),
                    false => Ty::Option(Box::new(expected.clone())),
                };
                let of = self.check(cx, scope, of, &whole);
                let otherwise = self.check(cx, scope, otherwise, expected);
                match (of.expr, otherwise.expr) {
                    (Some(of), Some(otherwise)) => done(Expr::Else {
                        of: Box::new(of),
                        otherwise: Box::new(otherwise),
                        keep,
                    }),
                    _ => Typed::of(expected.clone(), None),
                }
            }
            // What does not say of which case of a choice it is (SPEC.md
            // §7.29.4).
            _ if let Some((choice, cases)) = self.case_meant(cx, scope, e, expected) => {
                let [case] = &cases[..] else {
                    let found = match self.peek(cx, scope, e) {
                        Some(ty) => format!("`{}`", ty_text(&ty)),
                        None => describe(e).to_string(),
                    };
                    let found = format!("{found}{}", several_cases(&cases));
                    self.type_mismatch(scope, e, &format!("`{}`", ty_text(expected)), &found);
                    return Typed::failed();
                };
                let typed = self.expr(cx, scope, e, Expect::Type(case));
                let typed = self.coerce(scope, e, typed, &choice);
                self.coerce(scope, e, typed, expected)
            }
            // A state, where its `state` is expected (SPEC.md §7.1.3).
            _ if let Some((state, held)) = self.written_state(scope, e, expected) => {
                let typed = self.infer(cx, scope, &held, false);
                let ty = Ty::Choice(state.clone());
                let typed = self.coerce(scope, e, typed, &ty);
                self.coerce(scope, e, typed, expected)
            }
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
                    ..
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
            // A literal, arithmetic or a function for a refinement: read as the base,
            // then proved to meet the refinement (SPEC.md §7.23.3).
            (_, Ty::Refined { .. })
                if flexible(e)
                    || self.function_for(cx, scope, e, expected)
                    || (matches!(
                        &e.kind,
                        ValueExprKind::Unary {
                            op: UnaryOp::Neg,
                            ..
                        } | ValueExprKind::Binary {
                            op: BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul,
                            ..
                        }
                    ) && !self.uses_operator(cx, scope, e, Some(expected))) =>
            {
                let plain = expected.plain().clone();
                let typed = self.check(cx, scope, e, &plain);
                // One that is only compared has nothing to keep.
                if self.literal_compared(scope.path, e.span) {
                    return Typed {
                        ty: typed.ty.map(|_| expected.clone()),
                        expr: typed.expr,
                    };
                }
                // None where what it refines is no value (`E0260`).
                let Some(steps) = self.narrowing(&plain, expected) else {
                    return Typed::failed();
                };
                let expr = typed.expr.map(|of| self.refine(e.span, of, steps));
                Typed {
                    ty: typed.ty.map(|_| expected.clone()),
                    expr,
                }
            }
            // A literal for an identity is read as its base (SPEC.md
            // §7.14.9); no other expression of the base becomes one.
            (_, Ty::Identity { base, .. }) if one_literal(e) => {
                if let Some(name) = self.identity_of_parameter(expected) {
                    self.identity_not_known(scope.path, e.span, name);
                    return Typed::failed();
                }
                let held = match self.literal_compared(scope.path, e.span) {
                    true => read_as(base),
                    false => (**base).clone(),
                };
                let typed = self.check(cx, scope, e, &held);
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
                    done(Expr::Text(one_way(text)))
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
                let spans = items.iter().map(|item| item.span);
                let items: Vec<Typed> = items
                    .iter()
                    .map(|item| self.check(cx, scope, item, element))
                    .collect();
                let written = self.places(spans);
                let exprs: Option<Vec<Expr>> = items.into_iter().map(|t| t.expr).collect();
                Typed::of(
                    expected.clone(),
                    exprs.map(|items| Expr::List {
                        element: element.erased(),
                        items,
                        written,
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
            ) if !self.uses_operator(cx, scope, e, Some(expected))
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
                        written: self.written(*op_span),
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
            ) if !self.uses_operator(cx, scope, e, Some(expected))
                && let Some(Intrinsic::Arith { op: arith_op, dec }) = self
                    .library
                    .intrinsic(op.text(), &[expected.clone(), expected.clone()]) =>
            {
                let both = [expected.clone(), expected.clone()];
                self.chose_standard(scope.path, *op_span, op.text(), &both);
                let op = arith_op;
                let left = self.check(cx, scope, left, expected);
                let right = self.check(cx, scope, right, expected);
                Typed::of(
                    expected.clone(),
                    arith(op, dec, left.expr, right.expr, self.written(*op_span)),
                )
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
                let typed = self.infer_for(cx, scope, e, expected);
                self.coerce(scope, e, typed, expected)
            }
        }
    }

    /// `e` where its place asks for `asked`, which says what a type parameter of
    /// a call stands for when the arguments do not (SPEC.md §7.22.4).
    fn infer_for(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        asked: &Ty,
    ) -> Typed {
        self.asked = Some((e.span, asked.clone()));
        let typed = self.infer(cx, scope, e, false);
        self.asked = None;
        typed
    }

    /// Whether a type is a value of the program: what an operator is
    /// declared for (SPEC.md §7.20.3).
    fn own_value(&self, ty: &Ty) -> bool {
        matches!(ty.plain(), Ty::ValueRef(name) if !self.is_shape(name))
    }

    /// Whether `name`, which is no parameter or let, names a field or a
    /// dimension of the aggregate or entity whose rule this is.
    fn reads_own(&self, scope: &Scope<'_>, name: &str) -> bool {
        (scope.fields).is_some_and(|owner| self.has_part(owner, name))
    }

    /// The condition `e`, read where `facts` hold.
    fn checked_where(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        facts: &[known::Fact],
    ) -> Typed {
        if facts.is_empty() {
            return self.check(cx, scope, e, &Ty::Bool);
        }
        let mut there = scope.clone();
        there.known.tell(facts);
        self.check(cx, &there, e, &Ty::Bool)
    }

    /// [`Self::peek`], where it was not looked at before.
    fn peeked(&self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr) -> Option<Ty> {
        match &e.kind {
            ValueExprKind::Group(inner) => self.peek(cx, scope, inner),
            // What is known of a call or a constant is known of its type.
            ValueExprKind::Constant { .. } | ValueExprKind::Call { .. }
                if !scope.known.is_empty()
                    && let Some((ty, _)) = self.place_of(cx, scope, e) =>
            {
                Some(ty)
            }
            ValueExprKind::Constant { owner, name } => self.peek_constant(cx, owner.as_ref(), name),
            ValueExprKind::Bool(_) => Some(Ty::Bool),
            ValueExprKind::Is { .. } => Some(Ty::Bool),
            ValueExprKind::Template { .. } => Some(self.structured_string().unwrap_or(Ty::String)),
            ValueExprKind::Name(_) => match self.place_of(cx, scope, e) {
                Some((ty, _)) => Some(ty),
                None => self.function_seen(cx, scope, e),
            },
            ValueExprKind::Lambda { .. } => self.function_seen(cx, scope, e),
            ValueExprKind::Apply { of, .. } => match self.peek(cx, scope, of)?.plain() {
                Ty::Function { result, .. } => Some((**result).clone()),
                _ => None,
            },
            ValueExprKind::Call { name, .. }
                if let Some(result) = self.named_function(cx, scope, name) =>
            {
                Some(result)
            }
            ValueExprKind::Operation { effect, name, .. }
                if self.is_aggregate(&effect.text) || self.is_entity(&effect.text) =>
            {
                self.constructor(&effect.text, &name.text)
                    .and_then(|k| self.gives[k].clone())
            }
            ValueExprKind::Call { name, .. } if scope.function(&name.text).is_some() => {
                scope.function(&name.text).map(|p| p.result.clone())
            }
            ValueExprKind::Call { name, args, .. }
                if self.library.of_list(&name.text)
                    && !self.own(cx, scope, &name.text, args, None) =>
            {
                if let ("append", [list, item]) = (name.text.as_str(), &args[..]) {
                    let element = self.appended(cx, scope, list, item, None)?;
                    return Some(Ty::List(Box::new(element)));
                }
                match (name.text.as_str(), self.peek(cx, scope, args.first()?)?) {
                    ("count", _) => Some(Ty::Int),
                    ("at", Ty::List(element)) => Some(*element),
                    _ => None,
                }
            }
            ValueExprKind::Call { name, args, .. }
                if name.text == "toInt"
                    && self.library.is_function("toInt")
                    && !self.own(cx, scope, &name.text, args, None) =>
            {
                Some(Ty::Int)
            }
            ValueExprKind::Call { name, args, .. }
                if name.text == "isInt"
                    && self.library.is_function("isInt")
                    && !self.own(cx, scope, &name.text, args, None) =>
            {
                Some(Ty::Bool)
            }
            ValueExprKind::Call { name, args, .. }
                if name.text == "length"
                    && self.library.is_function("length")
                    && !self.own(cx, scope, &name.text, args, None) =>
            {
                Some(Ty::Int)
            }
            ValueExprKind::Call { name, args, .. }
                if name.text == "trim"
                    && self.library.is_function("trim")
                    && !self.own(cx, scope, &name.text, args, None) =>
            {
                Some(Ty::String)
            }
            ValueExprKind::Call { name, args, .. }
                if name.text == "remainder"
                    && self.library.is_function("remainder")
                    && !self.own(cx, scope, &name.text, args, None) =>
            {
                Some(Ty::Int)
            }
            ValueExprKind::Call { name, args, .. }
                if !cx.signatures.contains_key(name.text.as_str())
                    || self.limit_asks(&name.text) =>
            {
                self.peek_overload(cx, scope, &name.text, args)
            }
            ValueExprKind::Call { name, args, .. } => {
                let signature = cx.signatures.get(name.text.as_str())?;
                if signature.type_parameters.is_empty() || args.len() != signature.params.len() {
                    return signature.result.clone();
                }
                let args: Vec<&ValueExpr> = args.iter().collect();
                self.given_by(cx, scope, name.text.as_str(), &args)
            }
            ValueExprKind::Record { name, args, .. }
                if let Some(made) = self.makes(name, args.as_deref()) =>
            {
                Some(made)
            }
            ValueExprKind::Record {
                name, args, fields, ..
            } if let Some(generic) = self.generic_value(&name.text) => {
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
            ValueExprKind::Field { .. } | ValueExprKind::Index { .. }
                if let Some((ty, _)) = self.place_of(cx, scope, e) =>
            {
                Some(ty)
            }
            ValueExprKind::Index { of, .. } => match self.peek(cx, scope, of)? {
                Ty::List(element) if matches!(*element, Ty::EntityRef(_)) => Some(*element),
                _ => None,
            },
            // What the function kept in the field gives (SPEC.md §7.50.3).
            ValueExprKind::FieldCall { of, field, .. } => {
                let kept = ValueExpr {
                    kind: ValueExprKind::Field {
                        of: of.clone(),
                        field: field.clone(),
                    },
                    span: e.span,
                };
                match self.peek(cx, scope, &kept)?.plain() {
                    Ty::Function { result, .. } => Some((**result).clone()),
                    _ => None,
                }
            }
            ValueExprKind::Field { of, field } => {
                let of = self.peek(cx, scope, of)?;
                // `id.value` (SPEC.md §7.14.9).
                if let Ty::Identity { base, .. } = &of {
                    let known = self.identity_of_parameter(&of).is_none();
                    return (field.text == IDENTITY_VALUE && known).then(|| (**base).clone());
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
            // It has the type of the right side (SPEC.md §7.27.8).
            ValueExprKind::Else { of, otherwise } => {
                let Ty::Option(inner) = self.peek(cx, scope, of)? else {
                    return self.peek(cx, &scope.asked()?, e);
                };
                let keep = self.keeps_option(cx, scope, otherwise);
                let ty = self.else_type(cx, scope, &inner, otherwise, keep);
                Some(match keep {
                    true => Ty::Option(Box::new(ty)),
                    false => ty,
                })
            }
            ValueExprKind::Binary {
                op: BinaryOp::Equal | BinaryOp::NotEqual,
                ..
            } => Some(Ty::Bool),
            ValueExprKind::Unary { .. } | ValueExprKind::Binary { .. } => {
                let (symbol, _, operands) = operator_use(e)?;
                // Operators come from the base (SPEC.md §7.23.4).
                let types: Vec<Option<Ty>> = operands
                    .iter()
                    .map(|o| self.peek(cx, scope, o).map(|t| t.erased()))
                    .collect();
                // An operator of a type parameter's shape, or one written
                // once for a shape (SPEC.md §7.24).
                let of_values = match types.iter().flatten().any(|t| matches!(t, Ty::ValueRef(_))) {
                    true => types.iter().cloned().collect::<Option<Vec<Ty>>>(),
                    false => None,
                };
                if let Some(result) =
                    Self::asked_gives(self.asked_for(cx, scope, true, symbol, &operands, None))
                {
                    return result;
                }
                match self.operator_for(cx, scope, symbol, &operands, None) {
                    OperatorUse::Own(key) => {
                        return self.given_by(cx, scope, key, &operands);
                    }
                    meant => {
                        if let Some(all) = &of_values
                            && let Some(found) = self.find_operator(cx, symbol, all, 0)
                        {
                            return found.result;
                        }
                        if matches!(meant, OperatorUse::Missing(_))
                            && self.shape_template(cx, scope, symbol, &operands).is_none()
                        {
                            return None;
                        }
                    }
                }
                match symbol {
                    "+" | "-" | "*" => types.into_iter().flatten().next(),
                    _ => Some(Ty::Bool),
                }
            }
            _ => None,
        }
    }

    /// Whether `e` uses an operator of the program, one that it has for other
    /// operands only (SPEC.md §7.20.4) or one that a limit asks for, where its place asks for `asked`.
    fn uses_operator(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        asked: Option<&Ty>,
    ) -> bool {
        operator_use(e).is_some_and(|(symbol, _, operands)| {
            let meant = self.operator_for(cx, scope, symbol, &operands, asked);
            !matches!(meant, OperatorUse::Standard)
                || !(self.asked_for(cx, scope, true, symbol, &operands, asked)).is_empty()
        })
    }

    /// What `symbol` means for these operands: first what the standard library
    /// says of built-in types, then the operator of the program that a call with
    /// them as arguments means, in a place that asks for `asked` (SPEC.md
    /// §7.24.5).
    fn operator_for(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        operands: &[&ValueExpr],
        asked: Option<&Ty>,
    ) -> OperatorUse<'a> {
        let of_as_many = |key: &&str| cx.signatures[*key].params.len() == operands.len();
        if !(cx.overloads.get(symbol)).is_some_and(|own| own.iter().any(of_as_many)) {
            return OperatorUse::Standard;
        }
        if let Some(key) = self.asked_key(cx, scope, symbol, operands) {
            return OperatorUse::Own(key);
        }
        if self.is_built_in(cx, scope, symbol, operands) {
            return self.instead_of_built_in(cx, scope, symbol, operands, asked);
        }
        let meant = self.meant(cx, scope, symbol, operands, asked);
        if self.means_built_in(cx, scope, symbol, operands, &meant) {
            return OperatorUse::Standard;
        }
        match meant {
            Meant::One(key) => OperatorUse::Own(key),
            // It has a meaning without them.
            _ if self.is_derived(cx, scope, symbol, operands) => OperatorUse::Standard,
            Meant::Several(keys) => OperatorUse::Missing(keys),
            // No operator that the file sees could be meant: what it does not see
            // changes nothing (SPEC.md §1.5.3.1).
            Meant::None if !self.sees_operator(cx, scope, symbol, operands.len()) => {
                OperatorUse::Standard
            }
            Meant::None => match (operands.iter()).any(|o| self.is_not_built_in(cx, scope, o)) {
                true => OperatorUse::Missing(Vec::new()),
                false => OperatorUse::Standard,
            },
        }
    }

    /// Whether an operand is of no built-in type with operators.
    fn is_not_built_in(&self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr) -> bool {
        match self.alone(cx, scope, e) {
            Some(ty) => {
                self.own_value(&ty)
                    || matches!(
                        ty.plain(),
                        Ty::List(_)
                            | Ty::Option(_)
                            | Ty::Choice(_)
                            | Ty::EntityRef(_)
                            | Ty::Aggregate(_)
                            | Ty::Function { .. }
                    )
            }
            None => !self.may_be_built_in(cx, scope, e),
        }
    }

    /// Whether the file sees an operator `symbol` of the program with as many
    /// operands.
    fn sees_operator(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        operands: usize,
    ) -> bool {
        (cx.overloads[symbol].iter()).any(|key| {
            !self.of_library(key)
                && cx.signatures[*key].params.len() == operands
                && self.sees(scope.path, key)
        })
    }

    /// Whether `symbol` is the standard library's for operands that do not say so
    /// by themselves: an `and` whose right side its left side makes a `Bool`,
    /// sides of combinations, or the operator that is written once for a shape.
    /// Not where the program has one for them, `meant`, that the file sees, or
    /// where it sees neither.
    fn means_built_in(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        operands: &[&ValueExpr],
        meant: &Meant<'a>,
    ) -> bool {
        let sees = |key: &str| self.sees(scope.path, key);
        let none = match meant {
            Meant::One(key) if self.of_other_types(cx, scope, symbol, key, operands) => {
                return true;
            }
            Meant::One(key) if sees(key) => return false,
            Meant::Several(keys) if keys.iter().any(|key| sees(key)) => return false,
            meant => matches!(meant, Meant::None),
        };
        if let Some(one) = self.built_in_type(cx, scope, symbol, operands, true)
            && (none
                || self
                    .library
                    .operator_name(symbol, &vec![one; operands.len()])
                    .is_some_and(sees))
        {
            return true;
        }
        !self.of_a_limit(scope, symbol, operands)
            && (self.narrows(cx, scope, symbol, operands)
                || !none && self.sees_template(cx, scope, symbol, operands))
    }

    /// Whether `symbol` is the `and`, `or` or `implies` of two `Bool`s though its
    /// right side does not say so by itself: it is read where the left side
    /// holds, or for `or` does not (SPEC.md §7.61.3), and that may be what makes
    /// it a `Bool`, as in `n is Int and n < 100`. Not where the file sees an
    /// operator for what stands there, or one of its own for two `Bool`s, which
    /// tells the right side nothing.
    fn narrows(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        operands: &[&ValueExpr],
    ) -> bool {
        let [left, right] = operands else {
            return false;
        };
        if !matches!(symbol, "and" | "or" | "implies")
            || self.peek(cx, scope, left).map(|ty| ty.erased()) != Some(Ty::Bool)
            || flexible(right)
        {
            return false;
        }
        !matches!(
            self.meant(cx, scope, symbol, &[left, left], None),
            Meant::One(key) if self.sees(scope.path, key)
        )
    }

    /// What `symbol` means for operands of a built-in type that has it, of the
    /// operators that the file sees: the closest of the program for the
    /// refinements that they are of, or else the one for that type itself, the
    /// standard library's or one of the program (SPEC.md §7.20.3).
    fn instead_of_built_in(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        operands: &[&ValueExpr],
        asked: Option<&Ty>,
    ) -> OperatorUse<'a> {
        let sees = |key: &str| self.sees(scope.path, key);
        let own: Vec<&'a str> = (cx.overloads[symbol].iter().copied())
            .filter(|key| !self.of_library(key) && sees(key))
            .collect();
        if own.is_empty() || self.of_a_limit(scope, symbol, operands) {
            return OperatorUse::Standard;
        }
        let (refined, plain): (Vec<&'a str>, Vec<&'a str>) =
            (own.into_iter()).partition(|key| self.is_for_refinements(cx, key));
        match self.meant_refined(cx, scope, &refined, operands, asked) {
            Meant::One(key) if !self.of_other_types(cx, scope, symbol, key, operands) => {
                return OperatorUse::Own(key);
            }
            Meant::Several(keys) => return OperatorUse::Missing(keys),
            _ => {}
        }
        let built_in = (operands.iter())
            .filter_map(|o| Some(self.peek(cx, scope, o).or_else(|| natural(o))?.erased()))
            .any(|one| {
                (self
                    .library
                    .operator_name(symbol, &vec![one; operands.len()]))
                .is_some_and(sees)
            });
        if built_in {
            return OperatorUse::Standard;
        }
        match self.meant_of(cx, scope, operands, &plain, asked, false) {
            Meant::One(key)
                if self.instead_of_library(cx, scope, symbol, key, operands)
                    && !self.of_other_types(cx, scope, symbol, key, operands) =>
            {
                OperatorUse::Own(key)
            }
            _ => OperatorUse::Standard,
        }
    }

    /// Of the operators `keys`, the one for the refinements that these operands,
    /// of a built-in type, are of: none where nothing is one yet.
    fn meant_refined(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        keys: &[&'a str],
        operands: &[&ValueExpr],
        asked: Option<&Ty>,
    ) -> Meant<'a> {
        let of_these: Vec<&'a str> = (keys.iter().copied())
            .filter(|key| self.is_for_refinements(cx, key))
            .filter(|key| self.are_already(cx, scope, key, operands))
            .collect();
        match of_these.is_empty() {
            true => Meant::None,
            false => self.meant_of(cx, scope, operands, &of_these, asked, false),
        }
    }

    /// Whether a parameter of the operator `key` is written as a refinement or an
    /// identity.
    fn is_for_refinements(&self, cx: &Cx<'_, 'a>, key: &str) -> bool {
        (cx.signatures[key].params.iter().flatten()).any(|p| *p != p.erased())
    }

    /// Whether these operands, of a built-in type, are of the types of the
    /// parameters of `key` with nothing to prove, but for literals, which are read
    /// as the others ask (SPEC.md §7.20.4).
    fn are_already(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        key: &str,
        operands: &[&ValueExpr],
    ) -> bool {
        let params = &cx.signatures[key].params;
        let is = |o: &&ValueExpr, p: &Option<Ty>| match (self.peek(cx, scope, o), p) {
            (Some(found), Some(p)) => widens(&found, p),
            _ => false,
        };
        let literal = |o: &&ValueExpr| flexible(o);
        params.len() == operands.len()
            && (operands.iter().zip(params)).all(|(o, p)| literal(o) || is(o, p))
            && (operands.iter().zip(params))
                .any(|(o, p)| !literal(o) && p.as_ref().is_some_and(|p| *p != p.erased()))
    }

    /// Whether the operator `key` of the program is for built-in types for which
    /// the standard library has `symbol` too, not for what holds one of them, as
    /// an `Option` does.
    fn instead_of_library(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        key: &'a str,
        operands: &[&ValueExpr],
    ) -> bool {
        (self.params_for(cx, scope, key, operands)).is_some_and(|params| {
            let of: Vec<Ty> = params.iter().map(Ty::erased).collect();
            self.library.operator(symbol, &of).is_some()
        })
    }

    /// Whether the standard library declares `symbol` for these operands: they
    /// are of one built-in type that has it, a literal as the others ask
    /// (SPEC.md §7.17.5).
    fn is_built_in(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        operands: &[&ValueExpr],
    ) -> bool {
        // Nothing says that they are of the program.
        if (operands.iter()).all(|o| self.alone(cx, scope, o).is_none()) {
            return operands.iter().all(|o| self.may_be_built_in(cx, scope, o));
        }
        (self.built_in_type(cx, scope, symbol, operands, false)).is_some()
    }

    /// The built-in type that all of these operands are of and that has the
    /// operator `symbol`; with `sides` a combination is its side without fields
    /// (SPEC.md §7.31.5).
    fn built_in_type(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        operands: &[&ValueExpr],
        sides: bool,
    ) -> Option<Ty> {
        let as_side = |ty: Ty| match self.plain_side(&ty) {
            Some(side) if sides => side.erased(),
            _ => ty.erased(),
        };
        let alone: Vec<Option<Ty>> = (operands.iter())
            .map(|o| self.alone(cx, scope, o).map(as_side))
            .collect();
        let all = |one: &Ty| {
            (operands.iter().zip(&alone)).all(|(o, ty)| match ty {
                Some(ty) => {
                    ty == one || self.peek(cx, scope, o).is_none() && shapes::literal_as(ty, one)
                }
                None => self.may_be_built_in(cx, scope, o),
            })
        };
        let of_all = |one: &&Ty| {
            !matches!(one, Ty::ValueRef(_))
                && (self.library)
                    .operator(symbol, &vec![(*one).clone(); operands.len()])
                    .is_some()
                && all(one)
        };
        alone.iter().flatten().find(of_all).cloned()
    }

    /// Whether an expression that says no type may still be of a built-in type
    /// with operators: it has a report of its own. A function, `none`, a list and
    /// a call whose arguments do not agree are not.
    fn may_be_built_in(&self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr) -> bool {
        !matches!(
            e.ungrouped().kind,
            ValueExprKind::None | ValueExprKind::List(_)
        ) && !self.writes_function(cx, scope, e)
            && !self.disagrees(cx, scope, e)
    }

    /// A use of an operator of the program (SPEC.md §7.20.4): a call of
    /// it with the operands as arguments. `None` when the standard library
    /// says what it means.
    fn user_operator(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        span: Span,
        operands: &[&ValueExpr],
        quiet: bool,
    ) -> Option<Typed> {
        // What is asked of the use is asked of the call.
        let asked = self.asked.as_ref().map(|(_, asked)| asked.clone());
        match self.operator_for(cx, scope, symbol, operands, asked.as_ref()) {
            OperatorUse::Standard => None,
            OperatorUse::Own(key) => {
                let name = Name {
                    text: symbol.to_string(),
                    span,
                };
                let args: Vec<ValueExpr> = operands.iter().map(|o| (*o).clone()).collect();
                Some(self.call_of_function(cx, scope, &name, key, &args, span))
            }
            OperatorUse::Missing(several) => {
                if several.is_empty()
                    && let Some(typed) = self.shape_miss(cx, scope, symbol, span, operands)
                {
                    return Some(typed);
                }
                let before = self.out.len();
                let typed: Vec<Typed> = (operands.iter())
                    .map(|o| self.infer(cx, scope, o, quiet || flexible(o)))
                    .collect();
                if self.out.len() == before {
                    let types: Vec<String> = (typed.iter().zip(operands))
                        .map(|(t, operand)| match &t.ty {
                            Some(ty) if !flexible(operand) => format!("`{}`", ty_text(ty)),
                            _ => describe(operand).to_string(),
                        })
                        .collect();
                    let text = operator_text(symbol, &types);
                    let message = match several.is_empty() {
                        true => format!("the program has no operator {text}"),
                        false => {
                            format!("more than one operator {text} fits: {}", several.join(", "))
                        }
                    };
                    self.report(
                        Diagnostic::new(Code::OperatorNotDeclared, scope.path, span, message)
                            .with_expected("an operator of the program")
                            .with_found(text),
                    );
                }
                Some(Typed::failed())
            }
        }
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
        asked: Option<&Ty>,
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
        if self.uses_operator(cx, scope, e, asked) {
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
                        && types.iter().zip(params.iter()).all(|(t, p)| {
                            t.as_ref()
                                .is_none_or(|t| t == p || self.plain_side(t).as_ref() == Some(p))
                        })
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

    /// The two operands of a comparison or of an arithmetic operator, as
    /// [`Self::operands_read`] reads them. What they give is only compared,
    /// so a literal that one gives makes no refinement and no identity: the
    /// rules of the type it is read as are not asked for (SPEC.md §7.23.4).
    fn operands(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        left: &ValueExpr,
        right: &ValueExpr,
        whole: bool,
        quiet: bool,
    ) -> (Typed, Typed) {
        let mut literals = Vec::new();
        literals_given(left, &mut literals);
        literals_given(right, &mut literals);
        let before = self.compared.len();
        let here = literals.into_iter();
        self.compared
            .extend(here.map(|span| (scope.path.to_string(), span)));
        let typed = self.operands_read(cx, scope, left, right, whole, quiet);
        self.compared.truncate(before);
        typed
    }

    /// The two operands: the
    /// side that is not a literal says the type for the other
    /// (SPEC.md §7.17.5).
    fn operands_read(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        left: &ValueExpr,
        right: &ValueExpr,
        whole: bool,
        quiet: bool,
    ) -> (Typed, Typed) {
        let left_expr = left;
        // The other side is read as the base: operators and comparisons
        // come from it (SPEC.md §7.23.4).
        // A combination is read as the side the other operand is, and
        // next to a literal as its side without fields (SPEC.md §7.31.5).
        // A function by its name may need the place to say which it is.
        let open = |c: &Self, e| {
            flexible(e)
                || c.names_a_state(scope, e)
                || c.writes_function(cx, scope, e) && c.function_seen(cx, scope, e).is_none()
        };
        // Of two compared, the one that can be read as what the other is, is
        // read as that, whichever comes first: a `Card` next to a `Pay`, or
        // `[Cash]` next to a `List<Pay>`.
        // The same holds of two literals: `1 + 2.5`.
        let becomes_right = (whole || flexible(left) && flexible(right)) && {
            let read_as = |e, ty: Option<Ty>| ty.is_some_and(|ty| self.takes(cx, scope, e, &ty));
            read_as(left, self.alone(cx, scope, right))
                && !read_as(right, self.alone(cx, scope, left))
        };
        let becomes_left = whole && {
            let read_as = |e, ty: Option<Ty>| ty.is_some_and(|ty| self.takes(cx, scope, e, &ty));
            read_as(right, self.alone(cx, scope, left))
                && !read_as(left, self.alone(cx, scope, right))
        };
        if open(self, left) && !open(self, right) && !becomes_left || becomes_right {
            let mut right_typed = self.infer(cx, scope, right, quiet);
            if let Some(side) = right_typed.ty.as_ref().and_then(|t| self.plain_side(t)) {
                right_typed = self.as_side(scope.path, right.span, right_typed, &side);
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
                    left_typed = self.as_side(scope.path, left.span, left_typed, &other);
                }
            }
            let left = left_typed;
            let base = left.ty.as_ref().map(read_as);
            let right_typed = self.expr(cx, scope, right, Self::expect_of(&base));
            // Of two that are the same combination, an operator is that of
            // the side without fields; `=` compares them whole.
            if !whole && let Some(side) = left.ty.as_ref().and_then(|t| self.plain_side(t)) {
                return (
                    self.as_side(scope.path, left_expr.span, left, &side),
                    self.as_side(scope.path, right.span, right_typed, &side),
                );
            }
            (left, right_typed)
        }
    }

    fn literal_compared(&self, path: &str, span: Span) -> bool {
        (self.compared.iter()).any(|(p, s)| p == path && *s == span)
    }

    /// A call of the function or the operator `key`, one of those named
    /// `name`, or the report that there is none.
    fn call_of_function(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &Name,
        key: &str,
        args: &[ValueExpr],
        close: Span,
    ) -> Typed {
        if let Some((key, _)) = cx.signatures.get_key_value(key) {
            self.chose(scope.path, name.span, &name.text, key);
            if self.witnessing.is_some()
                && let Some(first) = args.first()
            {
                let used = (scope.path.to_string(), first.span, name.text.clone());
                self.decided.insert(used, key);
            }
        }
        let Some(signature) = cx.signatures.get(key) else {
            if self.means_command(scope, &name.text) {
                match self.effects {
                    None => self.command_in_function(scope.path, name),
                    Some(_) => {
                        let found = format!("command {}", name.text);
                        self.only_computes(scope.path, name.span, &name.text, found)
                    }
                }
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
            if let Some(ty) =
                (scope.named(&name.text)).and_then(|_| self.peek(cx, scope, &named(name)))
            {
                return self.call_kept(
                    cx,
                    scope,
                    Typed {
                        ty: Some(ty),
                        expr: None,
                    },
                    name,
                    args,
                    close,
                );
            }
            // A name whose value has a report of its own.
            let reported = matches!(scope.named(&name.text), Some((_, None)));
            if !cx.broken.contains(name.text.as_str()) && !reported {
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
                        (cx.signatures.keys().copied().filter(|k| !k.contains('.')))
                            .chain(self.names().constants_alone(scope.path)),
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
                    close,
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
            // What its type parameters stand for is not known.
            let known = signature.type_parameters.is_empty();
            return Typed {
                ty: signature.result.clone().filter(|_| known),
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
        // `a > b` may be a call of `<` with `b` and `a` (SPEC.md §7.24.4).
        let exprs: Option<Vec<_>> = (args.iter().zip(typed))
            .map(|(arg, typed)| Some((arg.span.start, typed.ty?, typed.expr?)))
            .collect();
        let written = self.places(args.iter().map(|arg| arg.span));
        Typed {
            ty: signature.result.clone(),
            expr: exprs.map(|args| {
                Expr::in_turn(args, |args| {
                    let call = Expr::Call {
                        function: signature.index,
                        args,
                        written,
                    };
                    self.at(name.span, call)
                })
            }),
        }
    }

    /// An expression whose place does not say its type. `quiet`: the place
    /// would have said it, but that was reported already, so a literal that
    /// needs it is not reported.
    fn infer(&mut self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr, quiet: bool) -> Typed {
        // What these ask of may be known, from what it was set to.
        if matches!(
            e.kind,
            ValueExprKind::Is { .. } | ValueExprKind::Else { .. }
        ) {
            return self.asked_first(scope, e.span, Typed::known, |c, scope| {
                c.infer_here(cx, scope, e, quiet)
            });
        }
        self.infer_here(cx, scope, e, quiet)
    }

    fn infer_here(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        quiet: bool,
    ) -> Typed {
        let reported = self.out.len();
        let typed = self.in_scope(scope, |c| c.inferred(cx, scope, e, quiet));
        let mut typed = self.as_limit_gives(scope, e, typed);
        if self.out.len() == reported {
            typed = self.unmade(cx, scope, e, typed);
        }
        self.as_known(scope, typed)
    }

    /// [`Self::infer`], where nothing is known of a place.
    fn inferred(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        quiet: bool,
    ) -> Typed {
        self.asked = self.asked.take().filter(|(of, _)| *of == e.span);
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
                self.gives_of_limit(scope, e, &typed);
                self.chose(scope.path, span, symbol, "");
                return typed;
            }
        }
        if let Some((symbol, span, operands)) = operator_use(e)
            && let Some(typed) = self.user_operator(cx, scope, symbol, span, &operands, quiet)
        {
            return typed;
        }
        if let Some(body) = self.written_in_entia(cx, scope, e, None) {
            return self.infer(cx, scope, &body, quiet);
        }
        if let Some((symbol, span, operands)) = operator_use(e)
            && let Some(typed) = self.shape_miss(cx, scope, symbol, span, &operands)
        {
            return typed;
        }
        match &e.kind {
            ValueExprKind::Constant { owner, name } => {
                self.constant_use(cx, scope, e, owner.as_ref(), name, quiet)
            }
            // Nothing says the type of `constantsOf()` (SPEC.md §7.42.9).
            ValueExprKind::Call { name, args, close }
                if self.is_constants_of(cx, scope, name, args) =>
            {
                self.constants_of(cx, scope, e, name, args, *close, None, quiet)
            }
            ValueExprKind::Record { name, args, fields }
                if let Some(ty) = self.makes(name, args.as_deref()) =>
            {
                let made = self.new_entity(cx, scope, name, fields);
                Typed::of(ty, made)
            }
            ValueExprKind::Group(inner) => self.infer(cx, scope, inner, quiet),
            ValueExprKind::Try { call, .. } => {
                self.tried_elsewhere(cx, scope, e.span, call, quiet);
                Typed::failed()
            }
            ValueExprKind::Integer(_) => self.check(cx, scope, e, &Ty::Int),
            ValueExprKind::Decimal(_) => self.check(cx, scope, e, &Ty::Decimal),
            ValueExprKind::String(text) => Typed::of(Ty::String, Some(Expr::Text(text.clone()))),
            // A text with expressions inside (SPEC.md §7.30): each is of a
            // type whose values are one word.
            ValueExprKind::Template { texts, values } => {
                let mut joined = Some(Vec::new());
                // What the text was made of, for a `StructuredString`
                // (SPEC.md §7.31.7): the text as written, the expressions
                // and their values.
                let mut written = String::new();
                let mut names = Vec::new();
                let mut contents = Vec::new();
                for (k, text) in texts.iter().enumerate() {
                    written.push_str(&text.replace('\\', "\\\\").replace('{', "\\{"));
                    if let Some(items) = joined.as_mut().filter(|_| !text.is_empty()) {
                        items.push(Expr::Text(text.clone()));
                    }
                    let Some(InText {
                        written: name,
                        value,
                    }) = values.get(k)
                    else {
                        break;
                    };
                    written.push_str(&format!("{{{name}}}"));
                    names.push(Expr::Text(name.clone()));
                    let mut typed = self.infer(cx, scope, value, quiet);
                    // A combination is its side without fields (§7.31.4).
                    if let Some(side) = typed.ty.as_ref().and_then(|t| self.plain_side(t)) {
                        typed = self.as_side(scope.path, value.span, typed, &side);
                    }
                    if let (Some(ty), Some(expr)) = (&typed.ty, &typed.expr) {
                        contents.push((ty.clone(), expr.clone()));
                    }
                    // An identity is never a `String`: its `.value` is
                    // shown (SPEC.md §7.14.9).
                    if let Some(ty) = &typed.ty
                        && !is_own_word(ty)
                    {
                        if !quiet {
                            self.type_mismatch(
                                scope,
                                value,
                                "an `Int`, a `Decimal`, a `String`, a `Bool`, a `Date` or an `Instant`",
                                &match ty {
                                    Ty::Identity { .. } => format!(
                                        "`{}`; an identity is never a `String`: show its value, \
                                         `{{{name}.value}}`",
                                        ty_text(ty),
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
                self.structured(Expr::Join(joined), written, names, contents)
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
                let common = self.item_type(cx, scope, items);
                let first = match &common {
                    Some(ty) => self.check(cx, scope, first, ty),
                    None => self.infer(cx, scope, first, quiet),
                };
                let rest: Vec<Typed> = rest
                    .iter()
                    .map(|item| self.expr(cx, scope, item, Self::expect_of(&first.ty)))
                    .collect();
                let Some(element) = first.ty.clone() else {
                    return Typed::failed();
                };
                let exprs: Option<Vec<Expr>> =
                    std::iter::once(first).chain(rest).map(|t| t.expr).collect();
                let written = self.places(items.iter().map(|item| item.span));
                Typed::of(
                    Ty::List(Box::new(element.clone())),
                    exprs.map(|items| Expr::List {
                        element: element.erased(),
                        items,
                        written,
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
                // The fallback is an option too: the result stays one.
                let keep = self.keeps_option(cx, scope, otherwise);
                let inner = self.else_type(cx, scope, &inner, otherwise, keep);
                let whole = Ty::Option(Box::new(inner.clone()));
                let option = self.coerce(scope, of, option, &whole);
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
            // `status is Draft`, `name is none` (SPEC.md §7.61.1).
            ValueExprKind::Is { of, not, cases } => {
                let mut test = self.is_test(cx, scope, of, cases, quiet);
                if *not {
                    test.expr = test.expr.map(|test| Expr::Not(Box::new(test)));
                }
                test
            }
            ValueExprKind::Name(name) => {
                if let Some((_, Some(Ty::Deleted(of)))) = scope.named(name)
                    && !steps::is_made(name)
                {
                    self.report(
                        Diagnostic::new(
                            Code::TypeMismatch,
                            scope.path,
                            e.span,
                            format!(
                                "`{name}` is what a deletion gave: the `{of}` is gone, and only \
                                 the `delete` of its store takes this; read what you need of \
                                 the `{of}` before the deletion"
                            ),
                        )
                        .with_expected("a value")
                        .with_found(format!("Deleted<{of}>")),
                    );
                    return Typed::failed();
                }
                if let Some((Place::Let(slot), _)) = scope.named(name)
                    && self.unlisted.contains_key(&slot)
                {
                    self.report(stores::which_aggregates(scope.path, e.span));
                    return Typed::failed();
                }
                if self.is_tried(scope, name).is_some() {
                    let found = match steps::is_made(name) {
                        true => "try".to_string(),
                        false => format!("`{name}`, made with `try`"),
                    };
                    self.tried_as_value(scope.path, e.span, found);
                    return Typed::failed();
                }
                if let Some((place, ty)) = scope.named(name) {
                    let expr = Some(self.read(e.span, name, place, ty.as_ref()));
                    return Typed { ty, expr };
                }
                let as_name = Name {
                    text: name.clone(),
                    span: e.span,
                };
                // A field of the aggregate or entity whose rule this is
                // (SPEC.md §7.12.11).
                if let Some(aggregate) = scope.fields
                    && self.has_part(aggregate, name)
                {
                    let own = scope.acting.as_ref().map(|a| a.own.clone());
                    let now = Typed::of(self.whole(aggregate), own);
                    return match now.ty {
                        Some(Ty::EntityRef(_)) => {
                            self.entity_field(scope, now, aggregate, (None, &as_name))
                        }
                        _ => self.aggregate_field(scope, now, aggregate, (None, &as_name)),
                    };
                }
                if self.writes_function(cx, scope, e) {
                    return self.function_alone(cx, scope, e, quiet);
                }
                self.report(self.unknown_name(scope, &as_name));
                Typed::failed()
            }
            // `Order.create(...)` is a function's call.
            ValueExprKind::Operation { effect, .. }
                if self.is_aggregate(&effect.text) || self.is_entity(&effect.text) =>
            {
                self.constructor_call(cx, scope, e)
            }
            ValueExprKind::Operation {
                effect, name, args, ..
            } => {
                for arg in args {
                    self.infer(cx, scope, arg, true);
                }
                if self.operation_of(scope.path, effect, name).is_some()
                    || self.of_a_store(e)
                        && (self.effects.as_ref()).is_some_and(|s| s.uses.contains(&effect.text))
                {
                    let operation = format!("{}.{}", effect.text, name.text);
                    self.only_computes(scope.path, effect.span, &operation, operation.clone());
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
            // A name that keeps a function: a `let`, a parameter, a field in the
            // rules of its value (SPEC.md §7.50.3).
            ValueExprKind::Call { name, args, close }
                if self.named_function(cx, scope, name).is_some() =>
            {
                self.chose(scope.path, name.span, &name.text, "");
                let held = self.infer(cx, scope, &named(name), quiet);
                self.call_kept(cx, scope, held, name, args, *close)
            }
            ValueExprKind::Index { of, key } => self.entity_with(cx, scope, e, of, key, quiet),
            // A command, whatever a library calls so (SPEC.md §1.5.3.1).
            ValueExprKind::Call { name, args, close }
                if scope.function(&name.text).is_none()
                    && !cx.signatures.contains_key(name.text.as_str())
                    && self.means_command(scope, &name.text) =>
            {
                self.call_of_function(cx, scope, name, &name.text, args, *close)
            }
            // A call of a parameter that takes a function (SPEC.md
            // §7.39.1): in a use, a call of what was given.
            ValueExprKind::Call { name, args, close } if scope.function(&name.text).is_some() => {
                let Some(parameter) = scope.function(&name.text).cloned() else {
                    return Typed::failed();
                };
                self.chose(scope.path, name.span, &name.text, "");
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
                let written = self.places(args.iter().map(|arg| arg.span));
                let expr = exprs
                    .zip(parameter.given)
                    .map(|(mut args, (given, places))| {
                        args.extend(places.into_iter().map(Expr::Param));
                        self.at(
                            name.span,
                            Expr::Call {
                                function: given.function,
                                args,
                                written,
                            },
                        )
                    });
                Typed {
                    ty: Some(parameter.result),
                    expr,
                }
            }
            ValueExprKind::Lambda { .. } => self.function_alone(cx, scope, e, quiet),
            // A call of what an expression gives (SPEC.md §7.50.3).
            ValueExprKind::Apply { of, args, close } => {
                let called = Name {
                    text: of.path_text().unwrap_or_default(),
                    span: of.span,
                };
                let held = self.infer(cx, scope, of, quiet);
                self.call_kept(cx, scope, held, &called, args, *close)
            }
            // `remainder` of the standard library (SPEC.md §7.26.7): its
            // rule is proved at each call.
            ValueExprKind::Call { name, args, close }
                if name.text == "remainder"
                    && self.library.is_function("remainder")
                    && !self.own(cx, scope, &name.text, args, self.asked_of(e)) =>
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
                let written = self.places(args.iter().map(|arg| arg.span));
                let expr = a.zip(b).map(|(a, b)| {
                    let of = Expr::Remainder(Box::new(a), Box::new(b), written);
                    self.at(name.span, of)
                });
                Typed::of(Ty::Int, expr)
            }
            // `count`, `at` and `append` of the standard library (SPEC.md
            // §7.40): for every list.
            ValueExprKind::Call { name, args, close }
                if self.library.of_list(&name.text)
                    && !self.own(cx, scope, &name.text, args, self.asked_of(e)) =>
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
                let holds = match (name.text.as_str(), &args[..]) {
                    ("append", [list, item]) => {
                        let asked = self.asked.take().map(|(_, asked)| asked);
                        self.appended(cx, scope, list, item, asked.as_ref())
                    }
                    _ => None,
                };
                let list = match holds {
                    Some(element) => {
                        let holds = Ty::List(Box::new(element));
                        self.check(cx, scope, &args[0], &holds)
                    }
                    None => self.infer(cx, scope, &args[0], quiet),
                };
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
                        let written = self.places(args.iter().map(|arg| arg.span));
                        let expr = list.expr.zip(position).map(|(of, position)| {
                            self.at(
                                name.span,
                                Expr::ListAt {
                                    element: element.erased(),
                                    of: Box::new(of),
                                    position: Box::new(position),
                                    written,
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
                        let written = self.places([args[1].span]);
                        let expr = list.expr.zip(item).map(|(of, item)| Expr::ListAppend {
                            element: element.erased(),
                            of: Box::new(of),
                            item: Box::new(item),
                            written,
                        });
                        Typed::of(Ty::List(Box::new(element)), expr)
                    }
                }
            }
            ValueExprKind::Call { name, args, close }
                if matches!(name.text.as_str(), "length" | "trim" | "isInt" | "toInt")
                    && self.library.is_function(&name.text)
                    && !self.own(cx, scope, &name.text, args, self.asked_of(e)) =>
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
                    _ => {
                        let written = self.places([text.span]);
                        self.at(name.span, Expr::ToInt(Box::new(e), written))
                    }
                });
                Typed::of(result, expr)
            }
            ValueExprKind::Call { name, args, close } => {
                if let Some(typed) = self.limit_call(cx, scope, name, args) {
                    self.gives_of_limit(scope, e, &typed);
                    self.chose(scope.path, name.span, &name.text, "");
                    return typed;
                }
                // One of several functions of this name: the types of the
                // arguments say which (SPEC.md §7.24.5).
                let mut key = name.text.as_str();
                if Self::is_overloaded(cx, key) {
                    let args_read: Vec<&ValueExpr> = args.iter().collect();
                    let asked = self.asked.as_ref().map(|(_, asked)| asked.clone());
                    let meant = self.meant(cx, scope, key, &args_read, asked.as_ref());
                    // The only one that the file sees says itself what is wrong.
                    let only = match (&meant, self.named_in(cx, scope.path, key)) {
                        (Meant::None, (seen, false)) if seen.len() == 1 => Some(seen[0]),
                        _ => None,
                    };
                    match meant {
                        Meant::One(found) => key = found,
                        _ if let Some(only) = only => key = only,
                        none_or_several => {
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
                                let several = match none_or_several {
                                    Meant::Several(keys) => keys,
                                    _ => Vec::new(),
                                };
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
                self.call_of_function(cx, scope, name, key, args, *close)
            }
            ValueExprKind::Record {
                name,
                args: Some(args),
                fields,
                ..
            } if self.generic_value(&name.text).is_none() => {
                self.identity_record(cx, scope, name, args, fields)
            }
            ValueExprKind::Record {
                name, args, fields, ..
            } if let Some(generic) = self.generic_value(&name.text) => {
                self.generic_record(cx, scope, name, args.as_deref(), fields, generic, None)
            }
            ValueExprKind::Record { name, fields, .. } => {
                let Some(declared) = self.declared.get(name.text.as_str()) else {
                    let states = self.states_named(scope, e);
                    if let Some(state) = states.first() {
                        let of = states.join("` or `");
                        let written = match fields.is_empty() {
                            true => name.text.clone(),
                            false => format!("{} {{ ... }}", name.text),
                        };
                        self.report(
                            Diagnostic::new(
                                Code::TypeNotKnown,
                                scope.path,
                                name.span,
                                format!(
                                    "nothing here says that `{0}` is a state of `{of}`; give it \
                                     where that is expected, such as `let name: {state} := \
                                     {written}`",
                                    name.text
                                ),
                            )
                            .with_expected("a place that says which `state` it is of")
                            .with_found(name.text.clone()),
                        );
                    } else if !self.unknown_ok.contains(&name.text) {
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
                let mut typed = self.infer(cx, scope, base, quiet);
                // Of a state that is known, a copy is that state again.
                let state = self.state_held(scope, &typed);
                if let Some((ty, held, _)) = &state {
                    typed = Typed::of(ty.clone(), Some(held.clone()));
                }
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
                let mut written = self.fields_written(decl, fields);
                written.0.push(self.site(base.span));
                // In the order of the value, each with its place in the
                // braces; the base is written before them.
                let fields: Option<Vec<_>> = (given.into_iter().enumerate())
                    .map(|(turn, (index, value))| {
                        let ty = self.resolve(&decl.fields[index].ty)?;
                        Some((index, (turn + 1, ty, value?)))
                    })
                    .collect();
                let value = self.value_index(&name);
                let mut expr = match (typed.expr, fields) {
                    (Some(base), Some(mut fields)) => {
                        fields.sort_by_key(|(index, _)| *index);
                        let (indices, fields): (Vec<usize>, Vec<_>) = fields.into_iter().unzip();
                        let mut parts = vec![(0, Ty::ValueRef(name.clone()), base)];
                        parts.extend(fields);
                        Some(Expr::in_turn(parts, |parts| {
                            let mut parts = parts.into_iter();
                            let with = Expr::With {
                                base: Box::new(parts.next().expect("the base")),
                                value,
                                fields: indices.into_iter().zip(parts).collect(),
                                written,
                            };
                            self.at(e.span, with)
                        }))
                    }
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
                match state {
                    Some((held, _, state)) => {
                        let typed = Typed::of(held, expr);
                        let typed = self.coerce(scope, e, typed, state.plain());
                        self.coerce(scope, e, typed, &state)
                    }
                    None => Typed::of(ty, expr),
                }
            }
            ValueExprKind::Field { of, field } => {
                let typed = self.infer(cx, scope, of, quiet);
                // `id.value`: the value an identity holds (SPEC.md §7.14.9).
                if let Some(ty) = &typed.ty
                    && let Some(base) = identity_base(ty)
                {
                    if field.text == IDENTITY_VALUE {
                        if let Some(name) = self.identity_of_parameter(ty) {
                            self.identity_not_known(scope.path, field.span, name);
                            return Typed::failed();
                        }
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
                    return self.aggregate_field(scope, typed, &aggregate, (Some(of), field));
                }
                // A field of an entity (SPEC.md §7.45.8).
                if let Some(Ty::EntityRef(entity)) = typed.ty.clone() {
                    return self.entity_field(scope, typed, &entity, (Some(of), field));
                }
                // A field of the cases a choice can be of (SPEC.md §7.61.3).
                if let (Some(Ty::Choice(choice)), Some(read)) =
                    (typed.ty.as_ref().map(Ty::plain), &typed.expr)
                {
                    if let Some((ty, field)) =
                        self.case_field(scope, choice, read.clone(), &field.text)
                    {
                        return Typed::of(ty, Some(field));
                    }
                    self.no_case_field(scope, (of, read), choice, field);
                    return Typed::failed();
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
                let read = Typed {
                    ty: self.resolve(&decl.fields[index].ty),
                    expr: typed.expr.map(|of| Expr::Field {
                        of: Box::new(of),
                        value,
                        field: index,
                    }),
                };
                if self.shape_limits.contains_key(&name) {
                    self.gives_of_limit(scope, e, &read);
                }
                read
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
                            written: self.written(*op_span),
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
                // The right side counts only where the left one is true, or
                // for `or` false (SPEC.md §7.61.3).
                let said = self.said(scope, left.expr.as_ref());
                let right = match op {
                    BinaryOp::Or => self.checked_where(cx, scope, right, &said.no),
                    _ => self.checked_where(cx, scope, right, &said.yes),
                };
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
                let (left, right) = self.operands(cx, scope, left_expr, right_expr, false, quiet);
                let ty = left.ty.clone().or(right.ty.clone()).map(|t| t.erased());
                if let Some(ty) = &ty {
                    self.chose_standard(scope.path, *op_span, op.text(), &[ty.clone(), ty.clone()]);
                }
                let intrinsic = ty
                    .as_ref()
                    .and_then(|ty| self.library.intrinsic(op.text(), &[ty.clone(), ty.clone()]));
                match (ty, intrinsic) {
                    (Some(ty), Some(Intrinsic::Arith { op, dec })) => Typed::of(
                        ty,
                        arith(op, dec, left.expr, right.expr, self.written(*op_span)),
                    ),
                    (Some(other), _) => {
                        let said = left.ty.as_ref().or(right.ty.as_ref()).unwrap_or(&other);
                        let found = format!("`{}`", ty_text(said));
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
                let (left, right) = self.operands(cx, scope, left_expr, right_expr, false, quiet);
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
                            written: self.written(*op_span),
                        }),
                        _ => None,
                    };
                    return Typed::of(Ty::Bool, expr);
                }
                if let (Some(Intrinsic::TextBefore), Some(of)) = (intrinsic, &ty) {
                    let expr = (left.expr.zip(right.expr)).map(|(left, right)| {
                        let written = [(left_expr, left), (right_expr, right)]
                            .map(|(at, e)| (at.span.start, of.clone(), e));
                        Expr::in_turn(written.into(), |parts| {
                            let [left, right] = parts.try_into().expect("two sides");
                            Expr::TextBefore {
                                of: of.clone(),
                                left: Box::new(left),
                                right: Box::new(right),
                            }
                        })
                    });
                    return Typed::of(Ty::Bool, expr);
                }
                match ty {
                    Some(other) => {
                        let said = left.ty.as_ref().or(right.ty.as_ref()).unwrap_or(&other);
                        let found = format!("`{}`", ty_text(said));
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
                if self.lambda_compared(cx, scope, left_expr, right_expr) {
                    return Typed::of(Ty::Bool, None);
                }
                let (left, right) = self.operands(cx, scope, left, right, true, quiet);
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
                        crate::generics::type_text(&written)
                    ),
                )
                .with_expected("`Identity<Order> { value := ... }`")
                .with_found(crate::generics::type_text(&written)),
            );
            for (_, value) in fields {
                self.infer(cx, scope, value, true);
            }
            return Typed::failed();
        };
        if let Some(name) = self.identity_of_parameter(&ty) {
            self.identity_not_known(scope.path, written.name.span, name);
            for (_, value) in fields {
                self.infer(cx, scope, value, true);
            }
            return Typed::failed();
        }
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
            list @ Ty::List(_) => {
                let list = ty_text(list);
                let message = format!(
                    "a `{list}` has no fields; read those of its elements, as in `list |> \
                     all(lambda item => item.field ...)`"
                );
                self.report(
                    Diagnostic::new(Code::TypeMismatch, scope.path, e.span, message)
                        .with_expected("a value")
                        .with_found(list),
                );
                None
            }
            Ty::Choice(state) if self.is_state(state) => {
                self.report(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        scope.path,
                        e.span,
                        format!(
                            "which state of `{state}` this is, is not known here, so neither are \
                             its fields; test it first, {}",
                            self.ask_first(&format!(
                                "... is {}",
                                self.state_names(state).first().unwrap_or(&"Open")
                            ))
                        ),
                    )
                    .with_expected("a known state")
                    .with_found(state.clone()),
                );
                None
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
        // In the order of the value, each with its place in the literal.
        let mut ordered: Vec<Option<(usize, Ty, Expr)>> = vec![None; decl.fields.len()];
        for (turn, (index, expr)) in given.into_iter().enumerate() {
            let ty = self.resolve(&decl.fields[index].ty);
            ordered[index] = ty.zip(expr).map(|(ty, e)| (turn, ty, e));
        }
        let exprs: Option<Vec<(usize, Ty, Expr)>> = ordered.into_iter().collect();
        let value = self.value_index(value);
        let written = self.fields_written(decl, fields);
        let record = |c: &mut Self, fields| {
            let record = Expr::Record {
                value,
                fields,
                written,
            };
            c.at(span, record)
        };
        Typed::of(
            ty,
            exprs.map(|fields| Expr::in_turn(fields, |fields| record(self, fields))),
        )
    }

    /// Where the values of the fields given are written, in the order `decl`
    /// has its fields.
    fn fields_written(
        &mut self,
        decl: &entia_syntax::ast::Decl,
        given: &[(Name, ValueExpr)],
    ) -> Places {
        let of = |name: &Name| given.iter().find(|(n, _)| n.text == name.text);
        let spans = decl.fields.iter().filter_map(|f| of(&f.name));
        self.places(spans.map(|(_, value)| value.span))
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
        let complete = !decl.has_broken_members;
        let text = format!("`{name}`");
        self.given(cx, scope, &text, &decl.fields, complete, fields)
            .into_iter()
            .map(|(index, value)| {
                let field = &decl.fields[index];
                let expected = self.resolve(&field.ty);
                // A field that keeps a function (SPEC.md §7.50.2).
                let typed = match &expected {
                    Some(kept @ Ty::Function { .. }) => {
                        self.kept_value(cx, scope, &field.name, value, kept)
                    }
                    _ => self.expr(cx, scope, value, Self::expect_of(&expected)),
                };
                (index, typed.expr)
            })
            .collect()
    }
}

/// The value of the standard library that holds an expression inside a text and
/// its value (SPEC.md §7.31.7).
const PLACEHOLDER: &str = "StructuredStringPlaceholder";

/// The choice of the standard library that holds the value of a name
/// inside a text (SPEC.md §7.31.7).
const TEXT_VALUE: &str = "Primitive";

/// One step from a combination to one of its sides (SPEC.md §7.31.4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Take {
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
}

fn arith(
    op: ArithOp,
    dec: bool,
    left: Option<Expr>,
    right: Option<Expr>,
    written: Written,
) -> Option<Expr> {
    Some(Expr::Arith {
        op,
        dec,
        left: Box::new(left?),
        right: Box::new(right?),
        written,
    })
}

/// The entity of the list `of` whose identity `key` is.
fn by_identity(entity: &str, identity: usize, of: Expr, key: Expr) -> Expr {
    let element = Ty::EntityRef(entity.to_string());
    let position = Expr::ListFind {
        of: Box::new(of.clone()),
        element: element.clone(),
        field: Some(identity),
        key: Box::new(key),
    };
    Expr::ListAt {
        element,
        of: Box::new(of),
        position: Box::new(position),
        written: Places::default(),
    }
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
