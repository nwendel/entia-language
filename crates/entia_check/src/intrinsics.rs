//! The intrinsics a program uses (SPEC.md §7.59.3): the declarations of
//! the standard library marked `intrinsic` whose code the compiler
//! provides, found in the program's run form, so that a use reached
//! through a generic function (`sum` of `Int` items runs `Int`'s `+`) is
//! found too. Each is named as an `import` names it (SPEC.md §1.5.1):
//! `function trim(String)`, `operator "+"(Int, Int)`; an operation of an
//! effect, which has no entry of its own, the same way with the word
//! `operation`: `operation Console.ask(String)`.

use crate::core::Ty;
use crate::run::{ArithOp, Create, Expr, FnStmt, Function, OrderOp, Program, Stmt};
use crate::standard::StoreOp;
use entia_syntax::ast::entry_text;
use std::collections::BTreeSet;

/// What a program reaches (SPEC.md §7.59.3).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Reached {
    /// Every intrinsic it uses, in name order.
    pub intrinsics: BTreeSet<String>,
    /// The files of the standard library's declarations it reaches, as
    /// the run form has their paths.
    pub standard: BTreeSet<String>,
}

impl Reached {
    /// Whether a proof of the declaration in the file `path` is one the
    /// program relies on: one of its own, or of a declaration of the
    /// standard library it reaches.
    pub fn relies_on(&self, path: &str) -> bool {
        crate::run::not_standard(path) || self.standard.contains(path)
    }
}

/// What the run form of `program` reaches: from what the program's own
/// files declare, every declaration of the standard library they reach
/// (by a call, or by a type whose rules the proofs read), and every
/// intrinsic used along the way.
pub fn reached(program: &Program) -> Reached {
    let mut reach = Reach {
        program,
        functions: vec![false; program.functions.len()],
        values: vec![false; program.value_fields.len().max(program.values.len())],
        refinements: vec![false; program.refinements.len()],
        choices: vec![false; program.choices.len()],
        out: Reached::default(),
    };
    for (k, function) in program.functions.iter().enumerate() {
        if crate::run::not_standard(&function.path) {
            reach.function(k);
        }
    }
    for command in &program.commands {
        reach.in_function(command);
    }
    for invariant in &program.invariants {
        if crate::run::not_standard(&invariant.path) {
            reach.expr(&invariant.expr);
        }
    }
    for (k, aggregate) in program.aggregates.iter().enumerate() {
        for create in aggregate.creates.iter().chain(&aggregate.drafts) {
            reach.create(create);
        }
        for action in &aggregate.actions {
            for rule in &action.rules {
                reach.expr(rule);
            }
            reach.stmts(&action.body);
            if let Some(data) = &action.data {
                reach.in_function(data);
            }
        }
        for rule in &aggregate.rules {
            reach.expr(&rule.expr);
        }
        for field in &aggregate.fields {
            reach.ty(&field.ty);
        }
        for ty in program.aggregate_fields.get(k).into_iter().flatten() {
            reach.ty(ty);
        }
        reach.dims(&aggregate.dims);
    }
    for entity in &program.entities {
        for field in &entity.fields {
            reach.ty(&field.ty);
        }
        reach.dims(&entity.dims);
    }
    for shape in program
        .aggregate_shapes
        .iter()
        .chain(&program.entity_shapes)
    {
        let states = shape.states.iter().flatten().flatten();
        for ty in shape.fields.iter().chain(states).flatten() {
            reach.ty(ty);
        }
    }
    for create in program.entity_creates.iter().flatten() {
        reach.create(create);
    }
    for entity in &program.entity_rules {
        for rule in &entity.rules {
            reach.expr(&rule.expr);
        }
        for create in &entity.creates {
            reach.create(create);
        }
    }
    reach.out
}

/// What [`used`] has reached so far.
struct Reach<'p> {
    program: &'p Program,
    functions: Vec<bool>,
    /// The values, and the shapes after them, by index.
    values: Vec<bool>,
    refinements: Vec<bool>,
    choices: Vec<bool>,
    out: Reached,
}

impl Reach<'_> {
    fn function(&mut self, k: usize) {
        if std::mem::replace(&mut self.functions[k], true) {
            return;
        }
        let program = self.program;
        self.file(&program.functions[k].path);
        self.in_function(&program.functions[k]);
    }

    fn file(&mut self, path: &str) {
        if !crate::run::not_standard(path) {
            self.out.standard.insert(path.to_string());
        }
    }

    fn in_function(&mut self, function: &Function) {
        let refined = &function.refined;
        let types = function
            .params
            .iter()
            .map(|p| &p.ty)
            .chain([&function.result]);
        let types = types
            .chain(&function.let_types)
            .chain(&refined.params)
            .chain(&refined.result)
            .chain(&refined.lets);
        for ty in types {
            self.ty(ty);
        }
        for requires in &function.requires {
            self.expr(&requires.expr);
        }
        self.body(&function.body);
    }

    fn value(&mut self, k: usize) {
        if self.values.get(k).copied().unwrap_or(true) {
            return;
        }
        self.values[k] = true;
        let program = self.program;
        for invariant in &program.invariants {
            if !invariant.refinement && invariant.value == k {
                self.file(&invariant.path);
                self.expr(&invariant.expr);
            }
        }
        let fields = program
            .values
            .get(k)
            .into_iter()
            .flat_map(|v| v.fields.iter().map(|f| &f.ty));
        for ty in fields.chain(program.value_fields.get(k).into_iter().flatten()) {
            self.ty(ty);
        }
    }

    fn refinement(&mut self, k: usize) {
        if std::mem::replace(&mut self.refinements[k], true) {
            return;
        }
        let program = self.program;
        for invariant in &program.invariants {
            if invariant.refinement && invariant.value == k {
                self.file(&invariant.path);
                self.expr(&invariant.expr);
            }
        }
        self.ty(&program.refinements[k].base);
    }

    fn choice(&mut self, k: usize) {
        if std::mem::replace(&mut self.choices[k], true) {
            return;
        }
        let program = self.program;
        for ty in &program.choices[k].cases {
            self.ty(ty);
        }
    }

    fn ty(&mut self, ty: &Ty) {
        let program = self.program;
        match ty {
            Ty::ValueRef(name) => {
                if let Some(k) = program.values.iter().position(|v| &v.name == name) {
                    self.value(k);
                }
            }
            Ty::Refined { name, base } => {
                if let Some(k) = program.refinements.iter().position(|r| &r.name == name) {
                    self.refinement(k);
                }
                self.ty(base);
            }
            Ty::Choice(name) => {
                if let Some(k) = program.choices.iter().position(|c| &c.name == name) {
                    self.choice(k);
                }
            }
            Ty::List(of) | Ty::Option(of) | Ty::Identity { base: of, .. } => self.ty(of),
            Ty::Function { params, result } => {
                for ty in params.iter().chain([&**result]) {
                    self.ty(ty);
                }
            }
            Ty::Bool
            | Ty::Int
            | Ty::Decimal
            | Ty::String
            | Ty::Date
            | Ty::Instant
            | Ty::EntityRef(_)
            | Ty::Aggregate(_)
            | Ty::Unidentified(_) => {}
        }
    }

    fn dims(&mut self, dims: &[crate::core::Dimension]) {
        for state in dims.iter().flat_map(|d| &d.states) {
            for field in &state.fields {
                self.ty(&field.ty);
            }
        }
    }

    fn create(&mut self, create: &Create) {
        for field in &create.params {
            self.ty(&field.ty);
        }
        for e in create.rules.iter().chain(&create.lets) {
            self.expr(e);
        }
        if let Some(data) = &create.data {
            self.in_function(data);
        }
    }

    fn stmts(&mut self, body: &[Stmt]) {
        for statement in body {
            match statement {
                Stmt::Let { value, .. } => self.expr(value),
                Stmt::ForEach { body, values, .. } => {
                    for value in values {
                        self.expr(&value.value);
                    }
                    self.stmts(body);
                }
                Stmt::If {
                    then, otherwise, ..
                } => {
                    self.stmts(then);
                    self.stmts(otherwise);
                }
                Stmt::At { change, .. } => self.stmts(std::slice::from_ref(&**change)),
                Stmt::Move { .. }
                | Stmt::Set { .. }
                | Stmt::Append { .. }
                | Stmt::Remove { .. }
                | Stmt::Add { .. }
                | Stmt::Drop { .. } => {}
            }
        }
    }

    fn body(&mut self, body: &[FnStmt]) {
        for statement in body {
            if let Some(name) = of_statement(statement) {
                self.out.intrinsics.insert(name);
            }
            match statement {
                FnStmt::Let { value: e, .. }
                | FnStmt::Return(e)
                | FnStmt::Write(e)
                | FnStmt::Ask { question: e, .. }
                | FnStmt::Identify { identity: e, .. } => self.expr(e),
                FnStmt::Check { fields, rules, .. } => {
                    fields.iter().for_each(|(_, e)| self.expr(e));
                    for rule in rules {
                        self.expr(&rule.cond);
                        rule.names.iter().for_each(|(_, e)| self.expr(e));
                    }
                }
                FnStmt::For { from, to, body, .. } => {
                    self.expr(from);
                    self.expr(to);
                    self.body(body);
                }
                FnStmt::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    self.expr(cond);
                    self.body(then);
                    self.body(otherwise);
                }
                FnStmt::Repeat { body } => self.body(body),
                FnStmt::Defer(call) => self.body(std::slice::from_ref(&**call)),
                FnStmt::Match { of, arms } => {
                    self.expr(of);
                    for arm in arms {
                        self.body(arm);
                    }
                }
                FnStmt::Command { args, .. }
                | FnStmt::Create { args, .. }
                | FnStmt::Make { args, .. }
                | FnStmt::Act { args, .. } => {
                    for arg in args {
                        self.expr(arg);
                    }
                }
                FnStmt::Store { id, .. } => {
                    if let Some(id) = id {
                        self.expr(id);
                    }
                }
                FnStmt::Stop => {}
            }
        }
    }

    fn expr(&mut self, e: &Expr) {
        if let Some(name) = of_expr(e) {
            self.out.intrinsics.insert(name);
        }
        match e {
            Expr::Call { function, .. } => self.function(*function),
            Expr::Record { value, .. }
            | Expr::With { value, .. }
            | Expr::Field { value, .. }
            | Expr::Shape { shape: value, .. } => self.value(*value),
            Expr::Case { choice, .. } => self.choice(*choice),
            Expr::None { of } => self.ty(of),
            Expr::List { element, .. }
            | Expr::ListAt { element, .. }
            | Expr::ListAppend { element, .. } => self.ty(element),
            Expr::Equal { ty, .. } => self.ty(ty),
            _ => {}
        }
        for part in parts(e) {
            self.expr(part);
        }
    }
}

/// `concept name(Type, ...)`, as an `import` names it.
fn named(concept: &str, name: &str, params: &[&str]) -> String {
    entry_text(concept, name, Some(params))
}

fn number(dec: bool) -> &'static str {
    if dec { "Decimal" } else { "Int" }
}

/// The intrinsic whose code an expression of the run form is, if any.
pub fn of_expr(e: &Expr) -> Option<String> {
    Some(match e {
        Expr::Neg { dec, .. } => named("operator", "-", &[number(*dec)]),
        Expr::Arith { op, dec, .. } => {
            let symbol = match op {
                ArithOp::Add => "+",
                ArithOp::Sub => "-",
                ArithOp::Mul => "*",
            };
            named("operator", symbol, &[number(*dec), number(*dec)])
        }
        Expr::Order { op, dec, .. } => {
            let symbol = match op {
                OrderOp::Lt => "<",
                OrderOp::Le => "<=",
                OrderOp::Gt => ">",
                OrderOp::Ge => ">=",
            };
            named("operator", symbol, &[number(*dec), number(*dec)])
        }
        Expr::Equal { .. } => named("operator", "=", &["Item", "Item"]),
        Expr::Not(_) => named("operator", "not", &["Bool"]),
        Expr::And(..) => named("operator", "and", &["Bool", "Bool"]),
        Expr::Or(..) => named("operator", "or", &["Bool", "Bool"]),
        Expr::Implies(..) => named("operator", "implies", &["Bool", "Bool"]),
        Expr::Length(_) => named("function", "length", &["String"]),
        Expr::Trim(_) => named("function", "trim", &["String"]),
        Expr::ListCount(_) => named("function", "count", &["List"]),
        Expr::ListAt { .. } => named("function", "at", &["List", "Int"]),
        Expr::ListAppend { .. } => named("function", "append", &["List", "Item"]),
        Expr::Remainder(..) => named("function", "remainder", &["Int", "Int"]),
        Expr::IsInt(_) => named("function", "isInt", &["String"]),
        Expr::ToInt(_) => named("function", "toInt", &["String"]),
        // What the language itself does, and what only proof steps have.
        Expr::Bool(_)
        | Expr::Int(_)
        | Expr::Text(_)
        | Expr::Dec(_)
        | Expr::None { .. }
        | Expr::Some(_)
        | Expr::List { .. }
        | Expr::Record { .. }
        | Expr::With { .. }
        | Expr::Shape { .. }
        | Expr::At { .. }
        | Expr::Field { .. }
        | Expr::Param(_)
        | Expr::Let(_)
        | Expr::Call { .. }
        | Expr::Join(_)
        | Expr::IsNone(_)
        | Expr::Held(_)
        | Expr::Else { .. }
        | Expr::AggregateField { .. }
        | Expr::EntityField { .. }
        | Expr::EntityState { .. }
        | Expr::EntityWith { .. }
        | Expr::ListFind { .. }
        | Expr::ListUpdate { .. }
        | Expr::EntityMove { .. }
        | Expr::StateField { .. }
        | Expr::Entity { .. }
        | Expr::ListRemoveAt { .. }
        | Expr::ListMap { .. }
        | Expr::ListAll { .. }
        | Expr::Choose { .. }
        | Expr::Case { .. }
        | Expr::CaseOf { .. } => return None,
    })
}

/// The intrinsic a statement of a body calls itself, if any (not those of
/// its expressions).
pub fn of_statement(statement: &FnStmt) -> Option<String> {
    Some(match statement {
        FnStmt::Write(_) => named("operation", "Console.write", &["String"]),
        FnStmt::Ask { .. } => named("operation", "Console.ask", &["String"]),
        FnStmt::Store { store, op, .. } => {
            let (name, params): (&str, &[&str]) = match op {
                StoreOp::Insert => ("insert", &["Aggregate"]),
                StoreOp::Assign => ("insert", &["Unidentified"]),
                StoreOp::Get => ("get", &["Identity"]),
                StoreOp::Exists => ("exists", &["Identity"]),
                StoreOp::All => ("all", &[]),
                StoreOp::Delete => ("delete", &["Deleted"]),
            };
            named("operation", &format!("{store}.{name}"), params)
        }
        FnStmt::Identify { .. } => named("function", "withIdentity", &["Unidentified", "Identity"]),
        FnStmt::Let { .. }
        | FnStmt::For { .. }
        | FnStmt::If { .. }
        | FnStmt::Return(_)
        | FnStmt::Check { .. }
        | FnStmt::Stop
        | FnStmt::Command { .. }
        | FnStmt::Repeat { .. }
        | FnStmt::Defer(_)
        | FnStmt::Match { .. }
        | FnStmt::Create { .. }
        | FnStmt::Make { .. }
        | FnStmt::Act { .. } => return None,
    })
}

/// The expressions directly inside `e`.
fn parts(e: &Expr) -> Vec<&Expr> {
    match e {
        Expr::Bool(_)
        | Expr::Int(_)
        | Expr::Text(_)
        | Expr::Dec(_)
        | Expr::None { .. }
        | Expr::Param(_)
        | Expr::Let(_) => Vec::new(),
        Expr::Some(of)
        | Expr::Shape { of, .. }
        | Expr::At { of, .. }
        | Expr::Field { of, .. }
        | Expr::Neg { of, .. }
        | Expr::Not(of)
        | Expr::Length(of)
        | Expr::Trim(of)
        | Expr::ListCount(of)
        | Expr::IsInt(of)
        | Expr::ToInt(of)
        | Expr::IsNone(of)
        | Expr::Held(of)
        | Expr::AggregateField { of, .. }
        | Expr::EntityField { of, .. }
        | Expr::EntityState { of, .. }
        | Expr::StateField { of, .. }
        | Expr::Case { of, .. }
        | Expr::CaseOf { of, .. } => vec![of],
        Expr::List { items, .. } | Expr::Record { fields: items, .. } | Expr::Join(items) => {
            items.iter().collect()
        }
        Expr::Call { args, .. } => args.iter().collect(),
        Expr::With { base, fields, .. } => std::iter::once(&**base)
            .chain(fields.iter().map(|(_, e)| e))
            .collect(),
        Expr::EntityMove { of, fields, .. } => std::iter::once(&**of).chain(fields).collect(),
        Expr::Entity { fields, start, .. } => fields
            .iter()
            .chain(start.iter().flat_map(|(_, held)| held))
            .collect(),
        Expr::EntityWith { of, fields, .. } => std::iter::once(&**of)
            .chain(fields.iter().map(|(_, e)| e))
            .collect(),
        Expr::Arith { left, right, .. }
        | Expr::Order { left, right, .. }
        | Expr::Equal { left, right, .. }
        | Expr::And(left, right)
        | Expr::Or(left, right)
        | Expr::Implies(left, right)
        | Expr::Remainder(left, right) => vec![left, right],
        Expr::ListAt { of, position, .. } | Expr::ListRemoveAt { of, position } => {
            vec![of, position]
        }
        Expr::ListAppend { of, item, .. }
        | Expr::ListMap { of, item }
        | Expr::ListAll { of, item, .. } => vec![of, item],
        Expr::Else { of, otherwise, .. } => vec![of, otherwise],
        Expr::ListFind { of, key, .. } => vec![of, key],
        Expr::ListUpdate { of, position, item } => vec![of, position, item],
        Expr::Choose {
            cond,
            then,
            otherwise,
        } => vec![cond, then, otherwise],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::standard::FILES;

    /// Every intrinsic of the standard library that does something when a
    /// program runs, named as [`used`] names it.
    fn declared() -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for (path, text) in FILES {
            let file = entia_syntax::parse_source(path, text.as_bytes()).lower();
            let types = |params: &[entia_syntax::ast::Param]| -> Vec<String> {
                params.iter().map(|p| p.ty.name.text.clone()).collect()
            };
            if let Some(function) = &file.function
                && function.intrinsic.is_some()
            {
                let params = types(&function.params);
                let params: Vec<&str> = params.iter().map(String::as_str).collect();
                out.insert(match &function.operator {
                    Some(symbol) => named("operator", &symbol.text, &params),
                    None => named("function", &function.name.text, &params),
                });
            }
            if let Some(operation) = &file.operation {
                let params = types(&operation.params);
                let params: Vec<&str> = params.iter().map(String::as_str).collect();
                let name = format!("{}.{}", operation.effect.text, operation.name.text);
                out.insert(named("operation", &name, &params));
            }
        }
        out
    }

    fn every_expr() -> Vec<Expr> {
        let x = || Box::new(Expr::Int(1));
        let mut out = Vec::new();
        for dec in [false, true] {
            out.push(Expr::Neg { dec, of: x() });
            for op in [ArithOp::Add, ArithOp::Sub, ArithOp::Mul] {
                out.push(Expr::Arith {
                    op,
                    dec,
                    left: x(),
                    right: x(),
                });
            }
            for op in [OrderOp::Lt, OrderOp::Le, OrderOp::Gt, OrderOp::Ge] {
                out.push(Expr::Order {
                    op,
                    dec,
                    left: x(),
                    right: x(),
                });
            }
        }
        out.extend([
            Expr::Equal {
                ty: Ty::Int,
                left: x(),
                right: x(),
            },
            Expr::Not(x()),
            Expr::And(x(), x()),
            Expr::Or(x(), x()),
            Expr::Implies(x(), x()),
            Expr::Length(x()),
            Expr::Trim(x()),
            Expr::ListCount(x()),
            Expr::ListAt {
                element: Ty::Int,
                of: x(),
                position: x(),
            },
            Expr::ListAppend {
                element: Ty::Int,
                of: x(),
                item: x(),
            },
            Expr::Remainder(x(), x()),
            Expr::IsInt(x()),
            Expr::ToInt(x()),
        ]);
        out
    }

    fn every_statement() -> Vec<FnStmt> {
        let mut out = vec![
            FnStmt::Write(Expr::Text(String::new())),
            FnStmt::Ask {
                slot: 0,
                question: Expr::Text(String::new()),
            },
            FnStmt::Identify {
                slot: 0,
                source: 0,
                aggregate: "Order".into(),
                identity: Expr::Int(1),
            },
        ];
        for store in crate::standard::STORES {
            for op in [
                StoreOp::Insert,
                StoreOp::Assign,
                StoreOp::Get,
                StoreOp::Exists,
                StoreOp::All,
                StoreOp::Delete,
            ] {
                out.push(FnStmt::Store {
                    store: store.to_string(),
                    op,
                    slot: 0,
                    aggregate: "Order".into(),
                    id: None,
                });
            }
        }
        out
    }

    /// Every name the run form gives is an intrinsic of the standard
    /// library, as it declares it.
    fn every_name() -> Vec<String> {
        let exprs = every_expr();
        let statements = every_statement();
        exprs
            .iter()
            .filter_map(of_expr)
            .chain(statements.iter().filter_map(of_statement))
            .collect()
    }

    #[test]
    fn names_are_declarations_of_standard() {
        let declared = declared();
        for name in every_name() {
            assert!(
                declared.contains(&name),
                "`{name}` is not an intrinsic of standard: {declared:#?}"
            );
        }
    }

    /// Every intrinsic of the standard library that does something at a
    /// run is named by some part of the run form; `constantsOf` is not
    /// there, since the compiler writes out the list it gives (SPEC.md
    /// §7.42.9) before the run form.
    #[test]
    fn every_intrinsic_of_standard_is_named() {
        let named: BTreeSet<String> = every_name().into_iter().collect();
        let missing: Vec<String> = declared()
            .into_iter()
            .filter(|d| !named.contains(d) && d != "function constantsOf()")
            .collect();
        assert!(missing.is_empty(), "not named by the run form: {missing:?}");
    }
}
