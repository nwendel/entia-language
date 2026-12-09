//! Proves value invariants and `requires` clauses (SPEC.md §7.19).
//!
//! For every function and every value invariant of the run form, each
//! place marked `At` (a `Name { }`, a `with { }`, a call) gives proof
//! obligations: the invariants of the value built there, or the callee's
//! `requires`. An obligation is a formula over the function's parameters;
//! it is written as an SMT-LIB script (`script`, pure text, tested without
//! a solver) and Z3 decides it.
//!
//! TRUSTED: this translation and Z3's answer "unsat". A counterexample is
//! shown as Z3 gives it. What is proved is stated in SPEC.md §7.19.4; the
//! Lean statement of soundness is an open obligation (PLAN.md X3).

use entia_check::core::Ty;
use entia_check::run::{ArithOp, Expr, FnStmt, Function, OrderOp, Program, Requires};
use entia_diagnostics::{Code, Diagnostic, ExampleValue, Rule, Span};
use std::collections::BTreeMap;
use std::fmt::Write as _;

/// The Z3 version linked in.
pub fn solver_version() -> String {
    z3::full_version().to_string()
}

/// A symbolic value: the shape of the data with SMT terms at the leaves.
#[derive(Debug, Clone)]
enum Sym {
    Bool(String),
    Int(String),
    Dec(String),
    /// A `String`, `Date` or `Instant`: an integer that stands for the
    /// text (only equality is defined on text, SPEC.md §7.17.5).
    Text(String),
    Record(usize, Vec<Sym>),
    Option {
        some: String,
        value: Box<Sym>,
    },
    /// `Some`: the elements are known; `None`: a list about which nothing
    /// is known.
    List(Option<Vec<Sym>>),
}

/// What an obligation is about, for the message.
enum Goal {
    Invariant { value: String, name: String },
    Requires { function: String, name: String },
}

struct Obligation {
    site: usize,
    goal: Goal,
    /// The facts in force at the place: the path through `and`, `or` and
    /// `implies` that leads there.
    path: Vec<String>,
    term: String,
    /// A value about which nothing is known was in play when the
    /// obligation arose: a model is then not a counterexample.
    approximate: bool,
}

/// A call of the function being proved to itself (SPEC.md §7.17.4).
struct SelfCall {
    site: usize,
    path: Vec<String>,
    args: Vec<Sym>,
}

/// The symbolic evaluation of one function or invariant.
struct Unit<'p> {
    program: &'p Program,
    /// Every constant declared, with its sort, in order.
    consts: Vec<(String, &'static str)>,
    /// The constants that stand for the parameters, with what they are
    /// called in a counterexample.
    shown: Vec<(String, String)>,
    /// The constants that stand for a text.
    text_names: Vec<String>,
    /// Text literals and the integers that stand for them.
    texts: BTreeMap<String, usize>,
    /// A constant about which nothing is known was needed: a model is then
    /// not a counterexample.
    approximate: bool,
    fresh: usize,
    obligations: Vec<Obligation>,
    /// The conditions under which the place being read is reached.
    guards: Vec<String>,
    /// What is known of the results of calls that are not read through:
    /// they are valid, where the call is reached.
    extra: Vec<String>,
    /// The functions being read: the one proved, then the ones called.
    stack: Vec<usize>,
    self_calls: Vec<SelfCall>,
}

struct Env {
    params: Vec<Sym>,
    /// The let slots that have a value so far.
    lets: Vec<Option<Sym>>,
}

fn quoted(name: &str) -> String {
    format!("|{name}|")
}

impl<'p> Unit<'p> {
    fn new(program: &'p Program) -> Unit<'p> {
        Unit {
            program,
            consts: Vec::new(),
            shown: Vec::new(),
            text_names: Vec::new(),
            texts: BTreeMap::new(),
            approximate: false,
            fresh: 0,
            obligations: Vec::new(),
            guards: Vec::new(),
            extra: Vec::new(),
            stack: Vec::new(),
            self_calls: Vec::new(),
        }
    }

    fn constant(&mut self, name: &str, sort: &'static str, show: Option<&str>) -> String {
        let term = quoted(name);
        self.consts.push((term.clone(), sort));
        if let Some(show) = show {
            self.shown.push((term.clone(), show.to_string()));
        }
        term
    }

    fn unknown(&mut self, sort: &'static str) -> String {
        self.fresh += 1;
        self.approximate = true;
        let name = format!("unknown {}", self.fresh);
        self.constant(&name, sort, None)
    }

    fn text(&mut self, text: &str) -> String {
        let next = self.texts.len();
        self.texts
            .entry(text.to_string())
            .or_insert(next)
            .to_string()
    }

    /// A value of type `ty` about which nothing is known but its type.
    /// `show`: it is a parameter (or part of one) with this name.
    fn any(&mut self, ty: &Ty, name: &str, show: bool) -> Sym {
        let shown = show.then_some(name);
        match ty {
            Ty::Bool => Sym::Bool(self.constant(name, "Bool", shown)),
            Ty::Int => Sym::Int(self.constant(name, "Int", shown)),
            Ty::Decimal => Sym::Dec(self.constant(name, "Real", shown)),
            Ty::String | Ty::Date | Ty::Instant | Ty::AggregateRef(_) | Ty::EntityRef(_) => {
                let term = self.constant(name, "Int", shown);
                self.text_names.push(term.clone());
                Sym::Text(term)
            }
            Ty::Option(inner) => {
                let set = format!("{name} is set");
                Sym::Option {
                    some: self.constant(&set, "Bool", show.then_some(set.as_str())),
                    value: Box::new(self.any(inner, name, show)),
                }
            }
            Ty::List(_) => Sym::List(None),
            Ty::ValueRef(value) => {
                let index = self.value_index(value);
                let fields = self.program.values[index].fields.clone();
                Sym::Record(
                    index,
                    fields
                        .iter()
                        .map(|f| self.any(&f.ty, &format!("{name}.{}", f.name), show))
                        .collect(),
                )
            }
        }
    }

    fn value_index(&self, name: &str) -> usize {
        self.program
            .values
            .iter()
            .position(|v| v.name == name)
            .expect("a declared value")
    }

    /// The invariants of every value in `sym`, as one list of facts.
    fn valid(&mut self, sym: &Sym, out: &mut Vec<String>) {
        match sym {
            Sym::Record(value, fields) => {
                for field in fields {
                    self.valid(field, out);
                }
                for term in self.invariants(*value, fields) {
                    out.push(term.1);
                }
            }
            Sym::Option { some, value } => {
                let mut inner = Vec::new();
                self.valid(value, &mut inner);
                for fact in inner {
                    out.push(format!("(=> {some} {fact})"));
                }
            }
            // Nothing reads the elements of a list (SPEC.md §7.17.3).
            Sym::List(_) | Sym::Bool(_) | Sym::Int(_) | Sym::Dec(_) | Sym::Text(_) => {}
        }
    }

    /// The invariants of the value `value` on these fields: name and term.
    fn invariants(&mut self, value: usize, fields: &[Sym]) -> Vec<(String, String)> {
        let program = self.program;
        program
            .invariants
            .iter()
            .filter(|i| i.value == value)
            .map(|i| {
                let env = Env {
                    params: fields.to_vec(),
                    lets: Vec::new(),
                };
                (i.name.clone(), self.boolean(&env, &i.expr, None))
            })
            .collect()
    }

    fn boolean(&mut self, env: &Env, e: &Expr, path: Option<&[String]>) -> String {
        match self.eval(env, e, path) {
            Sym::Bool(term) => term,
            other => unreachable!("a Bool expression gave {other:?}"),
        }
    }

    fn equal(&mut self, a: &Sym, b: &Sym) -> String {
        match (a, b) {
            (Sym::Bool(a), Sym::Bool(b))
            | (Sym::Int(a), Sym::Int(b))
            | (Sym::Dec(a), Sym::Dec(b))
            | (Sym::Text(a), Sym::Text(b)) => format!("(= {a} {b})"),
            (Sym::Record(_, a), Sym::Record(_, b)) => self.all_equal(a, b),
            (Sym::Option { some: a, value: x }, Sym::Option { some: b, value: y }) => {
                let inner = self.equal(x, y);
                format!("(and (= {a} {b}) (=> {a} {inner}))")
            }
            (Sym::List(Some(a)), Sym::List(Some(b))) if a.len() == b.len() => self.all_equal(a, b),
            (Sym::List(Some(_)), Sym::List(Some(_))) => "false".to_string(),
            (Sym::List(_), Sym::List(_)) => self.unknown("Bool"),
            (a, b) => unreachable!("compared {a:?} with {b:?}"),
        }
    }

    fn all_equal(&mut self, a: &[Sym], b: &[Sym]) -> String {
        let parts: Vec<String> = a.iter().zip(b).map(|(a, b)| self.equal(a, b)).collect();
        match parts.len() {
            0 => "true".to_string(),
            _ => format!("(and true {})", parts.join(" ")),
        }
    }

    fn function(&self, index: usize) -> &'p Function {
        &self.program.functions[index]
    }

    /// The value of an expression. `path`: obligations are collected, under
    /// these facts; `None`: the expression is only read (a callee's body,
    /// an invariant), its own obligations are proved where it is declared.
    fn eval(&mut self, env: &Env, e: &Expr, path: Option<&[String]>) -> Sym {
        match e {
            Expr::Bool(b) => Sym::Bool(b.to_string()),
            Expr::Int(n) if *n < 0 => Sym::Int(format!("(- {})", n.unsigned_abs())),
            Expr::Int(n) => Sym::Int(n.to_string()),
            Expr::Text(text) => Sym::Text(self.text(text)),
            Expr::Dec(digits) => {
                let (negative, digits) = match digits.strip_prefix('-') {
                    Some(rest) => (true, rest),
                    None => (false, digits.as_str()),
                };
                let term = match digits.contains('.') {
                    true => digits.to_string(),
                    false => format!("{digits}.0"),
                };
                Sym::Dec(match negative {
                    true => format!("(- {term})"),
                    false => term,
                })
            }
            Expr::None { of } => {
                self.fresh += 1;
                let name = format!("none {}", self.fresh);
                Sym::Option {
                    some: "false".to_string(),
                    value: Box::new(self.any(of, &name, false)),
                }
            }
            Expr::Some(inner) => Sym::Option {
                some: "true".to_string(),
                value: Box::new(self.eval(env, inner, path)),
            },
            Expr::List { items, .. } => Sym::List(Some(
                items.iter().map(|i| self.eval(env, i, path)).collect(),
            )),
            Expr::Record { value, fields } => Sym::Record(
                *value,
                fields.iter().map(|f| self.eval(env, f, path)).collect(),
            ),
            Expr::With { base, fields, .. } => {
                let Sym::Record(value, mut old) = self.eval(env, base, path) else {
                    unreachable!("`with` on a value");
                };
                for (index, new) in fields {
                    old[*index] = self.eval(env, new, path);
                }
                Sym::Record(value, old)
            }
            Expr::Shape { of, shape, fields } => {
                let Sym::Record(_, own) = self.eval(env, of, path) else {
                    unreachable!("a shape of a value");
                };
                Sym::Record(*shape, fields.iter().map(|f| own[*f].clone()).collect())
            }
            Expr::Field { of, field, .. } => match self.eval(env, of, path) {
                Sym::Record(_, fields) => fields[*field].clone(),
                other => unreachable!("a field of {other:?}"),
            },
            Expr::Param(p) => env.params[*p].clone(),
            Expr::Let(k) => env.lets[*k].clone().expect("a let is read after it is set"),
            Expr::Call { function, args } => {
                let args: Vec<Sym> = args.iter().map(|a| self.eval(env, a, path)).collect();
                self.call(*function, args)
            }
            Expr::At { site, of } => self.at(env, *site, of, path),
            Expr::Neg { of, .. } => match self.eval(env, of, path) {
                Sym::Int(a) => Sym::Int(format!("(- {a})")),
                Sym::Dec(a) => Sym::Dec(format!("(- {a})")),
                other => unreachable!("negated {other:?}"),
            },
            Expr::Arith {
                op, left, right, ..
            } => {
                let op = match op {
                    ArithOp::Add => "+",
                    ArithOp::Sub => "-",
                    ArithOp::Mul => "*",
                };
                match (self.eval(env, left, path), self.eval(env, right, path)) {
                    (Sym::Int(a), Sym::Int(b)) => Sym::Int(format!("({op} {a} {b})")),
                    (Sym::Dec(a), Sym::Dec(b)) => Sym::Dec(format!("({op} {a} {b})")),
                    other => unreachable!("arithmetic on {other:?}"),
                }
            }
            Expr::Order {
                op, left, right, ..
            } => {
                let op = match op {
                    OrderOp::Lt => "<",
                    OrderOp::Le => "<=",
                    OrderOp::Gt => ">",
                    OrderOp::Ge => ">=",
                };
                match (self.eval(env, left, path), self.eval(env, right, path)) {
                    (Sym::Int(a), Sym::Int(b)) | (Sym::Dec(a), Sym::Dec(b)) => {
                        Sym::Bool(format!("({op} {a} {b})"))
                    }
                    other => unreachable!("order on {other:?}"),
                }
            }
            Expr::Equal { left, right, .. } => {
                let (a, b) = (self.eval(env, left, path), self.eval(env, right, path));
                Sym::Bool(self.equal(&a, &b))
            }
            Expr::Not(inner) => Sym::Bool(format!("(not {})", self.boolean(env, inner, path))),
            // The right side is only reached when the left side does not
            // decide (SPEC.md §12.8): that is a fact there.
            Expr::And(left, right) => self.short(env, left, right, path, "and", false),
            Expr::Or(left, right) => self.short(env, left, right, path, "or", true),
            Expr::Implies(left, right) => self.short(env, left, right, path, "=>", false),
        }
    }

    fn short(
        &mut self,
        env: &Env,
        left: &Expr,
        right: &Expr,
        path: Option<&[String]>,
        op: &str,
        negated: bool,
    ) -> Sym {
        let a = self.boolean(env, left, path);
        let inner: Option<Vec<String>> = path.map(|facts| {
            let mut facts = facts.to_vec();
            facts.push(match negated {
                true => format!("(not {a})"),
                false => a.clone(),
            });
            facts
        });
        self.guards.push(match negated {
            true => format!("(not {a})"),
            false => a.clone(),
        });
        let b = self.boolean(env, right, inner.as_deref());
        self.guards.pop();
        Sym::Bool(format!("({op} {a} {b})"))
    }

    /// The result of a call: the callee's body on the arguments. A call
    /// to a function that is being read already (a function that calls
    /// itself, SPEC.md §7.17.4) is not read through: its result is a
    /// valid value of the result type about which nothing else is known.
    fn call(&mut self, function: usize, args: Vec<Sym>) -> Sym {
        let callee = self.function(function);
        if self.stack.contains(&function) {
            self.fresh += 1;
            self.approximate = true;
            let name = format!("result {}", self.fresh);
            let result = self.any(&callee.result, &name, false);
            let mut facts = Vec::new();
            self.valid(&result, &mut facts);
            let reached = match self.guards.len() {
                0 => "true".to_string(),
                _ => format!("(and true {})", self.guards.join(" ")),
            };
            for fact in facts {
                self.extra.push(format!("(=> {reached} {fact})"));
            }
            return result;
        }
        let mut env = Env {
            params: args,
            lets: vec![None; callee.let_types.len()],
        };
        self.stack.push(function);
        let result = self.block(&mut env, &callee.body, None);
        self.stack.pop();
        result
    }

    /// `a` where `cond` holds and `b` where it does not.
    fn choose(&mut self, cond: &str, a: Sym, b: Sym) -> Sym {
        let ite = |a: &str, b: &str| format!("(ite {cond} {a} {b})");
        match (a, b) {
            (Sym::Bool(a), Sym::Bool(b)) => Sym::Bool(ite(&a, &b)),
            (Sym::Int(a), Sym::Int(b)) => Sym::Int(ite(&a, &b)),
            (Sym::Dec(a), Sym::Dec(b)) => Sym::Dec(ite(&a, &b)),
            (Sym::Text(a), Sym::Text(b)) => Sym::Text(ite(&a, &b)),
            (Sym::Record(value, a), Sym::Record(_, b)) => Sym::Record(
                value,
                a.into_iter()
                    .zip(b)
                    .map(|(a, b)| self.choose(cond, a, b))
                    .collect(),
            ),
            (Sym::Option { some: a, value: x }, Sym::Option { some: b, value: y }) => Sym::Option {
                some: ite(&a, &b),
                value: Box::new(self.choose(cond, *x, *y)),
            },
            (Sym::List(Some(a)), Sym::List(Some(b))) if a.len() == b.len() => Sym::List(Some(
                a.into_iter()
                    .zip(b)
                    .map(|(a, b)| self.choose(cond, a, b))
                    .collect(),
            )),
            (Sym::List(_), Sym::List(_)) => Sym::List(None),
            (a, b) => unreachable!("chose between {a:?} and {b:?}"),
        }
    }

    /// What a block returns (every block ends with a `return`, SPEC.md
    /// §7.17.2). Inside an `if` its condition is a fact, and after an
    /// `if` without `else` the condition is known to be false.
    fn block(&mut self, env: &mut Env, block: &[FnStmt], path: Option<&[String]>) -> Sym {
        let mut facts: Option<Vec<String>> = path.map(<[String]>::to_vec);
        let with = |facts: &Option<Vec<String>>, fact: &str| {
            facts.as_ref().map(|facts| {
                let mut facts = facts.clone();
                facts.push(fact.to_string());
                facts
            })
        };
        let mut guards = 0;
        // The `if`s without `else` passed so far: condition and result.
        let mut earlier: Vec<(String, Sym)> = Vec::new();
        let mut result = None;
        for statement in block {
            match statement {
                FnStmt::Let { slot, value } => {
                    let value = self.eval(env, value, facts.as_deref());
                    env.lets[*slot] = Some(value);
                }
                FnStmt::Return(value) => {
                    result = Some(self.eval(env, value, facts.as_deref()));
                    break;
                }
                FnStmt::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    let cond = self.boolean(env, cond, facts.as_deref());
                    let not = format!("(not {cond})");
                    self.guards.push(cond.clone());
                    let then = self.block(env, then, with(&facts, &cond).as_deref());
                    self.guards.pop();
                    self.guards.push(not.clone());
                    if otherwise.is_empty() {
                        guards += 1;
                        facts = with(&facts, &not);
                        earlier.push((cond, then));
                    } else {
                        let other = self.block(env, otherwise, with(&facts, &not).as_deref());
                        self.guards.pop();
                        result = Some(self.choose(&cond, then, other));
                        break;
                    }
                }
            }
        }
        self.guards.truncate(self.guards.len() - guards);
        let mut result = result.expect("a block ends with a return");
        for (cond, then) in earlier.into_iter().rev() {
            result = self.choose(&cond, then, result);
        }
        result
    }

    /// A marked place: what is built or called there, and with `path` the
    /// obligations it gives.
    fn at(&mut self, env: &Env, site: usize, of: &Expr, path: Option<&[String]>) -> Sym {
        let Some(facts) = path else {
            return self.eval(env, of, None);
        };
        if let Expr::Call { function, args } = of {
            let args: Vec<Sym> = args.iter().map(|a| self.eval(env, a, path)).collect();
            let callee = self.function(*function);
            for requires in &callee.requires {
                let inner = Env {
                    params: args.clone(),
                    lets: Vec::new(),
                };
                let term = self.boolean(&inner, &requires.expr, None);
                self.obligations.push(Obligation {
                    site,
                    goal: Goal::Requires {
                        function: callee.name.clone(),
                        name: requires.name.clone(),
                    },
                    path: facts.to_vec(),
                    term,
                    approximate: self.approximate,
                });
            }
            if self.stack.first() == Some(function) {
                self.self_calls.push(SelfCall {
                    site,
                    path: facts.to_vec(),
                    args: args.clone(),
                });
            }
            return self.call(*function, args);
        }
        let built = self.eval(env, of, path);
        if let Sym::Record(value, fields) = &built {
            let name = self.program.values[*value].name.clone();
            for (invariant, term) in self.invariants(*value, fields) {
                self.obligations.push(Obligation {
                    site,
                    goal: Goal::Invariant {
                        value: name.clone(),
                        name: invariant,
                    },
                    path: facts.to_vec(),
                    term,
                    approximate: self.approximate,
                });
            }
        }
        built
    }

    /// The SMT-LIB script that is unsatisfiable exactly when the
    /// obligation follows from the facts.
    fn script(&self, assumed: &[String], obligation: &Obligation) -> String {
        let mut out = String::new();
        for (name, sort) in &self.consts {
            let _ = writeln!(out, "(declare-const {name} {sort})");
        }
        for fact in assumed.iter().chain(&self.extra).chain(&obligation.path) {
            let _ = writeln!(out, "(assert {fact})");
        }
        let _ = writeln!(out, "(assert (not {}))", obligation.term);
        out
    }
}

impl Unit<'_> {
    /// A function that calls itself ends (SPEC.md §7.17.4): some measure,
    /// an `Int` parameter or the difference of two, is at least 0 at
    /// every call to itself and smaller in the call.
    fn ends(
        &self,
        params: &[Sym],
        assumed: &[String],
        subject: &Subject<'_>,
        name: &str,
        out: &mut Vec<Diagnostic>,
    ) {
        let Some(first) = self.self_calls.first() else {
            return;
        };
        let ints: Vec<usize> = (0..params.len())
            .filter(|&p| matches!(params[p], Sym::Int(_)))
            .collect();
        let int = |syms: &[Sym], p: usize| match &syms[p] {
            Sym::Int(term) => term.clone(),
            other => unreachable!("an Int parameter is {other:?}"),
        };
        // A parameter `p`, or the difference `q - p` of two.
        let mut measures: Vec<(usize, Option<usize>)> = ints.iter().map(|&p| (p, None)).collect();
        for &p in &ints {
            measures.extend(ints.iter().filter(|&&q| q != p).map(|&q| (p, Some(q))));
        }
        let measure = |&(p, q): &(usize, Option<usize>), syms: &[Sym]| match q {
            None => int(syms, p),
            Some(q) => format!("(- {} {})", int(syms, q), int(syms, p)),
        };
        let proved = measures.iter().any(|m| {
            self.self_calls.iter().all(|call| {
                let before = measure(m, params);
                let obligation = Obligation {
                    site: call.site,
                    goal: Goal::Requires {
                        function: String::new(),
                        name: String::new(),
                    },
                    path: call.path.clone(),
                    term: format!(
                        "(and (>= {before} 0) (< {} {before}))",
                        measure(m, &call.args)
                    ),
                    approximate: true,
                };
                matches!(solve(&self.script(assumed, &obligation)), Answer::Proved)
            })
        });
        if !proved {
            out.push(Diagnostic::new(
                Code::MayNotEnd,
                subject.path,
                subject.sites[first.site],
                format!(
                    "cannot prove that `{name}` always ends: for the calls to itself, no \
                     `Int` parameter (or difference of two) is shown to be at least 0 and to \
                     get smaller in the call"
                ),
            ));
        }
    }
}

/// What the solver said about one script.
enum Answer {
    Proved,
    /// Not valid: the model, as Z3 prints it.
    Broken(String),
    Unknown,
}

/// The resource limit of one proof: the same on every machine.
const BUDGET: u32 = 5_000_000;

fn solve(script: &str) -> Answer {
    let solver = z3::Solver::new();
    let mut params = z3::Params::new();
    params.set_u32("rlimit", BUDGET);
    if solver.set_params(&params).is_err() || solver.load_smtlib2(script).is_err() {
        return Answer::Unknown;
    }
    match solver.check() {
        z3::SatResult::Unsat => Answer::Proved,
        z3::SatResult::Unknown => Answer::Unknown,
        z3::SatResult::Sat => match solver.get_model() {
            Some(model) => Answer::Broken(model.to_string()),
            None => Answer::Unknown,
        },
    }
}

/// The value the model gives a constant: Z3 prints `name -> value` lines.
fn model_value<'m>(model: &'m str, constant: &str) -> Option<&'m str> {
    let name = constant.trim_matches('|');
    model
        .lines()
        .find_map(|line| line.trim().strip_prefix(name)?.strip_prefix(" -> "))
        .map(str::trim)
}

/// A model value as Entia writes it: `(- 5)` is `-5`, `(/ 1.0 2.0)` is
/// `0.5`, `2.0` is `2.0`.
fn shown_value(value: &str) -> String {
    let flat: String = value.split_whitespace().collect::<Vec<_>>().join(" ");
    if let Some(inner) = flat.strip_prefix("(- ").and_then(|v| v.strip_suffix(')')) {
        return format!("-{}", shown_value(inner));
    }
    if let Some(inner) = flat.strip_prefix("(/ ").and_then(|v| v.strip_suffix(')'))
        && let Some((n, d)) = inner.split_once(' ')
        && let (Ok(n), Ok(d)) = (n.parse::<f64>(), d.parse::<f64>())
        && d != 0.0
    {
        return format!("{}", n / d);
    }
    flat
}

impl Unit<'_> {
    /// The parameters of a model, as `name = value`, at most six.
    fn example(&self, model: &str) -> Vec<ExampleValue> {
        let mut parts = Vec::new();
        for (constant, name) in &self.shown {
            let Some(value) = model_value(model, constant) else {
                continue;
            };
            let sort = self
                .consts
                .iter()
                .find(|(c, _)| c == constant)
                .map_or("Int", |(_, s)| s);
            let text = self.texts.iter().find(|(_, id)| id.to_string() == value);
            let value = match (sort, name.ends_with(" is set")) {
                (_, true) => value.to_string(),
                ("Int", false) if self.is_text(constant) => match text {
                    Some((text, _)) => format!("\"{text}\""),
                    None => format!("\"text {value}\""),
                },
                _ => shown_value(value),
            };
            parts.push(ExampleValue {
                name: name.clone(),
                value,
            });
            if parts.len() == 6 {
                break;
            }
        }
        parts
    }

    fn is_text(&self, constant: &str) -> bool {
        self.text_names.iter().any(|c| c == constant)
    }
}

/// One function or invariant to prove: its file, the places of its marks,
/// its parameters (name and type), what is assumed, and its expressions.
struct Subject<'p> {
    path: &'p str,
    sites: &'p [Span],
    params: Vec<(&'p str, &'p Ty)>,
    requires: &'p [Requires],
    body: Body<'p>,
}

enum Body<'p> {
    /// An invariant.
    Expr(&'p Expr),
    /// The function with this index.
    Function(usize),
}

fn prove_subject(program: &Program, subject: &Subject<'_>, out: &mut Vec<Diagnostic>) {
    let mut unit = Unit::new(program);
    let params: Vec<Sym> = subject
        .params
        .iter()
        .map(|(name, ty)| unit.any(ty, name, true))
        .collect();
    // Values are always valid, and `requires` holds inside the function
    // (SPEC.md §7.19.4).
    let mut assumed = Vec::new();
    for param in &params {
        unit.valid(param, &mut assumed);
    }
    let mut env = Env {
        params,
        lets: match subject.body {
            Body::Expr(_) => Vec::new(),
            Body::Function(k) => vec![None; program.functions[k].let_types.len()],
        },
    };
    // What `requires` itself builds or calls is proved without it.
    let about_parameters = assumed.len();
    for requires in subject.requires {
        let term = unit.boolean(&env, &requires.expr, Some(&[]));
        assumed.push(term);
    }
    let in_requires = unit.obligations.len();
    match subject.body {
        Body::Expr(body) => {
            unit.eval(&env, body, Some(&[]));
        }
        Body::Function(k) => {
            unit.stack.push(k);
            unit.block(&mut env, &program.functions[k].body, Some(&[]));
            unit.ends(
                &env.params,
                &assumed,
                subject,
                &program.functions[k].name,
                out,
            );
        }
    }

    for (index, obligation) in unit.obligations.iter().enumerate() {
        let assumed = match index < in_requires {
            true => &assumed[..about_parameters],
            false => &assumed[..],
        };
        let script = unit.script(assumed, obligation);
        let what = match &obligation.goal {
            Goal::Invariant { value, name } => {
                format!("the invariant `{name}` of `{value}`")
            }
            Goal::Requires { function, name } => format!("the rule `{name}` of `{function}`"),
        };
        let rule = match &obligation.goal {
            Goal::Invariant { value, name } => Rule {
                kind: "invariant",
                name: name.clone(),
                of: value.clone(),
            },
            Goal::Requires { function, name } => Rule {
                kind: "requires",
                name: name.clone(),
                of: function.clone(),
            },
        };
        let span = subject.sites[obligation.site];
        match solve(&script) {
            Answer::Proved => {}
            Answer::Broken(model) if !obligation.approximate => {
                let values = unit.example(&model);
                let example = values
                    .iter()
                    .map(|v| format!("{} = {}", v.name, v.value))
                    .collect::<Vec<_>>()
                    .join(", ");
                let message = match example.is_empty() {
                    true => format!("{what} does not hold here"),
                    false => format!("{what} does not hold here when {example}"),
                };
                let mut diagnostic = Diagnostic::new(Code::RuleBroken, subject.path, span, message);
                if !example.is_empty() {
                    diagnostic = diagnostic.with_found(example);
                }
                out.push(diagnostic.with_rule(rule, values));
            }
            Answer::Broken(_) | Answer::Unknown => out.push(
                Diagnostic::new(
                    Code::CannotProve,
                    subject.path,
                    span,
                    format!(
                        "cannot prove that {what} holds here; state what makes it true in a \
                         `requires`, or in an invariant of a value it reads"
                    ),
                )
                .with_rule(rule, Vec::new()),
            ),
        }
    }
}

/// Proves every obligation of an accepted program (SPEC.md §7.19.4). The
/// diagnostics are `E0310` (it can be false, with an example) and `E0311`
/// (not proved).
pub fn prove(program: &Program) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for (index, function) in program.functions.iter().enumerate() {
        let subject = Subject {
            path: &function.path,
            sites: &function.sites,
            params: function
                .params
                .iter()
                .map(|p| (p.name.as_str(), &p.ty))
                .collect(),
            requires: &function.requires,
            body: Body::Function(index),
        };
        prove_subject(program, &subject, &mut out);
    }
    for invariant in &program.invariants {
        let subject = Subject {
            path: &invariant.path,
            sites: &invariant.sites,
            params: program.values[invariant.value]
                .fields
                .iter()
                .map(|f| (f.name.as_str(), &f.ty))
                .collect(),
            requires: &[],
            body: Body::Expr(&invariant.expr),
        };
        prove_subject(program, &subject, &mut out);
    }
    out.sort_by(|a, b| (&a.file, a.span.start).cmp(&(&b.file, b.span.start)));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn model_values_are_read() {
        let model = "a.amount -> (- 1.0)\nn -> 7\nh -> (/ 1.0 2.0)\n";
        assert_eq!(model_value(model, "|a.amount|"), Some("(- 1.0)"));
        assert_eq!(model_value(model, "|n|"), Some("7"));
        assert_eq!(shown_value("(- 1.0)"), "-1.0");
        assert_eq!(shown_value(model_value(model, "|h|").unwrap()), "0.5");
    }
}
