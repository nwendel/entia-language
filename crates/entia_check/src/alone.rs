//! Constants on their own (SPEC.md §7.42.3): which names mean one. The syntax
//! reads `howTrue` as the name of a parameter or a `let`. Where nothing in
//! the body, or in the declaration whose rule it is, has that name, and the
//! file knows a constant by it, it is that constant from here on, as
//! `Int.zero` is; so nothing after this tells the two apart.
//!
//! And which calls are of a constant that is a function (§7.50.3): `small(3)`,
//! and `Int.small(3)`, which the syntax reads as the call of an operation.

use crate::File;
use crate::names::Names;
use entia_diagnostics::{Span, written};
use entia_syntax::ParsedFile;
use entia_syntax::ast::{
    ActionKind, Decl, DeclKind, Name, OWN, SourceFile, Statement, TypeParameter, ValueExpr,
    ValueExprKind,
};
use std::collections::{HashMap, HashSet};

/// Makes the names in `files` that mean a constant on its own, and the calls
/// of a constant, uses of it. `parsed` are the same files.
pub(crate) fn resolve(parsed: &[&ParsedFile], files: &mut [SourceFile]) {
    let names = Names::new((parsed.iter().zip(&*files)).map(|(f, syntax)| File {
        path: &f.file,
        syntax,
    }));
    // A constant that did not parse is known by the name of its file, so that
    // its uses are not reported too (SPEC.md §3.4).
    let broken: HashSet<&str> = (parsed.iter().zip(&*files))
        .filter(|(_, syntax)| syntax.broken_constant)
        .filter_map(|(f, _)| f.stem().strip_suffix(".constant"))
        .collect();
    let mut declared: HashMap<&str, usize> = HashMap::new();
    for (at, syntax) in files.iter().enumerate() {
        if let Some(name) = syntax.decl.as_ref().and_then(|d| d.name.as_ref()) {
            declared.entry(&name.text).or_insert(at);
        }
    }
    // `Order.create`: a constant of that name is reported (SPEC.md §7.42.1).
    let constructors: HashSet<String> = (files.iter())
        .filter_map(|syntax| syntax.action.as_ref())
        .filter(|a| a.kind == ActionKind::New)
        .map(|a| a.dotted_name())
        .collect();
    // What a rule, or an action, reads of its declaration, by the file.
    let decl = |name: &str| files[*declared.get(name)?].decl.as_ref();
    let hidden: Vec<Hidden> = (files.iter())
        .map(|syntax| Hidden::of(syntax, &decl))
        .collect();
    for ((file, hidden), syntax) in parsed.iter().zip(&hidden).zip(files) {
        let mut uses = Uses {
            path: &file.file,
            names: &names,
            broken: &broken,
            constructors: &constructors,
            own: &hidden.of_self,
            type_parameters: Vec::new(),
            scope: hidden.asked.clone(),
            found: Vec::new(),
        };
        uses.file(syntax, &hidden.of_rules);
        syntax.constants_named = uses.found;
    }
}

/// The names in a file that are not its parameters or `let`s.
struct Hidden {
    /// What the rules of the declaration read by its name alone.
    of_rules: Vec<String>,
    /// What an action writes with `self.`: a name without it is reported as
    /// that, unless the file sees a constant of the name.
    of_self: Vec<String>,
    /// The functions that the limits of its type parameters ask for
    /// (SPEC.md §7.24.2).
    asked: Vec<String>,
}

impl Hidden {
    fn of<'d>(syntax: &SourceFile, decl: &impl Fn(&str) -> Option<&'d Decl>) -> Hidden {
        let parts = |of: &Decl| {
            let mut out = Vec::new();
            parts(of, decl, &mut HashSet::new(), &mut out);
            out
        };
        let limits = |of: &[TypeParameter]| -> Vec<String> {
            (of.iter())
                .filter_map(|t| decl(&t.limit.text))
                .flat_map(|shape| shape.signatures.iter().filter(|s| !s.operator))
                .map(|s| s.name.text.clone())
                .collect()
        };
        let of_action = syntax.action.as_ref().map(|a| &a.aggregate);
        Hidden {
            of_rules: syntax.decl.as_ref().map(parts).unwrap_or_default(),
            of_self: (of_action.and_then(|of| decl(&of.text)))
                .map(parts)
                .unwrap_or_default(),
            asked: match (&syntax.decl, &syntax.function) {
                (Some(d), _) if d.kind != DeclKind::Shape => limits(&d.type_parameters),
                (_, Some(function)) => limits(&function.type_parameters),
                _ => Vec::new(),
            },
        }
    }
}

/// The names by which the rules of a declaration read what it has: its fields
/// and those of the sides it combines, its states, and their fields.
fn parts<'d>(
    of: &Decl,
    decl: &impl Fn(&str) -> Option<&'d Decl>,
    seen: &mut HashSet<String>,
    out: &mut Vec<String>,
) {
    let states = |of: &Decl, out: &mut Vec<String>| {
        for dimension in &of.dimensions {
            let fields = dimension.states.iter().flat_map(|s| &s.fields);
            out.extend(fields.map(|f| f.name.text.clone()));
        }
    };
    if of.refines.is_some() || of.sides_refine {
        out.push("value".to_string());
    }
    out.extend(of.fields.iter().map(|f| f.name.text.clone()));
    out.extend(of.dimensions.iter().map(|d| d.name.text.clone()));
    states(of, out);
    if matches!(of.kind, DeclKind::Aggregate | DeclKind::Entity) {
        let of_fields = of.fields.iter().filter_map(|f| decl(&f.ty.name.text));
        for state in of_fields.filter(|d| d.kind == DeclKind::State) {
            states(state, out);
        }
    }
    for side in &of.sides {
        if seen.insert(side.name.text.clone())
            && let Some(side) = decl(&side.name.text)
        {
            parts(side, decl, seen, out);
        }
    }
}

/// The call of what `constant`, at `span`, is.
fn applied(
    constant: ValueExprKind,
    span: Span,
    args: &mut Vec<ValueExpr>,
    close: Span,
) -> ValueExprKind {
    ValueExprKind::Apply {
        of: Box::new(ValueExpr {
            kind: constant,
            span,
        }),
        args: std::mem::take(args),
        close,
    }
}

struct Uses<'n> {
    path: &'n str,
    names: &'n Names,
    broken: &'n HashSet<&'n str>,
    constructors: &'n HashSet<String>,
    own: &'n [String],
    type_parameters: Vec<String>,
    /// The names that mean something else here.
    scope: Vec<String>,
    found: Vec<Name>,
}

impl Uses<'_> {
    fn file(&mut self, file: &mut SourceFile, of_rules: &[String]) {
        self.type_parameters = (file.decl.iter().flat_map(|d| &d.type_parameters))
            .chain(file.function.iter().flat_map(|f| &f.type_parameters))
            .map(|t| t.name.text.clone())
            .collect();
        if let Some(decl) = &mut file.decl {
            self.within(|uses| {
                uses.scope.extend_from_slice(of_rules);
                decl.invariants
                    .iter_mut()
                    .for_each(|r| uses.expr(&mut r.expr));
            });
        }
        file.cases.iter_mut().for_each(|case| self.file(case, &[]));
        if let Some(action) = &mut file.action {
            self.within(|uses| {
                uses.enter(action.params.iter().map(|p| &p.name));
                action
                    .requires
                    .iter_mut()
                    .for_each(|r| uses.expr(&mut r.expr));
                uses.block(&mut action.body);
            });
        }
        if let Some(command) = &mut file.command {
            let command = &mut command.body;
            self.within(|uses| {
                uses.enter(command.params.iter().map(|p| &p.name));
                uses.ensures(&mut command.ensures);
                uses.block(&mut command.body);
            });
        }
        if let Some(constant) = &mut file.constant {
            // The function that it is has the same expression.
            self.expr(&mut constant.value);
            file.function = Some(entia_syntax::ast::constant_function(constant));
        } else if let Some(function) = &mut file.function {
            self.within(|uses| {
                uses.enter(function.params.iter().map(|p| &p.name));
                (function.requires.iter_mut()).for_each(|(_, rule)| uses.expr(rule));
                uses.ensures(&mut function.ensures);
                uses.block(&mut function.body);
            });
        }
    }

    /// `work`, whose names are out of scope after it.
    fn within(&mut self, work: impl FnOnce(&mut Self)) {
        let before = self.scope.len();
        work(self);
        self.scope.truncate(before);
    }

    fn enter<'e>(&mut self, names: impl IntoIterator<Item = &'e Name>) {
        self.scope.extend(names.into_iter().map(|n| n.text.clone()));
    }

    /// The promises of a body, where `result` is what it gives (SPEC.md
    /// §7.43.1).
    fn ensures(&mut self, rules: &mut [(Name, ValueExpr)]) {
        self.within(|uses| {
            uses.scope.push("result".to_string());
            rules.iter_mut().for_each(|(_, rule)| uses.expr(rule));
        });
    }

    fn block(&mut self, block: &mut [Statement]) {
        self.within(|uses| block.iter_mut().for_each(|s| uses.statement(s)));
    }

    fn statement(&mut self, statement: &mut Statement) {
        match statement {
            Statement::Let { name, value, .. }
            | Statement::Var { name, value, .. }
            | Statement::Try {
                name, call: value, ..
            } => {
                self.expr(value);
                self.enter([&*name]);
            }
            Statement::Return(value)
            | Statement::Do(value)
            | Statement::Defer { call: value, .. }
            | Statement::Fail { value, .. } => self.expr(value),
            Statement::Stop(_) => {}
            Statement::Assign { place, value } => {
                self.expr(place);
                self.expr(value);
            }
            Statement::AssignMany { places, values } => {
                places.iter_mut().chain(values).for_each(|e| self.expr(e));
            }
            // No name is in scope before the last value.
            Statement::LetMany(lets) => {
                let before = self.scope.len();
                let mut names = Vec::new();
                for one in lets {
                    self.statement(one);
                    names.extend(self.scope.drain(before..));
                }
                self.scope.extend(names);
            }
            Statement::For {
                name,
                from,
                to,
                invariants,
                body,
            } => {
                self.expr(from);
                self.expr(to);
                self.round(name, invariants, body);
            }
            Statement::ForList {
                name,
                list,
                invariants,
                body,
            } => {
                self.expr(list);
                self.round(name, invariants, body);
            }
            Statement::Repeat { body, .. } => self.block(body),
            Statement::If {
                cond,
                then,
                otherwise,
                ..
            } => {
                self.expr(cond);
                self.block(then);
                if let Some(otherwise) = otherwise {
                    self.block(otherwise);
                }
            }
            Statement::When { subject, arms, .. } => {
                self.expr(subject);
                arms.iter_mut().for_each(|arm| self.block(&mut arm.body));
            }
        }
    }

    /// The rounds of a loop.
    fn round(&mut self, name: &Name, invariants: &mut [(Name, ValueExpr)], body: &mut [Statement]) {
        self.within(|uses| {
            uses.enter([name]);
            invariants.iter_mut().for_each(|(_, rule)| uses.expr(rule));
            uses.block(body);
        });
    }

    fn expr(&mut self, e: &mut ValueExpr) {
        match &mut e.kind {
            ValueExprKind::Lambda { params, body, .. } => self.within(|uses| {
                uses.enter(params.iter().map(|(name, _)| name));
                uses.expr(body);
            }),
            ValueExprKind::Name(name) => {
                let name = Name {
                    text: name.clone(),
                    span: e.span,
                };
                if let Some(constant) = self.constant(name, false) {
                    e.kind = constant;
                }
            }
            // A constant that is a function is called as any value that is
            // one (SPEC.md §7.50.3).
            ValueExprKind::Call { name, args, close } => {
                args.iter_mut().for_each(|arg| self.expr(arg));
                if let Some(constant) = self.constant(name.clone(), true) {
                    e.kind = applied(constant, name.span, args, *close);
                }
            }
            ValueExprKind::Operation {
                effect: owner,
                name,
                args,
                close,
            } => {
                args.iter_mut().for_each(|arg| self.expr(arg));
                let of = written(&owner.text);
                if self.calls_constant(owner, name) {
                    let span = Span {
                        start: owner.span.start,
                        end: name.span.end,
                    };
                    let constant = ValueExprKind::Constant {
                        owner: Some(owner.clone()),
                        name: name.clone(),
                    };
                    self.found.push(Name {
                        text: format!("{of}.{}", written(&name.text)),
                        span,
                    });
                    e.kind = applied(constant, span, args, *close);
                }
            }
            _ => e.parts_mut().into_iter().for_each(|part| self.expr(part)),
        }
    }

    /// Whether `owner.name(...)` is the call of a constant: also of one that
    /// there is not, where nothing but a constant could be meant.
    fn calls_constant(&self, owner: &Name, name: &Name) -> bool {
        let (of, called) = (written(&owner.text), written(&name.text));
        if self.type_parameters.contains(&owner.text) {
            return true;
        }
        if (self.constructors).contains(&format!("{}.{}", owner.text, name.text)) {
            return false;
        }
        (self.names.constant(self.path, of, called)).is_some()
            || self.broken.contains(format!("{of}.{called}").as_str())
            || self.names.has_only_constants(self.path, of, called)
    }

    /// The constant that `name` means here, if it does.
    fn constant(&mut self, name: Name, called: bool) -> Option<ValueExprKind> {
        let text = name.text.as_str();
        if text == OWN
            || !text.starts_with(|c: char| c.is_ascii_lowercase())
            || self.scope.iter().any(|n| n == text)
        {
            return None;
        }
        match self.names.constant_alone(self.path, text, called) {
            Some(found) => {
                // What a line without its `self.` most likely means.
                if !self.names.sees(self.path, &found.target) && self.own.iter().any(|n| n == text)
                {
                    return None;
                }
                self.found.push(name.clone());
            }
            None if self.broken.contains(text) => {}
            None => return None,
        }
        Some(ValueExprKind::Constant { owner: None, name })
    }
}
