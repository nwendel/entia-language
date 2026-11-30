//! Actions (SPEC.md §7.12): the file checks of §7.12.9, the body checks of
//! §7.12.1–§7.12.4, and the `transitions` block migration of §7.12.6.

use crate::{Checker, File, Resolver, Seen, suggestion};
use entia_diagnostics::{Code, Diagnostic, Edit, Fix, NewFile};
use entia_syntax::ast::{
    Action, ActionKind, Call, Decl, DeclKind, Dimension, Expr, Field, FieldEdit, FieldInit, Name,
    Param, StateCase, TypeRef,
};
use std::collections::{HashMap, HashSet};

/// The directory part of a `/`-separated path ("" at the top level).
pub(crate) fn directory(path: &str) -> &str {
    path.rsplit_once('/').map_or("", |(dir, _)| dir)
}

pub(crate) fn in_directory(dir: &str, file: &str) -> String {
    if dir.is_empty() {
        file.to_string()
    } else {
        format!("{dir}/{file}")
    }
}

/// Types are compared by name and arguments (SPEC.md §7.12.2).
pub(crate) fn same_type(a: &TypeRef, b: &TypeRef) -> bool {
    a.name.text == b.name.text
        && match (&a.args, &b.args) {
            (None, None) => true,
            (Some(x), Some(y)) => {
                x.len() == y.len() && x.iter().zip(y).all(|(a, b)| same_type(a, b))
            }
            _ => false,
        }
}

pub(crate) fn type_text(t: &TypeRef) -> String {
    match &t.args {
        None => t.name.text.clone(),
        Some(args) => format!(
            "{}<{}>",
            t.name.text,
            args.iter().map(type_text).collect::<Vec<_>>().join(", ")
        ),
    }
}

/// The single type argument of `List<T>` / `Option<T>`.
fn argument<'t>(t: &'t TypeRef, name: &str) -> Option<&'t TypeRef> {
    match &t.args {
        Some(args) if t.name.text == name && args.len() == 1 => Some(&args[0]),
        _ => None,
    }
}

/// A tag expression as source text, with the parentheses precedence needs.
pub(crate) fn expr_text(e: &Expr) -> String {
    fn level(e: &Expr) -> u8 {
        match e {
            Expr::Implies(..) => 1,
            Expr::Or(..) => 2,
            Expr::And(..) => 3,
            Expr::Not(_) => 4,
            Expr::Is { .. } | Expr::Literal(_) => 5,
        }
    }
    fn wrap(e: &Expr, min: u8) -> String {
        if level(e) < min {
            format!("({})", expr_text(e))
        } else {
            expr_text(e)
        }
    }
    match e {
        Expr::Is { dimension, states } => format!(
            "{} is {}",
            dimension.text,
            states
                .iter()
                .map(|s| s.text.as_str())
                .collect::<Vec<_>>()
                .join(" | ")
        ),
        Expr::Literal(b) => b.to_string(),
        Expr::Not(a) => match **a {
            Expr::Is { .. } | Expr::Literal(_) => format!("not {}", expr_text(a)),
            _ => format!("not ({})", expr_text(a)),
        },
        Expr::And(a, b) => format!("{} and {}", wrap(a, 3), wrap(b, 4)),
        Expr::Or(a, b) => format!("{} or {}", wrap(a, 2), wrap(b, 3)),
        Expr::Implies(a, b) => format!("{} implies {}", wrap(a, 2), wrap(b, 1)),
    }
}

fn capitalize(word: &str) -> String {
    let mut chars = word.chars();
    match chars.next() {
        Some(first) => first.to_ascii_uppercase().to_string() + chars.as_str(),
        None => String::new(),
    }
}

/// The fields of `target` that do not carry from every source (§7.12.3).
fn uncarried<'d>(dimension: &'d Dimension, sources: &[Name], target: &Name) -> Vec<&'d Field> {
    let state = |name: &str| dimension.states.iter().find(|s| s.name.text == name);
    let Some(target) = state(&target.text) else {
        return Vec::new();
    };
    target
        .fields
        .iter()
        .filter(|f| {
            !sources.iter().all(|s| {
                state(&s.text).is_some_and(|s| {
                    s.fields
                        .iter()
                        .any(|g| g.name.text == f.name.text && same_type(&g.ty, &f.ty))
                })
            })
        })
        .collect()
}

impl<'a> Checker<'a> {
    // ---- the `transitions` block is gone (SPEC.md §7.12.6) ---------------

    pub(crate) fn transitions_removed(&mut self, path: &str, decl: &Decl) {
        if decl.transitions.is_empty() {
            return;
        }
        let Some(entity) = decl.name.as_ref().map(|n| n.text.clone()) else {
            return;
        };
        // Action names, entity-wide: `to` + target, then `From` + sources,
        // then the dimension in front, then a number.
        let all: Vec<_> = decl
            .transitions
            .iter()
            .flat_map(|b| &b.transitions)
            .collect();
        let mut names: Vec<String> = all.iter().map(|t| format!("to{}", t.target.text)).collect();
        let repeated =
            |names: &[String], i: usize| names.iter().filter(|n| **n == names[i]).count() > 1;
        let step1: Vec<bool> = (0..names.len()).map(|i| repeated(&names, i)).collect();
        for (i, t) in all.iter().enumerate() {
            if step1[i] {
                let sources: Vec<&str> = t.sources.iter().map(|s| s.text.as_str()).collect();
                names[i] = format!("{}From{}", names[i], sources.join("Or"));
            }
        }
        let step2: Vec<bool> = (0..names.len()).map(|i| repeated(&names, i)).collect();
        for (i, t) in all.iter().enumerate() {
            if step2[i] {
                names[i] = format!("{}{}", t.dimension.text, capitalize(&names[i]));
            }
        }
        let mut seen: HashMap<String, usize> = HashMap::new();
        for name in names.iter_mut() {
            let count = seen.entry(name.clone()).or_default();
            *count += 1;
            if *count > 1 {
                *name = format!("{name}{count}");
            }
        }

        let dir = directory(path);
        let mut index = 0;
        for block in &decl.transitions {
            let mut files = Vec::new();
            for t in &block.transitions {
                let name = &names[index];
                index += 1;
                let params: Vec<&Field> = decl
                    .dimensions
                    .iter()
                    .find(|d| d.name.text == t.dimension.text)
                    .map(|d| uncarried(d, &t.sources, &t.target))
                    .unwrap_or_default();
                let param_list: Vec<String> = params
                    .iter()
                    .map(|f| format!("{}: {}", f.name.text, type_text(&f.ty)))
                    .collect();
                let guard = t
                    .guard
                    .as_ref()
                    .map(|g| format!(" when {}", expr_text(g)))
                    .unwrap_or_default();
                let supplies = if params.is_empty() {
                    String::new()
                } else {
                    let fields: Vec<String> = params
                        .iter()
                        .map(|f| format!("{}: {}, ", f.name.text, f.name.text))
                        .collect();
                    format!(" {{ {}}}", fields.concat())
                };
                let sources: Vec<&str> = t.sources.iter().map(|s| s.text.as_str()).collect();
                files.push(NewFile {
                    file: in_directory(dir, &format!("{entity}.{name}.entia")),
                    text: format!(
                        "action {entity}.{name}({}){guard} {{\n    {}: {} -> {}{supplies},\n}}\n",
                        param_list.join(", "),
                        t.dimension.text,
                        sources.join(" | "),
                        t.target.text
                    ),
                });
            }
            let created: Vec<String> = files.iter().map(|f| f.file.clone()).collect();
            self.report(
                Diagnostic::new(
                    Code::TransitionsRemoved,
                    path,
                    block.keyword,
                    "the `transitions` block is gone: each transition is now an action \
                     in its own file next to the entity (`entia fix` migrates it)",
                )
                .with_expected("one `action` file per transition")
                .with_fix(Some(Fix {
                    title: format!("move the transitions to {}", created.join(", ")),
                    edits: vec![Edit {
                        span: block.span,
                        text: String::new(),
                    }],
                    files,
                })),
            );
        }
    }

    // ---- action files (SPEC.md §7.12.9) --------------------------------

    pub(crate) fn actions(&mut self, files: &[File<'a>]) {
        for file in files {
            let stem = file.path.strip_suffix(".entia").unwrap_or(file.path);
            self.stems.insert(stem.to_string());
            if let Some(action) = &file.syntax.action
                && crate::file_stem(file.path) == action.dotted_name()
            {
                self.siblings.insert(stem.to_string(), action);
            }
        }
        // Each action on its own (§7.12), then the expansions (§7.13.3).
        let mut checked = Vec::new();
        for file in files {
            if let Some(action) = &file.syntax.action {
                let before = self.out.len();
                if self.action(file.path, action) {
                    checked.push(crate::expansion::Checked {
                        path: file.path,
                        action,
                        sound: self.out.len() == before
                            && !action.has_broken_members
                            && !action.moves.iter().any(|m| m.has_broken_supplies),
                    });
                }
            }
        }
        self.expansions(&checked);
    }

    /// Returns whether the file checks passed and the body was checked.
    fn action(&mut self, path: &str, action: &Action) -> bool {
        let dotted = action.dotted_name();
        let stem = crate::file_stem(path);
        if stem != dotted {
            self.report(
                Diagnostic::new(
                    Code::FileNameMismatch,
                    path,
                    action.dotted,
                    format!(
                        "`{dotted}` is declared in `{stem}.entia`; the file must be named `{dotted}.entia`"
                    ),
                )
                .with_expected(format!("{dotted}.entia"))
                .with_found(format!("{stem}.entia")),
            );
            return false;
        }
        let entity = &action.entity;
        let declared = self
            .declared
            .get(entity.text.as_str())
            .filter(|d| d.kind == DeclKind::Entity)
            .map(|d| (d.path, d.decl));
        let Some((entity_path, decl)) = declared else {
            if self.unknown_ok.contains(&entity.text) {
                return false;
            }
            let entities: Vec<&str> = self
                .declared
                .iter()
                .filter(|(_, d)| d.kind == DeclKind::Entity)
                .map(|(n, _)| *n)
                .collect();
            let is_value = self.declared.contains_key(entity.text.as_str());
            let message = if is_value {
                format!("`{}` is a value; only entities have actions", entity.text)
            } else {
                format!("unknown entity `{}`", entity.text)
            };
            self.report(
                Diagnostic::new(Code::UnknownEntity, path, entity.span, message)
                    .with_expected("an entity of the program")
                    .with_found(entity.text.clone())
                    .with_fix(suggestion(entity, entities)),
            );
            return false;
        };
        if directory(entity_path) != directory(path) {
            let required = in_directory(directory(entity_path), &format!("{dotted}.entia"));
            self.report(
                Diagnostic::new(
                    Code::ActionNotBesideEntity,
                    path,
                    entity.span,
                    format!(
                        "an action's file sits next to its entity's file; move this one to `{required}`"
                    ),
                )
                .with_expected(required)
                .with_found(path.to_string())
                .with_related(
                    entity_path,
                    decl.name.as_ref().map(|n| n.span).unwrap_or(entity.span),
                    "the entity is declared here",
                ),
            );
            return false;
        }
        self.action_body(path, action, decl);
        true
    }

    // ---- action bodies (SPEC.md §7.12.1–§7.12.4) ------------------------

    fn action_body(&mut self, path: &str, action: &Action, decl: &Decl) {
        // Parameters (§7.12.1).
        let mut seen = Seen::new();
        for param in &action.params {
            if let Some(first) = seen.add(&param.name) {
                self.report(
                    Diagnostic::new(
                        Code::DuplicateParameter,
                        path,
                        param.name.span,
                        format!("parameter `{}` is declared twice", param.name.text),
                    )
                    .with_found(param.name.text.clone())
                    .with_related(path, first, "first declared here"),
                );
            }
            self.type_ref(path, &param.ty);
        }
        let mut params: HashMap<&str, &Param> = HashMap::new();
        for param in action.params.iter().rev() {
            params.insert(&param.name.text, param);
        }

        let dimensions: HashMap<&str, &Dimension> = decl
            .dimensions
            .iter()
            .rev()
            .map(|d| (d.name.text.as_str(), d))
            .collect();
        let complete = !decl.has_broken_members;
        let resolver = Resolver {
            path,
            dimensions: &dimensions,
            names: decl
                .dimensions
                .iter()
                .map(|d| d.name.text.as_str())
                .collect(),
            dimensions_complete: complete,
        };
        let body = Body {
            path,
            decl,
            params: &params,
            complete,
        };

        let moved: Vec<&str> = action
            .moves
            .iter()
            .map(|m| m.dimension.text.as_str())
            .collect();
        if let Some(guard) = &action.guard {
            resolver.expr(self, guard, &moved);
        }

        match action.kind {
            ActionKind::Change => {
                let mut moves = Seen::new();
                for m in &action.moves {
                    if moves.add(&m.dimension).is_some() {
                        body.conflict(self, &m.dimension, "dimension");
                        continue;
                    }
                    let Some(dimension) = resolver.dimension(self, &m.dimension) else {
                        continue;
                    };
                    for state in m.sources.iter().chain([&m.target]) {
                        resolver.state(self, dimension, state);
                    }
                    let known = |n: &Name| dimension.states.iter().any(|s| s.name.text == n.text);
                    let Some(target) = dimension
                        .states
                        .iter()
                        .find(|s| s.name.text == m.target.text)
                    else {
                        continue;
                    };
                    let complete_states =
                        m.sources.iter().all(known) && !dimension.has_broken_states;
                    let carried: HashSet<&str> = if complete_states {
                        let uncarried: Vec<&str> = uncarried(dimension, &m.sources, &m.target)
                            .iter()
                            .map(|f| f.name.text.as_str())
                            .collect();
                        target
                            .fields
                            .iter()
                            .map(|f| f.name.text.as_str())
                            .filter(|f| !uncarried.contains(f))
                            .collect()
                    } else {
                        target.fields.iter().map(|f| f.name.text.as_str()).collect()
                    };
                    body.supplies(
                        self,
                        target,
                        &m.target,
                        &m.supplies,
                        &carried,
                        m.has_broken_supplies,
                    );
                }
                let mut edited = Seen::new();
                for edit in &action.edits {
                    if edited.add(edit.field()).is_some() {
                        body.conflict(self, edit.field(), "field");
                        continue;
                    }
                    body.edit(self, edit);
                }
                for call in &action.calls {
                    body.call(self, call);
                }
            }
            ActionKind::New => {
                let mut set = Seen::new();
                for init in &action.inits {
                    if set.add(&init.field).is_some() {
                        body.conflict(self, &init.field, "field");
                        continue;
                    }
                    body.field_init(self, init);
                }
                let mut started = Seen::new();
                for start in &action.starts {
                    if started.add(&start.dimension).is_some() {
                        body.conflict(self, &start.dimension, "dimension");
                        continue;
                    }
                    if decl
                        .fields
                        .iter()
                        .any(|f| f.name.text == start.dimension.text)
                    {
                        self.report(
                            Diagnostic::new(
                                Code::UnknownField,
                                path,
                                start.dimension.span,
                                format!(
                                    "`{}` is a field, not a state dimension; set it to a parameter",
                                    start.dimension.text
                                ),
                            )
                            .with_found(start.dimension.text.clone()),
                        );
                        continue;
                    }
                    let Some(dimension) = resolver.dimension(self, &start.dimension) else {
                        continue;
                    };
                    resolver.state(self, dimension, &start.state);
                    if let Some(state) = dimension
                        .states
                        .iter()
                        .find(|s| s.name.text == start.state.text)
                    {
                        body.supplies(
                            self,
                            state,
                            &start.state,
                            &start.supplies,
                            &HashSet::new(),
                            start.has_broken_supplies,
                        );
                    }
                }
                if complete && !action.has_broken_members {
                    let missing: Vec<&str> = decl
                        .fields
                        .iter()
                        .map(|f| f.name.text.as_str())
                        .filter(|f| !action.inits.iter().any(|i| i.field.text == *f))
                        .collect();
                    // Dimensions left to their first state need it to be empty.
                    let mut missing_states = Vec::new();
                    for d in &decl.dimensions {
                        if action
                            .starts
                            .iter()
                            .any(|s| s.dimension.text == d.name.text)
                        {
                            continue;
                        }
                        if let Some(first) = d.states.first().filter(|s| !s.fields.is_empty()) {
                            missing_states.push(format!(
                                "a start state for `{}` (its first state `{}` has fields)",
                                d.name.text, first.name.text
                            ));
                        }
                    }
                    if !missing.is_empty() || !missing_states.is_empty() {
                        let mut what: Vec<String> =
                            missing.iter().map(|f| format!("`{f}`")).collect();
                        what.extend(missing_states);
                        self.report(
                            Diagnostic::new(
                                Code::MissingField,
                                path,
                                action.name.span,
                                format!(
                                    "a `new` action sets every field; missing {}",
                                    what.join(", ")
                                ),
                            )
                            .with_expected(what.join(", ")),
                        );
                    }
                }
            }
            ActionKind::Delete => {}
        }
    }
}

/// What an action body is checked against.
struct Body<'b> {
    path: &'b str,
    decl: &'b Decl,
    params: &'b HashMap<&'b str, &'b Param>,
    /// The entity lost no member to a syntax error.
    complete: bool,
}

impl Body<'_> {
    /// A call `name(arg, ...)` of a private action of the same entity
    /// (SPEC.md §7.13.2).
    fn call(&self, checker: &mut Checker<'_>, call: &Call) {
        let arguments: Vec<Option<TypeRef>> = call
            .args
            .iter()
            .map(|a| self.param(checker, a).cloned())
            .collect();
        let entity = self.decl.name.as_ref().map_or("", |n| n.text.as_str());
        let prefix = in_directory(directory(self.path), &format!("{entity}."));
        let stem = format!("{prefix}{}", call.name.text);
        let Some(callee) = checker.siblings.get(&stem).copied() else {
            if checker.stems.contains(&stem) {
                // The file is there but its action did not parse (cascade).
                return;
            }
            let private: Vec<&str> = checker
                .siblings
                .iter()
                .filter(|(s, a)| {
                    a.private.is_some() && s.strip_prefix(&prefix) == Some(a.name.text.as_str())
                })
                .map(|(_, a)| a.name.text.as_str())
                .collect();
            checker.report(
                Diagnostic::new(
                    Code::UnknownAction,
                    self.path,
                    call.name.span,
                    format!("`{entity}` has no private action `{}`", call.name.text),
                )
                .with_expected(format!("a private action of `{entity}`"))
                .with_found(call.name.text.clone())
                .with_fix(suggestion(&call.name, private)),
            );
            return;
        };
        if callee.private.is_none() {
            checker.report(
                Diagnostic::new(
                    Code::CallsPublicAction,
                    self.path,
                    call.name.span,
                    format!(
                        "`{entity}.{}` is a public action; an action can only call private \
                         actions, because a public action is a step of its own",
                        call.name.text
                    ),
                )
                .with_expected(format!("a private action of `{entity}`"))
                .with_found(call.name.text.clone()),
            );
            return;
        }
        if callee.params.len() != call.args.len() {
            checker.report(
                Diagnostic::new(
                    Code::ArgumentCount,
                    self.path,
                    call.span,
                    format!(
                        "`{}` takes {} argument(s), but {} are given",
                        call.name.text,
                        callee.params.len(),
                        call.args.len()
                    ),
                )
                .with_expected(callee.params.len().to_string())
                .with_found(call.args.len().to_string()),
            );
            return;
        }
        for ((argument, ty), param) in call.args.iter().zip(&arguments).zip(&callee.params) {
            if let Some(ty) = ty
                && !same_type(ty, &param.ty)
            {
                self.mismatch(checker, argument, format!("`{}`", type_text(&param.ty)), ty);
            }
        }
    }

    fn conflict(&self, checker: &mut Checker<'_>, name: &Name, what: &str) {
        checker.report(
            Diagnostic::new(
                Code::ConflictingChange,
                self.path,
                name.span,
                format!(
                    "{what} `{}` is changed twice in one action; change it once",
                    name.text
                ),
            )
            .with_found(name.text.clone()),
        );
    }

    fn param(&self, checker: &mut Checker<'_>, name: &Name) -> Option<&TypeRef> {
        if let Some(p) = self.params.get(name.text.as_str()) {
            return Some(&p.ty);
        }
        checker.report(
            Diagnostic::new(
                Code::UnknownParameter,
                self.path,
                name.span,
                format!("unknown parameter `{}`", name.text),
            )
            .with_expected("a parameter of this action")
            .with_found(name.text.clone())
            .with_fix(suggestion(name, self.params.keys().copied())),
        );
        None
    }

    fn mismatch(&self, checker: &mut Checker<'_>, at: &Name, expected: String, found: &TypeRef) {
        checker.report(
            Diagnostic::new(
                Code::TypeMismatch,
                self.path,
                at.span,
                format!(
                    "`{}` has type `{}`; {expected} is required here",
                    at.text,
                    type_text(found)
                ),
            )
            .with_expected(expected)
            .with_found(type_text(found)),
        );
    }

    /// A top-level field of the entity, or `E0224`.
    fn top_field(&self, checker: &mut Checker<'_>, name: &Name) -> Option<&Field> {
        if let Some(f) = self.decl.fields.iter().find(|f| f.name.text == name.text) {
            return Some(f);
        }
        if !self.complete {
            return None;
        }
        let message = if self
            .decl
            .dimensions
            .iter()
            .any(|d| d.name.text == name.text)
        {
            format!(
                "`{}` is a state dimension; it changes only through a move `{}: From -> To`",
                name.text, name.text
            )
        } else {
            format!("`{}` is not a field of the entity", name.text)
        };
        checker.report(
            Diagnostic::new(Code::UnknownField, self.path, name.span, message)
                .with_expected("a field of the entity")
                .with_found(name.text.clone())
                .with_fix(suggestion(
                    name,
                    self.decl.fields.iter().map(|f| f.name.text.as_str()),
                )),
        );
        None
    }

    /// `field = param` or `field: param`: the parameter's type is the
    /// field's, or `T` for an `Option<T>` field (§7.12.2).
    fn assign(&self, checker: &mut Checker<'_>, field: &Field, param: &Name) {
        let Some(ty) = self.param(checker, param) else {
            return;
        };
        let fits = same_type(ty, &field.ty)
            || argument(&field.ty, "Option").is_some_and(|inner| same_type(ty, inner));
        if !fits {
            self.mismatch(checker, param, format!("`{}`", type_text(&field.ty)), ty);
        }
    }

    fn edit(&self, checker: &mut Checker<'_>, edit: &FieldEdit) {
        let Some(field) = self.top_field(checker, edit.field()) else {
            return;
        };
        match edit {
            FieldEdit::Assign { param, .. } => self.assign(checker, field, param),
            FieldEdit::List {
                field: name,
                operation,
                param,
            } => {
                if operation.text != "append" && operation.text != "remove" {
                    checker.report(
                        Diagnostic::new(
                            Code::UnknownOperation,
                            self.path,
                            operation.span,
                            format!(
                                "unknown list operation `{}`; use `append` or `remove`",
                                operation.text
                            ),
                        )
                        .with_expected("`append` or `remove`")
                        .with_found(operation.text.clone()),
                    );
                    return;
                }
                let Some(element) = argument(&field.ty, "List") else {
                    checker.report(
                        Diagnostic::new(
                            Code::TypeMismatch,
                            self.path,
                            name.span,
                            format!(
                                "`{}` has type `{}`; `{}` needs a `List<T>` field",
                                name.text,
                                type_text(&field.ty),
                                operation.text
                            ),
                        )
                        .with_expected("`List<T>`")
                        .with_found(type_text(&field.ty)),
                    );
                    return;
                };
                if let Some(ty) = self.param(checker, param)
                    && !same_type(ty, element)
                {
                    self.mismatch(checker, param, format!("`{}`", type_text(element)), ty);
                }
            }
        }
    }

    fn field_init(&self, checker: &mut Checker<'_>, init: &FieldInit) {
        if self
            .decl
            .dimensions
            .iter()
            .any(|d| d.name.text == init.field.text)
        {
            checker.report(
                Diagnostic::new(
                    Code::UnknownField,
                    self.path,
                    init.field.span,
                    format!(
                        "`{}` is a state dimension; give it a start state `{}: State`",
                        init.field.text, init.field.text
                    ),
                )
                .with_found(init.field.text.clone()),
            );
            return;
        }
        if let Some(field) = self.top_field(checker, &init.field) {
            self.assign(checker, field, &init.param);
        }
    }

    /// Supplied fields of a target or start state; every field not in
    /// `carried` must be supplied (§7.12.3, §7.12.4).
    fn supplies(
        &self,
        checker: &mut Checker<'_>,
        state: &StateCase,
        at: &Name,
        supplies: &[FieldInit],
        carried: &HashSet<&str>,
        broken: bool,
    ) {
        let mut seen = Seen::new();
        for supply in supplies {
            if seen.add(&supply.field).is_some() {
                self.conflict(checker, &supply.field, "field");
                continue;
            }
            match state
                .fields
                .iter()
                .find(|f| f.name.text == supply.field.text)
            {
                Some(field) => self.assign_exact(checker, field, &supply.param),
                None => checker.report(
                    Diagnostic::new(
                        Code::UnknownField,
                        self.path,
                        supply.field.span,
                        format!(
                            "`{}` is not a field of state `{}`",
                            supply.field.text, state.name.text
                        ),
                    )
                    .with_expected(format!("a field of `{}`", state.name.text))
                    .with_found(supply.field.text.clone())
                    .with_fix(suggestion(
                        &supply.field,
                        state.fields.iter().map(|f| f.name.text.as_str()),
                    )),
                ),
            }
        }
        if broken {
            return;
        }
        let missing: Vec<String> = state
            .fields
            .iter()
            .map(|f| f.name.text.as_str())
            .filter(|f| !carried.contains(f) && !supplies.iter().any(|s| s.field.text == *f))
            .map(|f| format!("`{f}`"))
            .collect();
        if !missing.is_empty() {
            checker.report(
                Diagnostic::new(
                    Code::MissingField,
                    self.path,
                    at.span,
                    format!(
                        "state `{}` needs {} supplied: `{} {{ field: param, }}`",
                        state.name.text,
                        missing.join(", "),
                        state.name.text
                    ),
                )
                .with_expected(missing.join(", ")),
            );
        }
    }

    /// A supplied state field takes a parameter of exactly its type (§7.12.3).
    fn assign_exact(&self, checker: &mut Checker<'_>, field: &Field, param: &Name) {
        if let Some(ty) = self.param(checker, param)
            && !same_type(ty, &field.ty)
        {
            self.mismatch(checker, param, format!("`{}`", type_text(&field.ty)), ty);
        }
    }
}
