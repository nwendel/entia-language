//! Actions (SPEC.md §7.12): the file checks of §7.12.9, the body checks of
//! §7.12.1–§7.12.4.

use crate::{Checker, File, Resolver, Seen, not_a_loop_line, suggestion};
use entia_diagnostics::{Code, Diagnostic, Fix, Span};
use entia_syntax::ast::{
    Action, ActionKind, Call, ComputedInit, CtorStmt, Decl, DeclKind, DeletionUse, Dimension,
    Field, FieldEdit, FieldInit, ForEach, If, LineChange, Move, Name, Param, StateCase, Stmt,
    StmtKind, Transition, TypeRef, action_concept,
};
use std::collections::{HashMap, HashSet};

/// What a branch path has changed so far (SPEC.md §7.12.3, §7.14.6).
#[derive(Clone, Default)]
struct Changed<'s> {
    dimensions: HashSet<&'s str>,
    fields: HashSet<&'s str>,
    lists: HashMap<&'s str, ListUse<'s>>,
}

/// How a path uses an owned list (SPEC.md §7.14.3): members that address
/// one entity by its identity, with what they changed on it, or one
/// `append`, `remove` or `for each`.
#[derive(Clone)]
enum ListUse<'s> {
    ByKey { key: &'s Name, changed: Changed<'s> },
    Whole,
}

impl<'s> Changed<'s> {
    /// After an `if`: what either branch changed is changed for what follows.
    fn merge(&mut self, branch: Changed<'s>) {
        self.dimensions.extend(branch.dimensions);
        self.fields.extend(branch.fields);
        for (list, used) in branch.lists {
            match (self.lists.get_mut(list), used) {
                (Some(ListUse::ByKey { changed, .. }), ListUse::ByKey { changed: more, .. }) => {
                    changed.merge(more)
                }
                // One branch changes the whole list: so does the `if`.
                (Some(slot), ListUse::Whole) => *slot = ListUse::Whole,
                (Some(_), _) => {}
                (None, used) => {
                    self.lists.insert(list, used);
                }
            }
        }
    }
}

/// What a branch path of a `for each` body has changed on the line: per
/// dimension the source states already moved, and the fields set
/// (SPEC.md §7.14.4).
#[derive(Clone, Default)]
struct LineChanged<'s> {
    sources: HashMap<&'s str, Vec<&'s str>>,
    fields: HashSet<&'s str>,
    /// The entity's owned lists a nested `for each` changes (SPEC.md
    /// §7.14.10).
    lists: HashSet<&'s str>,
}

impl<'s> LineChanged<'s> {
    fn merge(&mut self, branch: LineChanged<'s>) {
        for (dimension, sources) in branch.sources {
            let all = self.sources.entry(dimension).or_default();
            for source in sources {
                if !all.contains(&source) {
                    all.push(source);
                }
            }
        }
        self.fields.extend(branch.fields);
        self.lists.extend(branch.lists);
    }
}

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
fn capitalize(name: &str) -> String {
    let mut chars = name.chars();
    chars.next().map_or_else(String::new, |first| {
        first.to_uppercase().chain(chars).collect()
    })
}

/// Whether `ty` is `Identity<entity>` (SPEC.md §7.14.3).
pub(crate) fn is_identity_of(ty: &TypeRef, entity: &str) -> bool {
    ty.name.text == "Identity"
        && matches!(ty.args.as_deref(), Some([arg]) if arg.args.is_none() && arg.name.text == entity)
}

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

/// Whether an unsupplied target field is filled from the sources of a move
/// (§7.12.3): it carries when every source has it with the same type, and
/// an `Option<T>` field carries as an option when at least one source has
/// it and every source that has it has it as a `T` or an `Option<T>`.
fn carries(dimension: &Dimension, sources: &[Name], field: &Field) -> bool {
    let in_source = |s: &Name| {
        dimension
            .states
            .iter()
            .find(|state| state.name.text == s.text)
            .map(|state| state.fields.iter().find(|g| g.name.text == field.name.text))
    };
    if sources
        .iter()
        .all(|s| in_source(s).is_some_and(|g| g.is_some_and(|g| same_type(&g.ty, &field.ty))))
    {
        return true;
    }
    let inner = match (&field.ty.name.text[..], field.ty.args.as_deref()) {
        ("Option", Some([inner])) => inner,
        _ => return false,
    };
    sources.iter().any(|s| in_source(s).flatten().is_some())
        && sources.iter().all(|s| {
            in_source(s).is_some_and(|g| {
                g.is_none_or(|g| same_type(&g.ty, inner) || same_type(&g.ty, &field.ty))
            })
        })
}

/// The fields of `target` that the sources do not fill (§7.12.3).
fn uncarried<'d>(dimension: &'d Dimension, sources: &[Name], target: &Name) -> Vec<&'d Field> {
    let Some(target) = dimension.states.iter().find(|s| s.name.text == target.text) else {
        return Vec::new();
    };
    target
        .fields
        .iter()
        .filter(|f| !carries(dimension, sources, f))
        .collect()
}

impl<'a> Checker<'a> {
    /// The `if`s of a constructor (SPEC.md §7.57): each branch ends with a
    /// return on every way through it, and so does the body (`E0267`).
    fn ctor_branches(&mut self, path: &str, action: &Action, tree: &[CtorStmt]) {
        // What follows a member that returns is `E0100` already.
        fn returns(block: &[CtorStmt]) -> bool {
            block.iter().any(|stmt| match stmt {
                CtorStmt::Return { .. } => true,
                CtorStmt::If {
                    then, otherwise, ..
                } => returns(then) && !otherwise.is_empty() && returns(otherwise),
                CtorStmt::Let(_) => false,
            })
        }
        fn branches(block: &[CtorStmt], out: &mut Vec<Span>) {
            for stmt in block {
                if let CtorStmt::If {
                    span,
                    then,
                    otherwise,
                    ..
                } = stmt
                {
                    // An `else if` is a branch of its own.
                    let chained = matches!(otherwise.as_slice(), [CtorStmt::If { .. }]);
                    if !returns(then) || (!otherwise.is_empty() && !chained && !returns(otherwise))
                    {
                        out.push(*span);
                    }
                    branches(then, out);
                    branches(otherwise, out);
                }
            }
        }
        let mut open = Vec::new();
        branches(tree, &mut open);
        let ty = &action.aggregate.text;
        for span in &open {
            self.report(
                Diagnostic::new(
                    Code::ConstructorReturn,
                    path,
                    *span,
                    format!(
                        "each branch of an `if` in a constructor ends with `return {ty} {{ ... }}`"
                    ),
                )
                .with_expected(format!("return {ty} {{ ... }}")),
            );
        }
        if open.is_empty() && !returns(tree) {
            self.report(
                Diagnostic::new(
                    Code::ConstructorReturn,
                    path,
                    action.name.span,
                    format!(
                        "a constructor returns on every way through its body: give the last `if` \
                         an `else`, or end the body with `return {ty} {{ ... }}`"
                    ),
                )
                .with_expected(format!("return {ty} {{ ... }}")),
            );
        }
    }

    // ---- action files (SPEC.md §7.12.9) --------------------------------

    /// The actions by their file's stem, as `actions` gathers them, without
    /// checking anything: for the typed form of an accepted program.
    pub(crate) fn collect_siblings(&mut self, files: &[File<'a>]) {
        for file in files {
            let stem = file.path.strip_suffix(".entia").unwrap_or(file.path);
            let stem = [".action", ".constructor", ".deletion"]
                .iter()
                .find_map(|c| stem.strip_suffix(c))
                .unwrap_or(stem);
            self.stems.insert(stem.to_string());
            if let Some(action) = &file.syntax.action {
                self.siblings.entry(stem.to_string()).or_insert(action);
            }
        }
    }

    pub(crate) fn actions(&mut self, files: &[File<'a>]) {
        for file in files {
            // Kept without the concept: `sales/Order.confirm` for
            // `Order.confirm.action`, `Order.create.constructor` and
            // `Order.purge.deletion` alike; the three share one set of names
            // per aggregate (SPEC.md §7.25).
            let stem = file.path.strip_suffix(".entia").unwrap_or(file.path);
            let stem = [".action", ".constructor", ".deletion"]
                .iter()
                .find_map(|c| stem.strip_suffix(c))
                .unwrap_or(stem);
            self.stems.insert(stem.to_string());
            if let Some(action) = &file.syntax.action
                && crate::file_stem(file.path)
                    == format!("{}.{}", action.dotted_name(), action_concept(action.kind))
            {
                if let Some(first) = self.siblings.get(stem) {
                    self.report(
                        Diagnostic::new(
                            Code::DuplicateDeclaration,
                            file.path,
                            action.dotted,
                            format!(
                                "`{}` is declared twice: an aggregate's actions, \
                                 constructors and deletions share one set of names",
                                action.dotted_name()
                            ),
                        )
                        .with_found(action.dotted_name())
                        .with_related(
                            format!("{stem}.{}.entia", action_concept(first.kind)),
                            first.dotted,
                            "first declared here",
                        ),
                    );
                    continue;
                }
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
                            && !action.has_broken_supplies(),
                    });
                }
            }
        }
        self.expansions(&checked);
    }

    /// Checks an action. Returns `false` when a file check failed (the body
    /// is then not checked).
    fn action(&mut self, path: &str, action: &Action) -> bool {
        let dotted = action.dotted_name();
        let stem = crate::file_stem(path);
        let concept = action_concept(action.kind);
        let required = format!("{dotted}.{concept}");
        if stem != required {
            self.report(crate::file_name_mismatch(
                path,
                action.dotted,
                &dotted,
                stem,
                &required,
            ));
            return false;
        }
        let aggregate = &action.aggregate;
        // An entity has constructors and deletions, but no actions: it
        // changes through its aggregate's (SPEC.md §7.25).
        let declared = self
            .declared
            .get(aggregate.text.as_str())
            .filter(|d| {
                d.kind == DeclKind::Aggregate
                    || d.kind == DeclKind::Entity && action.kind != ActionKind::Change
            })
            .map(|d| (d.path, d.decl));
        let Some((aggregate_path, decl)) = declared else {
            if self.unknown_ok.contains(&aggregate.text) {
                return false;
            }
            let aggregates: Vec<&str> = self
                .declared
                .iter()
                .filter(|(_, d)| d.kind == DeclKind::Aggregate)
                .map(|(n, _)| *n)
                .collect();
            let other = self.declared.get(aggregate.text.as_str()).map(|d| d.kind);
            let message = if let Some(kind) = other {
                format!(
                    "`{}` is {}; only aggregates have actions",
                    aggregate.text,
                    if kind == DeclKind::Entity {
                        "an entity (write the action on its aggregate)"
                    } else {
                        "a value"
                    }
                )
            } else {
                format!("unknown aggregate `{}`", aggregate.text)
            };
            self.report(
                Diagnostic::new(Code::UnknownAggregate, path, aggregate.span, message)
                    .with_expected("an aggregate of the program")
                    .with_found(aggregate.text.clone())
                    .with_fix(suggestion(aggregate, aggregates)),
            );
            return false;
        };
        if directory(aggregate_path) != directory(path) {
            let required = in_directory(
                directory(aggregate_path),
                &format!("{dotted}.{concept}.entia"),
            );
            self.report(
                Diagnostic::new(
                    Code::ActionNotBesideAggregate,
                    path,
                    aggregate.span,
                    format!(
                        "a {concept}'s file sits next to its aggregate's file; move this one to `{required}`"
                    ),
                )
                .with_expected(required)
                .with_found(path.to_string())
                .with_related(
                    aggregate_path,
                    decl.name.as_ref().map(|n| n.span).unwrap_or(aggregate.span),
                    "the aggregate is declared here",
                ),
            );
            return false;
        }
        self.action_body(path, aggregate_path, action, decl);
        true
    }

    // ---- action bodies (SPEC.md §7.12.1–§7.12.4) ------------------------

    fn action_body(&mut self, path: &str, aggregate_path: &str, action: &Action, decl: &Decl) {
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
            self.line_type_use(path, &param.ty, true, true, false);
            self.kept_outside(path, &param.ty, "a parameter of an action or a constructor");
            // An action reads and changes the fields and dimensions of its
            // aggregate by their bare names, so a parameter may not have
            // one of those names (SPEC.md §7.12.1).
            let clash = decl
                .fields
                .iter()
                .map(|f| (&f.name, "field"))
                .chain(decl.dimensions.iter().map(|d| (&d.name, "state dimension")))
                .find(|(name, _)| name.text == param.name.text);
            if action.kind == ActionKind::Change
                && let Some((name, what)) = clash
            {
                self.report(
                    Diagnostic::new(
                        Code::ParameterNamesField,
                        path,
                        param.name.span,
                        format!(
                            "parameter `{}` has the name of a {what} of `{}`; give it another \
                             name, such as `new{}`",
                            param.name.text,
                            action.aggregate.text,
                            capitalize(&param.name.text)
                        ),
                    )
                    .with_found(param.name.text.clone())
                    .with_related(
                        aggregate_path,
                        name.span,
                        format!("the {what} is declared here"),
                    ),
                );
            }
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
        let lists = self.owned_lists(decl);
        let entity_lists = self.entity_lists();
        let resolver = Resolver {
            path,
            dimensions: &dimensions,
            names: decl
                .dimensions
                .iter()
                .map(|d| d.name.text.as_str())
                .collect(),
            dimensions_complete: complete,
            lists: &lists,
            entity_lists: &entity_lists,
        };
        let body = Body {
            path,
            decl,
            params: &params,
            complete,
            lists: &lists,
        };

        // Every dimension some branch path moves (SPEC.md §7.12.3).
        let moves = action.moves();
        let moved: Vec<&str> = moves.iter().map(|m| m.dimension.text.as_str()).collect();
        for rule in &action.requires {
            resolver.expr(self, &rule.expr, &moved, None);
        }
        // A rule that mixes states and data may test a dimension the
        // action moves: the moves cannot say it (SPEC.md §7.7.1).
        for rule in &action.mixed {
            resolver.expr(self, rule, &[], None);
        }

        match action.kind {
            ActionKind::Change => {
                body.block(
                    self,
                    &resolver,
                    &action.body,
                    &mut Changed::default(),
                    false,
                );
            }
            ActionKind::New => {
                // A constructor with `if` returns on every way through it,
                // each return made as a constructor's (SPEC.md §7.57).
                if let Some(tree) = &action.branches
                    && !action.has_broken_members
                {
                    self.ctor_branches(path, action, tree);
                }
                let generated_wrapper = action.wrapper.is_some();
                for one in action.returns() {
                    let action = &*one;
                    if action.wrapper.is_some() != generated_wrapper
                        && let Some(returned) = &action.returned
                    {
                        self.report(
                            Diagnostic::new(
                                Code::ConstructorReturn,
                                path,
                                returned.span,
                                "every return of a constructor gives the same type: all of them \
                             `Unidentified<...>` or none",
                            )
                            .with_found(returned.text.clone()),
                        );
                        continue;
                    }
                    // `return Type { ... }`: the type is the constructor's own
                    // (SPEC.md §7.25.1).
                    // `return Unidentified<Order> { ... }` (SPEC.md §7.34.2):
                    // of an aggregate whose identity is `generated`.
                    let generated = decl
                        .fields
                        .iter()
                        .find(|f| f.identity.is_some() && f.generated.is_some())
                        .filter(|_| decl.kind == DeclKind::Aggregate);
                    if let Some(wrapper) = &action.wrapper {
                        if wrapper.text != "Unidentified" {
                            self.report(
                                Diagnostic::new(
                                    Code::ConstructorReturn,
                                    path,
                                    wrapper.span,
                                    format!(
                                        "a constructor of `{0}` returns a `{0}` or an \
                                     `Unidentified<{0}>`, not a `{1}<...>`",
                                        action.aggregate.text, wrapper.text
                                    ),
                                )
                                .with_expected(format!("Unidentified<{}>", action.aggregate.text))
                                .with_found(wrapper.text.clone())
                                .with_fix(Some(Fix::replace(wrapper.span, "Unidentified"))),
                            );
                        } else if generated.is_none() {
                            self.report(
                                Diagnostic::new(
                                    Code::ConstructorReturn,
                                    path,
                                    wrapper.span,
                                    format!(
                                        "only an aggregate with a `generated identity` has an \
                                     `Unidentified<...>`; `{}` is made with its identity: \
                                     `return {} {{ ... }}`",
                                        action.aggregate.text, action.aggregate.text
                                    ),
                                )
                                .with_expected(action.aggregate.text.clone())
                                .with_found(format!("Unidentified<{}>", action.aggregate.text)),
                            );
                        }
                    }
                    let unidentified = action.wrapper.is_some().then_some(generated).flatten();
                    match &action.returned {
                        Some(returned) if returned.text != action.aggregate.text => {
                            self.report(
                                Diagnostic::new(
                                    Code::ConstructorReturn,
                                    path,
                                    returned.span,
                                    format!(
                                        "a constructor of `{}` returns a `{}`, not a `{}`",
                                        action.aggregate.text, action.aggregate.text, returned.text
                                    ),
                                )
                                .with_expected(action.aggregate.text.clone())
                                .with_found(returned.text.clone())
                                .with_fix(Some(Fix::replace(
                                    returned.span,
                                    action.aggregate.text.clone(),
                                ))),
                            );
                        }
                        None if !action.has_broken_members => {
                            self.report(
                                Diagnostic::new(
                                    Code::ConstructorReturn,
                                    path,
                                    action.name.span,
                                    format!(
                                        "a constructor ends with `return {} {{ ... }}`",
                                        action.aggregate.text
                                    ),
                                )
                                .with_expected(format!(
                                    "return {} {{ ... }}",
                                    action.aggregate.text
                                )),
                            );
                            continue;
                        }
                        _ => {}
                    }
                    // A constructor of an aggregate or of an entity works its
                    // values out from its parameters (SPEC.md §7.25.1, §7.54).
                    let mut set = Seen::new();
                    for init in &action.computed_inits {
                        if set.add(&init.field).is_some() {
                            body.conflict(self, &init.field, "field");
                            continue;
                        }
                        // The identity is a parameter: a command names the
                        // aggregate by it (SPEC.md §7.16.3, §7.25.1).
                        if let Some(field) = body.top_field(self, &init.field)
                            && field.identity.is_some()
                            && decl.kind == DeclKind::Aggregate
                        {
                            self.report(reserved(
                            path,
                            &init.field,
                            "computed identity",
                            "a constructor sets the identity from a parameter: `identity := param`",
                        ));
                        }
                    }
                    for init in &action.inits {
                        if set.add(&init.field).is_some() {
                            body.conflict(self, &init.field, "field");
                            continue;
                        }
                        // An `Unidentified<...>` has no identity to set.
                        if let Some(identity) = unidentified
                            && identity.name.text == init.field.text
                        {
                            self.report(
                                Diagnostic::new(
                                    Code::ConstructorReturn,
                                    path,
                                    init.field.span,
                                    format!(
                                        "an `Unidentified<{0}>` has no `{1}`: a store gives it; \
                                     to set it here, `return {0} {{ ... }}`",
                                        action.aggregate.text, init.field.text
                                    ),
                                )
                                .with_found(init.field.text.clone()),
                            );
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
                            // Only a `start` state (SPEC.md §7.12.4).
                            if state.start.is_none()
                                && dimension.states.iter().any(|s| s.start.is_some())
                            {
                                let starts: Vec<String> = dimension
                                    .states
                                    .iter()
                                    .filter(|s| s.start.is_some())
                                    .map(|s| format!("`{}`", s.name.text))
                                    .collect();
                                self.report(
                                Diagnostic::new(
                                    Code::NotAStartState,
                                    path,
                                    start.state.span,
                                    format!(
                                        "`{}` is not a `start` state of `{}`; it may start in {}",
                                        start.state.text,
                                        dimension.name.text,
                                        starts.join(" or ")
                                    ),
                                )
                                .with_expected(starts.join(" or "))
                                .with_found(start.state.text.clone()),
                            );
                                continue;
                            }
                            body.supplies(
                                self,
                                state,
                                &start.state,
                                (&start.supplies, &start.computed),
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
                            .filter(|f| !action.computed_inits.iter().any(|i| i.field.text == *f))
                            // An `Unidentified<...>` leaves the identity out.
                            .filter(|f| unidentified.is_none_or(|i| i.name.text != *f))
                            .collect();
                        // Every dimension is given its start state (SPEC.md
                        // §7.25.1); none is filled in.
                        let mut missing_states = Vec::new();
                        for d in &decl.dimensions {
                            if !action
                                .starts
                                .iter()
                                .any(|s| s.dimension.text == d.name.text)
                            {
                                let example =
                                    d.states.first().map_or("State", |s| s.name.text.as_str());
                                missing_states.push(format!(
                                    "a start state for `{}` (`{}: {example}`)",
                                    d.name.text, d.name.text
                                ));
                            }
                        }
                        if !missing.is_empty() || !missing_states.is_empty() {
                            let mut what: Vec<String> =
                                missing.iter().map(|f| format!("`{f}`")).collect();
                            what.extend(missing_states);
                            // With `if`: at the return (SPEC.md §7.57).
                            let at = match (&action.branches, &action.returned) {
                                (Some(_), Some(returned)) => returned.span,
                                _ => action.name.span,
                            };
                            self.report(
                                Diagnostic::new(
                                    Code::MissingField,
                                    path,
                                    at,
                                    format!(
                                        "a constructor sets every field; missing {}",
                                        what.join(", ")
                                    ),
                                )
                                .with_expected(what.join(", ")),
                            );
                        }
                    }
                }
            }
            ActionKind::Delete => {}
        }
    }
}

/// A field of an entity of an entity's own list given by an expression:
/// not yet (SPEC.md §7.12.13).
fn computed_in_entity(path: &str, at: &Name) -> Diagnostic {
    reserved(
        path,
        at,
        "expression in nested entity change",
        "a change of an entity of an entity's own list takes a parameter for now: \
         `field := param`",
    )
}

/// A state field of an entity given by an expression: not yet (SPEC.md
/// §7.12.13).
fn computed_in_move(path: &str, at: &Name) -> Diagnostic {
    reserved(
        path,
        at,
        "expression in entity move",
        "a field of an entity's new state takes a parameter for now: `field := param`",
    )
}

fn reserved(path: &str, at: &Name, construct: &str, message: &str) -> Diagnostic {
    Diagnostic::new(Code::NotYetSupported, path, at.span, message).with_found(construct)
}

/// What an action body is checked against.
struct Body<'b> {
    path: &'b str,
    decl: &'b Decl,
    params: &'b HashMap<&'b str, &'b Param>,
    /// The aggregate lost no member to a syntax error.
    complete: bool,
    /// The aggregate's owned lists with their entities.
    lists: &'b [(String, &'b Decl)],
}

impl<'b> Body<'b> {
    fn list(&self, name: &str) -> Option<&'b Decl> {
        self.lists
            .iter()
            .find(|(l, _)| l == name)
            .map(|(_, line)| *line)
    }

    /// The members of a change action's body or of a branch of an `if`
    /// (SPEC.md §7.12.2–§7.12.3, §7.13.2, §7.14.3–§7.14.6, §7.15.2).
    /// `changed` is what the path changed before this block; `nested`: the
    /// block is a branch of an `if`.
    fn block<'s>(
        &self,
        checker: &mut Checker<'_>,
        resolver: &Resolver<'_>,
        body: &'s [Stmt],
        changed: &mut Changed<'s>,
        nested: bool,
    ) {
        for stmt in body {
            match &stmt.kind {
                StmtKind::Move(m) => {
                    if !changed.dimensions.insert(&m.dimension.text) {
                        self.conflict(checker, &m.dimension, "dimension");
                        continue;
                    }
                    if let Some(dimension) = resolver.dimension(checker, &m.dimension) {
                        self.move_states(checker, resolver, dimension, m);
                    }
                }
                // Typed with the function checker (SPEC.md §7.12.11).
                StmtKind::Let { .. } => {}
                StmtKind::Edit(edit) => {
                    let name = edit.field();
                    let owned = self.list(&name.text).is_some();
                    if changed.fields.contains(name.text.as_str())
                        || changed.lists.contains_key(name.text.as_str())
                    {
                        self.conflict(checker, name, if owned { "owned list" } else { "field" });
                        continue;
                    }
                    if owned {
                        changed.lists.insert(&name.text, ListUse::Whole);
                    } else {
                        changed.fields.insert(&name.text);
                    }
                    self.edit(checker, edit);
                }
                StmtKind::Call(call) if nested => checker.report(reserved(
                    self.path,
                    &call.name,
                    "call in if",
                    "a call inside `if` is not supported yet; call the private action \
                     outside the `if`",
                )),
                StmtKind::Call(call) => self.call(checker, call),
                StmtKind::Line { list, key, change } => {
                    let Some(line) = resolver.list(checker, list) else {
                        continue;
                    };
                    if let Some(entity) =
                        self.by_key(checker, &mut changed.lists, (list, line), key)
                    {
                        self.entity_change(checker, resolver, line, change, entity, false);
                    }
                }
                StmtKind::Each { line, .. } => {
                    checker.report(not_a_loop_line(self.path, line, None));
                }
                StmtKind::ForEach(ForEach {
                    owner: Some(owner), ..
                }) => checker.report(not_a_loop_line(self.path, owner, None)),
                StmtKind::ForEach(each) => {
                    let line = resolver.list(checker, &each.list);
                    if line.is_some() {
                        if changed.lists.contains_key(each.list.text.as_str()) {
                            self.conflict(checker, &each.list, "owned list");
                        } else {
                            changed.lists.insert(&each.list.text, ListUse::Whole);
                        }
                    }
                    if let Some(param) = self.params.get(each.line.text.as_str()) {
                        checker.report(
                            Diagnostic::new(
                                Code::DuplicateParameter,
                                self.path,
                                each.line.span,
                                format!(
                                    "the entity of a `for each` needs a new name; `{}` is a \
                                     parameter",
                                    each.line.text
                                ),
                            )
                            .with_found(each.line.text.clone())
                            .with_related(
                                self.path,
                                param.name.span,
                                "the parameter",
                            ),
                        );
                    }
                    let Some(line) = line else {
                        continue;
                    };
                    if let Some(filter) = &each.filter {
                        resolver.expr(checker, filter, &[], Some((&each.line.text, line)));
                    }
                    self.each_block(
                        checker,
                        resolver,
                        &each.body,
                        (&each.line, line),
                        &mut LineChanged::default(),
                        false,
                    );
                }
                StmtKind::If(branch) => {
                    // Conditions read the state before the step, so they may
                    // mention dimensions the action moves (SPEC.md §7.14.6).
                    resolver.expr(checker, &branch.cond, &[], None);
                    let mut then = changed.clone();
                    self.block(checker, resolver, &branch.then, &mut then, true);
                    let mut otherwise = changed.clone();
                    self.block(checker, resolver, &branch.otherwise, &mut otherwise, true);
                    changed.merge(then);
                    changed.merge(otherwise);
                }
            }
        }
    }

    /// The members of a `for each` body (SPEC.md §7.14.4): changes of the
    /// loop's line, `if` and `fail`.
    fn each_block<'s>(
        &self,
        checker: &mut Checker<'_>,
        resolver: &Resolver<'_>,
        body: &'s [Stmt],
        line: (&Name, &Decl),
        changed: &mut LineChanged<'s>,
        nested: bool,
    ) {
        let (name, decl) = line;
        for stmt in body {
            match &stmt.kind {
                StmtKind::Each { line: used, .. } if used.text != name.text => {
                    checker.report(not_a_loop_line(self.path, used, Some(&name.text)));
                }
                StmtKind::Each {
                    change: LineChange::Move(m),
                    ..
                } if !m.computed.is_empty() => {
                    checker.report(computed_in_move(self.path, &m.computed[0].field));
                }
                StmtKind::Each {
                    change: LineChange::Move(m),
                    ..
                } => {
                    // A move is a filter; a dimension may have several
                    // moves when their source sets are disjoint.
                    let sources = changed.sources.entry(&m.dimension.text).or_default();
                    let overlap = m
                        .sources
                        .iter()
                        .find(|s| sources.contains(&s.text.as_str()));
                    if let Some(state) = overlap {
                        checker.report(
                            Diagnostic::new(
                                Code::ConflictingChange,
                                self.path,
                                m.dimension.span,
                                format!(
                                    "an entity in `{}` is moved twice in one step; the moves of \
                                     one dimension inside `for each` need disjoint source states",
                                    state.text
                                ),
                            )
                            .with_found(m.dimension.text.clone()),
                        );
                        continue;
                    }
                    sources.extend(m.sources.iter().map(|s| s.text.as_str()));
                    if let Some(dimension) = resolver.line_dimension(checker, decl, &m.dimension) {
                        self.move_states(checker, resolver, dimension, m);
                    }
                }
                StmtKind::Each {
                    change: LineChange::Compute { field, .. },
                    ..
                } if nested => checker.report(computed_in_entity(self.path, field)),
                // Typed with the function checker (SPEC.md §7.12.13).
                StmtKind::Each {
                    change: LineChange::Compute { field, .. },
                    ..
                } => {
                    if !changed.fields.insert(&field.text) {
                        self.conflict(checker, field, "field");
                    } else {
                        self.line_compute(checker, decl, field);
                    }
                }
                StmtKind::Each {
                    change: LineChange::Assign { field, param },
                    ..
                } => {
                    if !changed.fields.insert(&field.text) {
                        self.conflict(checker, field, "field");
                    } else {
                        self.line_assign(checker, decl, field, param);
                    }
                }
                StmtKind::Each {
                    change:
                        LineChange::List {
                            field,
                            operation,
                            param,
                        },
                    ..
                } if checker
                    .owned_lists(decl)
                    .iter()
                    .any(|(l, _)| *l == field.text) =>
                {
                    let _ = (operation, param);
                    checker.report(Diagnostic::new(
                        Code::NotAllowedInForEach,
                        self.path,
                        stmt.span,
                        format!(
                            "`{}` is an owned list of the loop's entity; inside `for each` its \
                             entities change only through a nested `for each` over \
                             `{}.{}`",
                            field.text, name.text, field.text
                        ),
                    ));
                }
                StmtKind::Each {
                    change:
                        LineChange::List {
                            field,
                            operation,
                            param,
                        },
                    ..
                } => {
                    if !changed.fields.insert(&field.text) {
                        self.conflict(checker, field, "field");
                    } else if let Some(declared) = self.line_field(checker, decl, field) {
                        self.list_edit(checker, declared, field, operation, param, None);
                    }
                }
                // `for each parcel in line.parcels` (SPEC.md §7.14.10).
                StmtKind::ForEach(each)
                    if each.owner.as_ref().is_some_and(|o| o.text == name.text) =>
                {
                    let Some(child) = self.entity_list(checker, decl, &each.list) else {
                        continue;
                    };
                    if !changed.lists.insert(&each.list.text) {
                        self.conflict(checker, &each.list, "owned list");
                        continue;
                    }
                    if each.line.text == name.text
                        || self.params.contains_key(each.line.text.as_str())
                    {
                        checker.report(
                            Diagnostic::new(
                                Code::DuplicateParameter,
                                self.path,
                                each.line.span,
                                format!(
                                    "the entity of a `for each` needs a new name; `{}` is \
                                     already used",
                                    each.line.text
                                ),
                            )
                            .with_found(each.line.text.clone()),
                        );
                    }
                    if let Some(filter) = &each.filter {
                        resolver.expr(checker, filter, &[], Some((&each.line.text, child)));
                    }
                    self.each_block(
                        checker,
                        resolver,
                        &each.body,
                        (&each.line, child),
                        &mut LineChanged::default(),
                        true,
                    );
                }
                StmtKind::ForEach(ForEach {
                    owner: Some(owner), ..
                }) => checker.report(not_a_loop_line(self.path, owner, Some(&name.text))),
                // A condition on data decides per entity (SPEC.md §7.56);
                // it is typed with the action's data. Not yet in a nested
                // loop, where no expression is worked out (§7.12.13).
                StmtKind::If(If {
                    data: Some(data), ..
                }) if nested => checker.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        self.path,
                        data.span,
                        "a condition on data inside a nested `for each` is not supported yet",
                    )
                    .with_found("expression in nested entity change"),
                ),
                StmtKind::If(
                    branch @ If {
                        data: Some(data), ..
                    },
                ) => {
                    let mut read = Vec::new();
                    crate::functions::names_read(data, &mut read);
                    if read.iter().any(|n| n.starts_with("#test")) {
                        checker.report(
                            Diagnostic::new(
                                Code::NotYetSupported,
                                self.path,
                                data.span,
                                "inside `for each` a condition tests states or data, not both, \
                                 for now; put one `if` inside the other",
                            )
                            .with_found("data condition in for each"),
                        );
                        continue;
                    }
                    if let Some(other) =
                        not_per_entity(&branch.then).or_else(|| not_per_entity(&branch.otherwise))
                    {
                        checker.report(
                            Diagnostic::new(
                                Code::NotYetSupported,
                                self.path,
                                other.span,
                                "a nested `for each` under a condition on data inside \
                                 `for each` is not supported yet; put it under a condition on \
                                 states",
                            )
                            .with_found("data condition in for each"),
                        );
                        continue;
                    }
                    let mut then = changed.clone();
                    self.each_block(checker, resolver, &branch.then, line, &mut then, nested);
                    let mut otherwise = changed.clone();
                    self.each_block(
                        checker,
                        resolver,
                        &branch.otherwise,
                        line,
                        &mut otherwise,
                        nested,
                    );
                    changed.merge(then);
                    changed.merge(otherwise);
                }
                StmtKind::If(branch) => {
                    resolver.expr(checker, &branch.cond, &[], Some((&name.text, decl)));
                    let mut then = changed.clone();
                    self.each_block(checker, resolver, &branch.then, line, &mut then, nested);
                    let mut otherwise = changed.clone();
                    self.each_block(
                        checker,
                        resolver,
                        &branch.otherwise,
                        line,
                        &mut otherwise,
                        nested,
                    );
                    changed.merge(then);
                    changed.merge(otherwise);
                }
                _ => checker.report(Diagnostic::new(
                    Code::NotAllowedInForEach,
                    self.path,
                    stmt.span,
                    format!(
                        "inside `for each` only the loop's entity changes (`{}.dimension: From \
                         -> To`, `{}.field := param`, `{}.field.append(param)`), with `if` \
                         and `fail`; move this out of the loop",
                        name.text, name.text, name.text
                    ),
                )),
            }
        }
    }

    /// `list[key]` on a path (SPEC.md §7.14.3, §7.14.10): the key is an
    /// identity parameter of the list's entity, and all members of one list
    /// along a path use the same key and no `append`, `remove` or `for
    /// each`. Gives what the path changed on that entity so far.
    fn by_key<'s, 'm>(
        &self,
        checker: &mut Checker<'_>,
        lists: &'m mut HashMap<&'s str, ListUse<'s>>,
        list: (&'s Name, &Decl),
        key: &'s Name,
    ) -> Option<&'m mut Changed<'s>> {
        let (list, line) = list;
        // The key is a parameter of type `Identity<Entity>`.
        if let (Some(ty), Some(entity)) = (self.param(checker, key), &line.name)
            && !is_identity_of(ty, &entity.text)
        {
            self.mismatch(checker, key, format!("`Identity<{}>`", entity.text), ty);
        }
        match lists.get(list.text.as_str()) {
            None => {
                lists.insert(
                    &list.text,
                    ListUse::ByKey {
                        key,
                        changed: Changed::default(),
                    },
                );
            }
            Some(ListUse::ByKey { key: first, .. }) if first.text != key.text => {
                checker.report(
                    Diagnostic::new(
                        Code::SeveralEntitiesAddressed,
                        self.path,
                        key.span,
                        format!(
                            "an action changes one entity of `{}` by key; this names `{}` but \
                             `{}` is already used. Use `for each` to change several entities",
                            list.text, key.text, first.text
                        ),
                    )
                    .with_expected(first.text.clone())
                    .with_found(key.text.clone())
                    .with_related(self.path, first.span, "the first key"),
                );
                return None;
            }
            Some(ListUse::ByKey { .. }) => {}
            Some(ListUse::Whole) => {
                self.conflict(checker, list, "owned list");
                return None;
            }
        }
        match lists.get_mut(list.text.as_str()) {
            Some(ListUse::ByKey { changed, .. }) => Some(changed),
            _ => None,
        }
    }

    /// An owned list of an entity (SPEC.md §7.14.10), or `E0224`.
    fn entity_list<'d>(
        &self,
        checker: &mut Checker<'d>,
        entity: &Decl,
        name: &Name,
    ) -> Option<&'d Decl> {
        let lists = checker.owned_lists(entity);
        if let Some((_, child)) = lists.iter().find(|(l, _)| *l == name.text) {
            return Some(child);
        }
        if !entity.has_broken_members {
            let of = entity.name.as_ref().map_or("", |n| n.text.as_str());
            checker.report(
                Diagnostic::new(
                    Code::UnknownField,
                    self.path,
                    name.span,
                    format!(
                        "`{}` is not an owned list of entity `{of}` (a `List` field whose \
                         element is an entity)",
                        name.text
                    ),
                )
                .with_expected(format!("an owned list of `{of}`"))
                .with_found(name.text.clone())
                .with_fix(suggestion(name, lists.iter().map(|(l, _)| l.as_str()))),
            );
        }
        None
    }

    /// The change after `lines[key].` on that entity (SPEC.md §7.14.3,
    /// §7.14.10). `changed` is what the path changed on it so far.
    fn entity_change<'s>(
        &self,
        checker: &mut Checker<'_>,
        resolver: &Resolver<'_>,
        line: &Decl,
        change: &'s LineChange,
        changed: &mut Changed<'s>,
        nested: bool,
    ) {
        match change {
            LineChange::Move(m) if !m.computed.is_empty() => {
                checker.report(computed_in_move(self.path, &m.computed[0].field));
            }
            LineChange::Move(m) => {
                if !changed.dimensions.insert(&m.dimension.text) {
                    self.conflict(checker, &m.dimension, "entity dimension");
                } else if let Some(dimension) = resolver.line_dimension(checker, line, &m.dimension)
                {
                    self.move_states(checker, resolver, dimension, m);
                }
            }
            LineChange::Assign { field, param } => {
                if !changed.fields.insert(&field.text) {
                    self.conflict(checker, field, "field");
                } else {
                    self.line_assign(checker, line, field, param);
                }
            }
            LineChange::Compute { field, .. } if nested => {
                checker.report(computed_in_entity(self.path, field));
            }
            // Typed with the function checker (SPEC.md §7.12.13).
            LineChange::Compute { field, .. } => {
                if !changed.fields.insert(&field.text) {
                    self.conflict(checker, field, "field");
                } else {
                    self.line_compute(checker, line, field);
                }
            }
            LineChange::List {
                field,
                operation,
                param,
            } => {
                let owned = checker
                    .owned_lists(line)
                    .into_iter()
                    .find(|(l, _)| *l == field.text)
                    .map(|(_, child)| child);
                if changed.fields.contains(field.text.as_str())
                    || changed.lists.contains_key(field.text.as_str())
                {
                    let what = if owned.is_some() {
                        "owned list"
                    } else {
                        "field"
                    };
                    self.conflict(checker, field, what);
                } else if let Some(declared) = self.line_field(checker, line, field) {
                    if owned.is_some() {
                        changed.lists.insert(&field.text, ListUse::Whole);
                    } else {
                        changed.fields.insert(&field.text);
                    }
                    if self.deletion_use(checker, field, operation, None, owned) {
                        self.list_edit(checker, declared, field, operation, param, owned);
                    }
                }
            }
            LineChange::Nested { list, key, change } => {
                let Some(child) = self.entity_list(checker, line, list) else {
                    return;
                };
                if let Some(entity) = self.by_key(checker, &mut changed.lists, (list, child), key) {
                    self.entity_change(checker, resolver, child, change, entity, true);
                }
            }
            LineChange::Drop { list, key, name } => {
                let Some(child) = self.entity_list(checker, line, list) else {
                    return;
                };
                if changed.lists.contains_key(list.text.as_str()) {
                    self.conflict(checker, list, "owned list");
                    return;
                }
                changed.lists.insert(&list.text, ListUse::Whole);
                let operation = Name {
                    text: "remove".to_string(),
                    span: name.span,
                };
                let deletion = DeletionUse {
                    list: list.clone(),
                    name: name.clone(),
                };
                if self.deletion_use(checker, list, &operation, Some(&deletion), Some(child))
                    && let Some(declared) = self.line_field(checker, line, list)
                {
                    self.list_edit(checker, declared, list, &operation, key, Some(child));
                }
            }
        }
    }

    /// The states of a move and the fields of its target (SPEC.md §7.12.3),
    /// for a dimension of the aggregate or of a line.
    fn move_states(
        &self,
        checker: &mut Checker<'_>,
        resolver: &Resolver<'_>,
        dimension: &Dimension,
        m: &Move,
    ) {
        for state in m.sources.iter().chain([&m.target]) {
            resolver.state(checker, dimension, state);
        }
        let known = |n: &Name| dimension.states.iter().any(|s| s.name.text == n.text);
        let Some(target) = dimension
            .states
            .iter()
            .find(|s| s.name.text == m.target.text)
        else {
            return;
        };
        let complete_states = m.sources.iter().all(known) && !dimension.has_broken_states;
        if complete_states {
            transitions_allow(checker, self.path, dimension, m);
        }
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
        self.supplies(
            checker,
            target,
            &m.target,
            (&m.supplies, &m.computed),
            &carried,
            m.has_broken_supplies,
        );
    }

    /// `lines[key].field = param` or `line.field = param`: a top-level
    /// field of the entity (SPEC.md §7.14.3).
    /// The field of an entity that a change names (`E0224`).
    fn line_field<'d>(
        &self,
        checker: &mut Checker<'_>,
        line: &'d Decl,
        field: &Name,
    ) -> Option<&'d Field> {
        let Some(declared) = line.fields.iter().find(|f| f.name.text == field.text) else {
            if !line.has_broken_members {
                let of = line.name.as_ref().map_or("", |n| n.text.as_str());
                checker.report(
                    Diagnostic::new(
                        Code::UnknownField,
                        self.path,
                        field.span,
                        format!("`{}` is not a field of entity `{of}`", field.text),
                    )
                    .with_expected(format!("a field of `{of}`"))
                    .with_found(field.text.clone())
                    .with_fix(suggestion(
                        field,
                        line.fields.iter().map(|f| f.name.text.as_str()),
                    )),
                );
            }
            return None;
        };
        Some(declared)
    }

    /// `field := expression` on an entity (SPEC.md §7.12.13): the field
    /// exists and is neither the identity nor an owned list; the
    /// expression is typed with the function checker.
    fn line_compute(&self, checker: &mut Checker<'_>, line: &Decl, field: &Name) {
        let Some(declared) = self.line_field(checker, line, field) else {
            return;
        };
        if declared.identity.is_some() {
            checker.report(reserved(
                self.path,
                field,
                "assign key",
                "changing the identity of an entity is not supported yet; remove it and \
                 append a new one",
            ));
        } else if checker
            .owned_lists(line)
            .iter()
            .any(|(l, _)| *l == field.text)
        {
            checker.report(reserved(
                self.path,
                field,
                "assign owned list",
                "replacing an owned list in a change action is not supported yet; use \
                 `append`, `remove`, `list[key]` or `for each`",
            ));
        }
    }

    fn line_assign(&self, checker: &mut Checker<'_>, line: &Decl, field: &Name, param: &Name) {
        let Some(declared) = self.line_field(checker, line, field) else {
            return;
        };
        if declared.identity.is_some() {
            checker.report(reserved(
                self.path,
                field,
                "assign key",
                "changing the identity of an entity is not supported yet; remove it and \
                 append a new one",
            ));
            return;
        }
        self.assign(checker, declared, param);
    }

    /// A call `name(arg, ...)` of a private action of the same aggregate
    /// (SPEC.md §7.13.2).
    fn call(&self, checker: &mut Checker<'_>, call: &Call) {
        let arguments: Vec<Option<TypeRef>> = call
            .args
            .iter()
            .map(|a| self.param(checker, a).cloned())
            .collect();
        let aggregate = self.decl.name.as_ref().map_or("", |n| n.text.as_str());
        let prefix = in_directory(directory(self.path), &format!("{aggregate}."));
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
                    format!("`{aggregate}` has no private action `{}`", call.name.text),
                )
                .with_expected(format!("a private action of `{aggregate}`"))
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
                        "`{aggregate}.{}` is a public action; an action can only call private \
                         actions, because a public action is a step of its own",
                        call.name.text
                    ),
                )
                .with_expected(format!("a private action of `{aggregate}`"))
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

    /// A top-level field of the aggregate, or `E0224`.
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
                "`{}` is a state dimension; it changes only through a move `{}: From to To`",
                name.text, name.text
            )
        } else {
            format!("`{}` is not a field of the aggregate", name.text)
        };
        checker.report(
            Diagnostic::new(Code::UnknownField, self.path, name.span, message)
                .with_expected("a field of the aggregate")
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
        let owned = self.list(&field.name.text);
        match edit {
            FieldEdit::Assign { field: name, .. } if owned.is_some() => checker.report(reserved(
                self.path,
                name,
                "assign owned list",
                "replacing an owned list in a change action is not supported yet; use \
                 `append`, `remove`, `list[key]` or `for each`",
            )),
            // An identity is set once, by a constructor (SPEC.md §7.33.1).
            FieldEdit::Assign { field: name, .. } if field.identity.is_some() => {
                checker.report(reserved(
                    self.path,
                    name,
                    "assign identity",
                    "changing the identity of an aggregate is not supported; a constructor \
                     sets it once",
                ))
            }
            FieldEdit::Assign { param, .. } => self.assign(checker, field, param),
            FieldEdit::Compute { field: name, .. } if owned.is_some() => checker.report(reserved(
                self.path,
                name,
                "assign owned list",
                "replacing an owned list in a change action is not supported yet; use \
                 `append`, `remove`, `list[key]` or `for each`",
            )),
            FieldEdit::Compute { field: name, .. } if field.identity.is_some() => {
                checker.report(reserved(
                    self.path,
                    name,
                    "assign identity",
                    "changing the identity of an aggregate is not supported; a constructor \
                     sets it once",
                ))
            }
            // Typed with the function checker (SPEC.md §7.12.11).
            FieldEdit::Compute { .. } => {}
            FieldEdit::List {
                field: name,
                operation,
                param,
                deletion,
            } => {
                if !self.deletion_use(checker, name, operation, deletion.as_ref(), owned) {
                    return;
                }
                self.list_edit(checker, field, name, operation, param, owned)
            }
        }
    }

    /// An entity leaves an owned list only through one of its deletions:
    /// `lines[key].drop()`, on an owned list only (SPEC.md §7.25.2). Returns whether to go on with the edit.
    fn deletion_use(
        &self,
        checker: &mut Checker<'_>,
        name: &Name,
        operation: &Name,
        deletion: Option<&DeletionUse>,
        owned: Option<&Decl>,
    ) -> bool {
        let removing = owned.is_some() && operation.text == "remove";
        let deletions = |checker: &Checker<'_>, entity: &str| -> Vec<String> {
            let Some(declared) = checker.declared.get(entity) else {
                return Vec::new();
            };
            let prefix = crate::actions::in_directory(
                crate::actions::directory(declared.path),
                &format!("{entity}."),
            );
            let mut names: Vec<String> = checker
                .siblings
                .iter()
                .filter(|(stem, a)| stem.starts_with(&prefix) && a.kind == ActionKind::Delete)
                .map(|(_, a)| a.name.text.clone())
                .collect();
            names.sort();
            names
        };
        match (deletion, owned.filter(|_| removing)) {
            (None, None) => true,
            (Some(deletion), None) => {
                checker.report(
                    Diagnostic::new(
                        Code::RemoveNeedsDeletion,
                        self.path,
                        deletion.name.span,
                        format!(
                            "`{}[key].{}()` removes an entity of an owned list; `{}` is not \
                             an owned list",
                            name.text, deletion.name.text, name.text
                        ),
                    )
                    .with_found(deletion.name.text.clone()),
                );
                false
            }
            (None, Some(line)) => {
                let entity = line.name.as_ref().map(|n| n.text.as_str()).unwrap_or("");
                let candidates = deletions(checker, entity);
                let example = candidates.first().map(String::as_str).unwrap_or("drop");
                checker.report(
                    Diagnostic::new(
                        Code::RemoveNeedsDeletion,
                        self.path,
                        operation.span,
                        format!(
                            "an entity leaves `{}` only through one of its deletions: \
                             `{}[key].{example}()`{}",
                            name.text,
                            name.text,
                            if candidates.is_empty() {
                                format!(
                                    "; declare one, as in `deletion {entity}.{example}() {{ }}`"
                                )
                            } else {
                                String::new()
                            }
                        ),
                    )
                    .with_expected(format!("a deletion of `{entity}`"))
                    .with_found(operation.text.clone()),
                );
                false
            }
            (Some(deletion), Some(line)) => {
                if deletion.list.text != name.text {
                    checker.report(
                        Diagnostic::new(
                            Code::RemoveNeedsDeletion,
                            self.path,
                            deletion.list.span,
                            format!(
                                "`{}.remove` takes an entity of `{}`: write `{}[key].{}()`",
                                name.text, name.text, name.text, deletion.name.text
                            ),
                        )
                        .with_expected(name.text.clone())
                        .with_found(deletion.list.text.clone()),
                    );
                    return false;
                }
                let entity = line.name.as_ref().map(|n| n.text.as_str()).unwrap_or("");
                let candidates = deletions(checker, entity);
                if !candidates.contains(&deletion.name.text) {
                    let known = checker.declared.contains_key(entity);
                    if known {
                        checker.report(
                            Diagnostic::new(
                                Code::UnknownAction,
                                self.path,
                                deletion.name.span,
                                format!("`{entity}` has no deletion `{}`", deletion.name.text),
                            )
                            .with_expected(format!("a deletion of `{entity}`"))
                            .with_found(deletion.name.text.clone())
                            .with_fix(suggestion(
                                &deletion.name,
                                candidates.iter().map(String::as_str),
                            )),
                        );
                    }
                    return false;
                }
                true
            }
        }
    }

    /// `name.operation(param)` on the list field `field` of the aggregate
    /// or of an entity (SPEC.md §7.12.2, §7.14.3). `owned`: the entity of
    /// an owned list.
    fn list_edit(
        &self,
        checker: &mut Checker<'_>,
        field: &Field,
        name: &Name,
        operation: &Name,
        param: &Name,
        owned: Option<&Decl>,
    ) {
        {
            {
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
                // An owned list removes by identity (SPEC.md §7.14.3).
                let owned_remove = owned.filter(|_| operation.text == "remove");
                if let Some(ty) = self.param(checker, param) {
                    match owned_remove.and_then(|line| line.name.as_ref()) {
                        Some(entity) if !is_identity_of(ty, &entity.text) => self.mismatch(
                            checker,
                            param,
                            format!("`Identity<{}>`", entity.text),
                            ty,
                        ),
                        None if owned_remove.is_none() && !same_type(ty, element) => {
                            self.mismatch(checker, param, format!("`{}`", type_text(element)), ty)
                        }
                        _ => {}
                    }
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
            // The identity of an entity is an `Identity<Entity>`, never its
            // base (SPEC.md §7.14.9).
            if field.identity.is_some()
                && let Some(entity) = &self.decl.name
            {
                if let Some(ty) = self.param(checker, &init.param)
                    && !is_identity_of(ty, &entity.text)
                {
                    let expected = format!("`Identity<{}>`", entity.text);
                    self.mismatch(checker, &init.param, expected, ty);
                }
                return;
            }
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
        (supplies, computed): (&[FieldInit], &[ComputedInit]),
        carried: &HashSet<&str>,
        broken: bool,
    ) {
        let mut seen = Seen::new();
        // Given by an expression, typed with the function checker (SPEC.md
        // §7.12.11).
        for supply in computed {
            if seen.add(&supply.field).is_some() {
                self.conflict(checker, &supply.field, "field");
            } else if !state
                .fields
                .iter()
                .any(|f| f.name.text == supply.field.text)
            {
                checker.report(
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
                    .with_found(supply.field.text.clone()),
                );
            }
        }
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
            .filter(|f| {
                !carried.contains(f)
                    && !supplies.iter().any(|s| s.field.text == *f)
                    && !computed.iter().any(|s| s.field.text == *f)
            })
            .map(|f| format!("`{f}`"))
            .collect();
        if !missing.is_empty() {
            checker.report(
                Diagnostic::new(
                    Code::MissingField,
                    self.path,
                    at.span,
                    format!(
                        "state `{}` needs {} supplied: `{} {{ field := param }}`",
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

/// Every source of a move must have a transition to its target in the
/// state declaration (SPEC.md §7.1.1, `E0294`).
fn transitions_allow(checker: &mut Checker<'_>, path: &str, dimension: &Dimension, m: &Move) {
    let Some(transitions) = &dimension.transitions else {
        return;
    };
    let state = dimension
        .from
        .as_deref()
        .map(|f| f.rsplit('/').next().unwrap_or(f))
        .and_then(|f| f.strip_suffix(".state.entia"))
        .unwrap_or(dimension.name.text.as_str());
    for source in &m.sources {
        let allowed = |t: &&Transition| {
            t.target.text == m.target.text && t.sources.iter().any(|s| s.text == source.text)
        };
        if transitions.iter().any(|t| allowed(&t)) {
            continue;
        }
        let targets: Vec<&str> = transitions
            .iter()
            .filter(|t| t.sources.iter().any(|s| s.text == source.text))
            .map(|t| t.target.text.as_str())
            .collect();
        let expected = if targets.is_empty() {
            format!("no transition from `{}`", source.text)
        } else {
            format!("`{} to {}`", source.text, targets.join(" or "))
        };
        checker.report(
            Diagnostic::new(
                Code::TransitionNotAllowed,
                path,
                source.span,
                format!(
                    "`{} to {}` is not a transition of `{state}`; add it to its `transitions` block",
                    source.text, m.target.text
                ),
            )
            .with_expected(expected)
            .with_found(format!("{} to {}", source.text, m.target.text)),
        );
    }
}

/// The first member of a branch under a condition on data inside `for
/// each` that is no change of the loop entity's own fields and states
/// (SPEC.md §7.56), looking into the `if`s inside it: a nested `for each`
/// is not yet supported there. What else is no member of a loop gets its
/// own error.
fn not_per_entity(body: &[Stmt]) -> Option<&Stmt> {
    body.iter().find_map(|stmt| match &stmt.kind {
        StmtKind::ForEach(_) => Some(stmt),
        StmtKind::If(branch) => {
            not_per_entity(&branch.then).or_else(|| not_per_entity(&branch.otherwise))
        }
        _ => None,
    })
}
