//! A text with expressions inside is a `StructuredString`: the finished text,
//! and what it was made of (SPEC.md §7.31.7). What an expression in it gives
//! is in both. Where a body keeps such a value, an expression that is worked
//! out is worked out once: it is given to a function made for the text.

use crate::core::{Field, Ty};
use crate::run::{Expr, FnStmt, Function, Places, Program, Refined, Role};

pub(crate) const STRUCTURED_STRING: &str = "StructuredString";

/// `text` as Entia writes it: in quotes, with what would end it or start an
/// expression in it escaped (SPEC.md §2.5).
pub fn literal(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '\\' | '"' | '{' => out.extend(['\\', c]),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => out.push_str(&format!("\\u{{{:X}}}", u32::from(c))),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Every text of every body, its expressions worked out once.
pub(crate) fn once(program: &mut Program) {
    let Some(text) = (program.values.iter()).position(|v| v.name == STRUCTURED_STRING) else {
        return;
    };
    let mut functions = std::mem::take(&mut program.functions);
    let mut commands = std::mem::take(&mut program.commands);
    let mut bodies = std::mem::take(&mut program.bodies);
    let mut once = Once {
        program,
        text,
        first: functions.len(),
        made: Vec::new(),
        name: String::new(),
        path: String::new(),
        number: 0,
    };
    functions.iter_mut().for_each(|f| once.function(f));
    commands.iter_mut().for_each(|f| once.function(f));
    for body in &mut bodies {
        (body.actions.iter_mut())
            .chain(&mut body.deletions)
            .for_each(|f| once.function(f));
    }
    functions.append(&mut once.made);
    program.functions = functions;
    program.commands = commands;
    program.bodies = bodies;
}

struct Once<'p> {
    program: &'p Program,
    /// `StructuredString` among the values.
    text: usize,
    /// The index of the first function made.
    first: usize,
    made: Vec<Function>,
    /// The function being read, its file, and the texts made in it so far.
    name: String,
    path: String,
    number: usize,
}

impl Once<'_> {
    fn function(&mut self, function: &mut Function) {
        self.name.clone_from(&function.name);
        self.path.clone_from(&function.path);
        self.number = 0;
        self.block(&mut function.body);
    }

    fn block(&mut self, block: &mut [FnStmt]) {
        for statement in block {
            statement.exprs_mut().into_iter().for_each(|e| self.expr(e));
            match statement {
                FnStmt::If {
                    then, otherwise, ..
                } => {
                    self.block(then);
                    self.block(otherwise);
                }
                FnStmt::For { body, .. } | FnStmt::Repeat { body } | FnStmt::Try { body, .. } => {
                    self.block(body);
                }
                FnStmt::Match { arms, .. } => arms.iter_mut().for_each(|arm| self.block(arm)),
                _ => {}
            }
        }
    }

    fn expr(&mut self, e: &mut Expr) {
        if let Expr::Record { value, fields, .. } = e
            && *value == self.text
            && let Some((types, given)) = self.given(fields)
        {
            self.number += 1;
            self.made.push(Function {
                name: format!("{}.text{}", self.name, self.number),
                params: (types.iter().enumerate())
                    .map(|(k, ty)| Field {
                        name: format!("value{}", k + 1),
                        ty: ty.clone(),
                    })
                    .collect(),
                result: Ty::ValueRef(STRUCTURED_STRING.to_string()),
                requires: Vec::new(),
                path: self.path.clone(),
                sites: Vec::new(),
                read_names: Default::default(),
                pasted: Vec::new(),
                let_types: Vec::new(),
                body: vec![FnStmt::Return(e.clone())],
                commits: Vec::new(),
                fails: Vec::new(),
                declared: None,
                role: Role::Plain,
                refined: Refined {
                    params: types,
                    result: Some(Ty::ValueRef(STRUCTURED_STRING.to_string())),
                    ..Refined::default()
                },
            });
            *e = Expr::Call {
                function: self.first + self.made.len() - 1,
                args: given,
                written: Places::default(),
            };
        }
        e.children_mut().into_iter().for_each(|e| self.expr(e));
    }

    /// The types and the values of the expressions of a text with `fields`,
    /// each a parameter in `fields` from here on. `None`, and `fields` as it
    /// was, when nothing in it is worked out.
    fn given(&self, fields: &mut [Expr]) -> Option<(Vec<Ty>, Vec<Expr>)> {
        let mut parts = None;
        let mut contents = Vec::new();
        for field in fields {
            match field {
                Expr::Join(joined) => parts = Some(joined.iter_mut()),
                Expr::List { items, .. } => {
                    for part in items.iter_mut().flat_map(Expr::children_mut) {
                        if let Expr::Case { choice, case, of } = part {
                            let ty = &self.program.choices[*choice].cases[*case];
                            contents.push((ty.clone(), &mut **of));
                        }
                    }
                }
                _ => {}
            }
        }
        if contents.iter().all(|(_, e)| read(e)) {
            return None;
        }
        let mut parts = parts?;
        let mut out = (Vec::new(), Vec::new());
        for (k, (ty, content)) in contents.into_iter().enumerate() {
            let part = parts.find(|part| **part == *content);
            *part.expect("the text has what each expression gives") = Expr::Param(k);
            out.0.push(ty);
            out.1.push(std::mem::replace(content, Expr::Param(k)));
        }
        Some(out)
    }
}

/// Whether `e` is only read, not worked out.
fn read(e: &Expr) -> bool {
    match e {
        Expr::Bool(_) | Expr::Int(_) | Expr::Text(_) | Expr::Param(_) | Expr::Let(_) => true,
        Expr::At { of, .. }
        | Expr::Held(of)
        | Expr::CaseOf { of, .. }
        | Expr::Field { of, .. }
        | Expr::AggregateField { of, .. }
        | Expr::EntityField { of, .. }
        | Expr::StateField { of, .. } => read(of),
        _ => false,
    }
}
