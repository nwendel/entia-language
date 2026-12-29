//! What a loop would have to keep for what is not proved (SPEC.md §7.46.22): of what is
//! guessed of its rounds, what follows from the one rule of an error. It is said only
//! where no proof was found for it and no run shows that it is wrong.

use super::guess::{self, At, First, Guess, Guesser, Only, Reads, Rounds};
use super::owners::Owner;
use super::reach::{Called, expr_text, free_name, names_of};
use super::{Expr, FnStmt, Proving, Role};
use entia_check::run::{Function, LoopInvariant, Looped};
use entia_diagnostics::{Code, Diagnostic};

/// How many loops an error names.
const MOST_LOOPS: usize = 2;
/// How many bodies are gone into for one error, each called by one before it.
const MOST_BODIES: usize = 8;

/// Says at each of `diagnostics` what loops would have to keep, those of the bodies that
/// `reads` reads and of what they call. `program` knows what the rounds do keep.
pub(super) fn said(program: &Proving<'_>, reads: &Reads<'_>, diagnostics: &mut [Diagnostic]) {
    for d in diagnostics {
        if d.code != Code::CannotProve.id() {
            continue;
        }
        let body = reads.bodies.iter().find(|f| f.path == d.file);
        let Some(at) = body.and_then(|f| At::of(program, f)) else {
            continue;
        };
        let function = at.function(program);
        let promised = (function.refined.ensures.iter())
            .find(|e| function.sites.get(e.site) == Some(&d.span))
            .map(|e| e.expr.clone())
            .or_else(|| own_rule(program, at, d));
        let only = match promised {
            Some(rule) => Only::Ends(vec![rule]),
            None => Only::At(d.span),
        };
        for (path, span, text) in missing(program, at, only) {
            let related = d.related.iter().any(|r| r.file == path && r.span == span);
            if !related {
                d.related.push(entia_diagnostics::Related {
                    file: path,
                    span,
                    message: text,
                });
            }
        }
    }
}

/// The aggregate or entity that `at` changes or makes.
fn owner_of<'p>(program: &'p Proving<'_>, at: At) -> Option<&'p str> {
    match (at, &at.function(program).role) {
        (At::Action(b, _), _) => Some(&program.bodies[b].owner),
        (_, Role::Makes(owner)) => Some(owner),
        _ => None,
    }
}

/// The invariant of the aggregate or entity that `at` changes or makes, where `d` says
/// that it is not proved after it.
fn own_rule(program: &Proving<'_>, at: At, d: &Diagnostic) -> Option<Expr> {
    let function = at.function(program);
    let owner = owner_of(program, at)?;
    let rule = d.rule.as_ref().filter(|rule| rule.of == *owner)?;
    let bodies = program.bodies.iter().find(|b| b.owner == *owner)?;
    let invariant = bodies.invariants.iter().find(|i| i.name == rule.name)?;
    let base = function.params.len();
    Some(invariant.expr.map_params(&|k| k + base))
}

fn missing(
    program: &Proving<'_>,
    at: At,
    only: Only,
) -> Vec<(String, entia_diagnostics::Span, String)> {
    let mut out = Vec::new();
    let mut left = vec![(at, only)];
    let mut done = 0;
    while done < left.len() && done < MOST_BODIES && out.len() < MOST_LOOPS {
        let (at, only) = left[done].clone();
        done += 1;
        let function = at.function(program);
        let asked_at = match &only {
            Only::At(span) => Some(*span),
            Only::Ends(_) => None,
        };
        let mut from = Guesser::new(program, function);
        from.only(at, only);
        for (callee, what) in from.of_callees {
            if !left.iter().any(|(at, _)| *at == callee) {
                left.push((callee, Only::Ends(vec![what])));
            }
        }
        let owner = owner_of(program, at);
        let place = guess::place_in_memory(function);
        for (slot, guesses) in from.found {
            let known = program.kept_in(function, slot);
            let is_kept = |g: &Guess| (known.iter()).any(|k| k.says(g));
            let asked: Vec<Guess> = guesses.into_iter().filter(Guess::is_asked).collect();
            // Said of the rounds so far in one way or another.
            let open: Vec<Guess> = (asked.iter())
                .filter(|g| !(asked.iter()).any(|other| other.asks_as(g) && is_kept(other)))
                .cloned()
                .collect();
            let mut tried = program.with(Rounds::from([((place, slot), open)]));
            guess::leave_out_wrong(&mut tried, at);
            let open = tried.kept.remove(&(place, slot)).unwrap_or_default();
            let Some((looped, rules)) = looped(&function.body, slot) else {
                continue;
            };
            // It is a rule of this loop that is not proved: what those in it keep is asked.
            let own = |rule: &LoopInvariant| function.sites.get(rule.site) == asked_at.as_ref();
            if asked_at.is_some() && rules.iter().any(own) {
                continue;
            }
            let Some(span) = looped.at else { continue };
            // What is imported is not for the reader to change.
            if function.path.starts_with(".entia/") {
                continue;
            }
            // What says something of the rounds so far, where one does.
            let so_far = |g: &&Guess| g.says_the_round(slot);
            let said = (open.iter().filter(so_far))
                .chain(open.iter().filter(|g| !so_far(g)))
                .find_map(|g| written(program, function, owner, looped, slot, g));
            if let Some(text) = said {
                out.push((function.path.clone(), span, text));
            }
        }
    }
    out.truncate(MOST_LOOPS);
    out
}

/// How the loop whose name is in `slot` is written, and its invariants.
fn looped(body: &[FnStmt], slot: usize) -> Option<(&Looped, &[LoopInvariant])> {
    let mut found = None;
    guess::every_statement(body, &mut |s| match s {
        FnStmt::For {
            slot: k,
            written,
            invariants,
            ..
        } if *k == slot => found = Some((written, invariants.as_slice())),
        _ => {}
    });
    found
}

/// What `guess` says of the rounds of the loop, as Entia writes it.
fn written(
    program: &Proving<'_>,
    function: &Function,
    owner: Option<&str>,
    looped: &Looped,
    slot: usize,
    guess: &Guess,
) -> Option<String> {
    let mut lets = looped.names.clone();
    let mut params: Vec<String> = function.params.iter().map(|p| p.name.clone()).collect();
    // In an action and a constructor the fields are names, too.
    let mut others = Vec::new();
    if let Some(owner) = owner {
        let owner = Owner::of(program, Owner::index(program, owner));
        others = names_of(&owner);
    }
    // A loop over the items of a list has no name for the position.
    let unnamed = lets.get(slot)?.is_empty();
    if unnamed {
        lets[slot] = free_name(program, "i", &[lets.as_slice(), &params, &others].concat());
    }
    let position = lets[slot].clone();
    // What comes after is no name in its invariants.
    lets.truncate(slot + 1);
    for First { of, count, at, .. } in &guess.firsts {
        // Of those that are read in another way than one after the other there is no word.
        if at.is_some() {
            return None;
        }
        let named = Called {
            params: &params,
            lets: &lets,
            others: &others,
        };
        let of = expr_text(program, &named, of)?;
        let count = expr_text(program, &named, count)?;
        params.push(format!("{of} |> take({count})"));
    }
    let named = Called {
        params: &params,
        lets: &lets,
        others: &others,
    };
    let says = expr_text(program, &named, &guess.expr)?;
    let round = match unnamed && guess.says_the_round(slot) {
        true => format!(", with `{position}` the position of the item"),
        false => String::new(),
    };
    Some(format!(
        "for that, each round of this loop would have to leave `{says}`{round}, which is not \
         proved; state in its `invariants` what else its rounds keep"
    ))
}
