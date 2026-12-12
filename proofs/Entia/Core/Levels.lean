import Entia.Core.RunProofs

/-!
# Levels of entities that own entities (SPEC.md §7.14.10, PLAN.md E7c)

An entity type `T` that owns lists of entities is checked as its own small
machine, its **level**: its own dimensions plus capped counts of the tags of
its direct entities. The front end builds the levels (`levels.rs`) and both
model checkers check them like aggregates.

This file defines, independently of the front end, what each action of an
aggregate can do to **one** entity of type `T` (`levelBodies`), read off the
run form (§11.3), and checks that the front end's level has every such body
as one of its actions (`covers`). `Entia.Run.LevelSound` (`LevelSound.lean`)
proves that, when it does, every run of an action, seen from one entity of
type `T`, is a step of that level.

What a step would read outside the entity (the aggregate's states and
lists, the entity's siblings) is taken either way: an `if` outside the
entity contributes both branches, and a condition inside the entity's loop
body that reads outside it is tried with every value of those atoms
(`valuations`).
-/

namespace Entia.Run
open Entia.Core

/-! ## Equality of bodies -/

mutual
def Stmt.same : Stmt → Stmt → Bool
  | .move m, .move m' => decide (m = m')
  | .call a, .call a' => a == a'
  | .line l d ss t, .line l' d' ss' t' => l == l' && d == d' && ss == ss' && t == t'
  | .touch l, .touch l' => l == l'
  | .append l, .append l' => l == l'
  | .remove l, .remove l' => l == l'
  | .forEach l b, .forEach l' b' => l == l' && Stmt.sameAll b b'
  | .ite c t e, .ite c' t' e' => decide (c = c') && Stmt.sameAll t t' && Stmt.sameAll e e'
  | .fail n, .fail n' => n == n'
  | _, _ => false

def Stmt.sameAll : List Stmt → List Stmt → Bool
  | [], [] => true
  | a :: as, b :: bs => Stmt.same a b && Stmt.sameAll as bs
  | _, _ => false
end

mutual
theorem Stmt.same_eq : ∀ a b : Stmt, Stmt.same a b = true → a = b
  | .move m, .move m', h => by simp [Stmt.same] at h; rw [h]
  | .call a, .call a', h => by simp [Stmt.same] at h; rw [h]
  | .line l d ss t, .line l' d' ss' t', h => by
    simp [Stmt.same] at h; obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h; subst h1 h2 h3 h4; rfl
  | .touch l, .touch l', h => by simp [Stmt.same] at h; rw [h]
  | .append l, .append l', h => by simp [Stmt.same] at h; rw [h]
  | .remove l, .remove l', h => by simp [Stmt.same] at h; rw [h]
  | .forEach l b, .forEach l' b', h => by
    simp only [Stmt.same, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, Stmt.sameAll_eq b b' h.2]
  | .ite c t e, .ite c' t' e', h => by
    simp only [Stmt.same, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, Stmt.sameAll_eq t t' h.1.2, Stmt.sameAll_eq e e' h.2]
  | .fail n, .fail n', h => by simp [Stmt.same] at h; rw [h]
  | .move _, .call _, h | .move _, .line _ _ _ _, h | .move _, .touch _, h
  | .move _, .append _, h | .move _, .remove _, h | .move _, .forEach _ _, h
  | .move _, .ite _ _ _, h | .move _, .fail _, h => by simp [Stmt.same] at h
  | .call _, .move _, h | .call _, .line _ _ _ _, h | .call _, .touch _, h
  | .call _, .append _, h | .call _, .remove _, h | .call _, .forEach _ _, h
  | .call _, .ite _ _ _, h | .call _, .fail _, h => by simp [Stmt.same] at h
  | .line _ _ _ _, .move _, h | .line _ _ _ _, .call _, h | .line _ _ _ _, .touch _, h
  | .line _ _ _ _, .append _, h | .line _ _ _ _, .remove _, h
  | .line _ _ _ _, .forEach _ _, h | .line _ _ _ _, .ite _ _ _, h
  | .line _ _ _ _, .fail _, h => by simp [Stmt.same] at h
  | .touch _, .move _, h | .touch _, .call _, h | .touch _, .line _ _ _ _, h
  | .touch _, .append _, h | .touch _, .remove _, h | .touch _, .forEach _ _, h
  | .touch _, .ite _ _ _, h | .touch _, .fail _, h => by simp [Stmt.same] at h
  | .append _, .move _, h | .append _, .call _, h | .append _, .line _ _ _ _, h
  | .append _, .touch _, h | .append _, .remove _, h | .append _, .forEach _ _, h
  | .append _, .ite _ _ _, h | .append _, .fail _, h => by simp [Stmt.same] at h
  | .remove _, .move _, h | .remove _, .call _, h | .remove _, .line _ _ _ _, h
  | .remove _, .touch _, h | .remove _, .append _, h | .remove _, .forEach _ _, h
  | .remove _, .ite _ _ _, h | .remove _, .fail _, h => by simp [Stmt.same] at h
  | .forEach _ _, .move _, h | .forEach _ _, .call _, h | .forEach _ _, .line _ _ _ _, h
  | .forEach _ _, .touch _, h | .forEach _ _, .append _, h | .forEach _ _, .remove _, h
  | .forEach _ _, .ite _ _ _, h | .forEach _ _, .fail _, h => by simp [Stmt.same] at h
  | .ite _ _ _, .move _, h | .ite _ _ _, .call _, h | .ite _ _ _, .line _ _ _ _, h
  | .ite _ _ _, .touch _, h | .ite _ _ _, .append _, h | .ite _ _ _, .remove _, h
  | .ite _ _ _, .forEach _ _, h | .ite _ _ _, .fail _, h => by simp [Stmt.same] at h
  | .fail _, .move _, h | .fail _, .call _, h | .fail _, .line _ _ _ _, h
  | .fail _, .touch _, h | .fail _, .append _, h | .fail _, .remove _, h
  | .fail _, .forEach _ _, h | .fail _, .ite _ _ _, h => by simp [Stmt.same] at h

theorem Stmt.sameAll_eq : ∀ a b : List Stmt, Stmt.sameAll a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [Stmt.sameAll, Bool.and_eq_true] at h
    rw [Stmt.same_eq x y h.1, Stmt.sameAll_eq xs ys h.2]
  | [], _ :: _, h => by simp [Stmt.sameAll] at h
  | _ :: _, [], h => by simp [Stmt.sameAll] at h
end

/-! ## Branch paths -/

/-- Every way through a body: each `if` contributes both branches (an `if`
with two empty branches, such as a `let`, contributes nothing). -/
def pathsR : List RStmt → List (List RStmt)
  | [] => [[]]
  | .ite _ thn els :: rest =>
    let heads := if thn.isEmpty && els.isEmpty then [[]] else pathsR thn ++ pathsR els
    heads.flatMap fun h => (pathsR rest).map (h ++ ·)
  | s :: rest => (pathsR rest).map (s :: ·)

/-! ## Conditions in a level -/

/-- An atom the level cannot read: anything but the target's own states. -/
def foreignT : LExpr → List LExpr
  | .line _ _ => []
  | .not e => foreignT e
  | .and a b => foreignT a ++ foreignT b
  | .or a b => foreignT a ++ foreignT b
  | .lit _ => []
  | e => [e]

/-- A condition in the target's loop body, in the level: the loop entity's
states are the level's own (`is`), every other atom is `val` of it. -/
def tcond (val : LExpr → Bool) : LExpr → LExpr
  | .line d ss => .is d ss
  | .not e => .not (tcond val e)
  | .and a b => .and (tcond val a) (tcond val b)
  | .or a b => .or (tcond val a) (tcond val b)
  | .lit b => .lit b
  | e => .lit (val e)

/-- A condition in a loop over one of the target's own lists: the loop
entity's states stay `line`, every other atom is `val` of it. -/
def ccond (val : LExpr → Bool) : LExpr → LExpr
  | .line d ss => .line d ss
  | .not e => .not (ccond val e)
  | .and a b => .and (ccond val a) (ccond val b)
  | .or a b => .or (ccond val a) (ccond val b)
  | .lit b => .lit b
  | e => .lit (val e)

/-! ## A loop body on one target entity -/

/-- The members of a loop over one of the target's own lists: its moves
(filters in Core's `forEach`) and `if`s. -/
def cStmts (val : LExpr → Bool) : List EStmt → List Stmt
  | [] => []
  | .move d ss t _ :: rest => .move ⟨d, ss, t⟩ :: cStmts val rest
  | .ite c thn els :: rest => .ite (ccond val c) (cStmts val thn) (cStmts val els) :: cStmts val rest
  | _ :: rest => cStmts val rest

/-- A loop body run on one target entity, in its level: a move is a filter
(§7.14.4), so it becomes `if x is sources { move }`; a loop over one of its
own lists stays a loop. -/
def tStmts (val : LExpr → Bool) : List EStmt → List Stmt
  | [] => []
  | .move d ss t _ :: rest => .ite (.is d ss) [.move ⟨d, ss, t⟩] [] :: tStmts val rest
  | .ite c thn els :: rest => .ite (tcond val c) (tStmts val thn) (tStmts val els) :: tStmts val rest
  | .forEach l body :: rest => .forEach l (cStmts val body) :: tStmts val rest
  | _ :: rest => tStmts val rest

/-- The atoms of a loop body on the target that the level cannot read. -/
def foreignC : List EStmt → List LExpr
  | [] => []
  | .ite c thn els :: rest => foreignT c ++ foreignC thn ++ foreignC els ++ foreignC rest
  | _ :: rest => foreignC rest

def foreignB : List EStmt → List LExpr
  | [] => []
  | .ite c thn els :: rest => foreignT c ++ foreignB thn ++ foreignB els ++ foreignB rest
  | .forEach _ body :: rest => foreignC body ++ foreignB rest
  | _ :: rest => foreignB rest

/-- Every valuation of the atoms `atoms` (each atom true or false), as a
function; other atoms are false. -/
def valuations : List LExpr → List (LExpr → Bool)
  | [] => [fun _ => false]
  | a :: rest => (valuations rest).flatMap fun v =>
    [fun e => if e = a then false else v e, fun e => if e = a then true else v e]

/-- A loop body on one target entity with every valuation of what it reads
outside the entity. -/
def targetLoop (body : List EStmt) : List (List Stmt) :=
  (valuations (foreignB body)).map fun val => tStmts val body

/-! ## What one action does to one entity of type `T` -/

/-- A change by identity of the target itself (the change of `lines[k]...`
when `lines` holds targets), in its level. -/
def ownE : EStmt → List Stmt
  | .add l _ => [.append l]
  | .drop l _ _ _ _ => [.remove l]
  | .atMove l _ d ss t _ => [.line l d ss t]
  | .byKey l _ _ => [.touch l]
  | _ => []

/-- The changes by identity, grouped by the chain of `(list, key
parameter)` steps that reaches a target. -/
abbrev Groups := List (List (Nat × Nat) × List Stmt)

def Groups.add (gs : Groups) (chain : List (Nat × Nat)) (body : List Stmt) : Groups :=
  if gs.any (·.1 == chain) then gs.map fun (c, b) => if c == chain then (c, b ++ body) else (c, b)
  else gs ++ [(chain, body)]

/-- Change `c` of entity `ent`, reached by `chain`: a change of a target
joins its chain's group; a change further down follows the chain. -/
def walkE (T : Name) (ent : REntity) (chain : List (Nat × Nat)) (gs : Groups) : EStmt → Groups
  | .byKey l k c =>
    let gs := if ent.name = T then gs.add chain (ownE (.byKey l k c)) else gs
    walkE T (ent.list l).2 (chain ++ [(l, k)]) gs c
  | .atMove l k d ss t f =>
    let gs := if ent.name = T then gs.add chain (ownE (.atMove l k d ss t f)) else gs
    if (ent.list l).2.name = T then gs.add (chain ++ [(l, k)]) [.move ⟨d, ss, t⟩] else gs
  | c => if ent.name = T then gs.add chain (ownE c) else gs

/-- The members of one branch path of an aggregate action that change one
target entity by identity, grouped per chain. -/
def groupsOf (T : Name) (r : RAggregate) : List RStmt → Groups → Groups
  | [], gs => gs
  | .atMove l k d ss t _ :: rest, gs =>
    groupsOf T r rest (if (r.entity l).name = T then gs.add [(l, k)] [.move ⟨d, ss, t⟩] else gs)
  | .atSet l k _ _ :: rest, gs =>
    groupsOf T r rest (if (r.entity l).name = T then gs.add [(l, k)] [] else gs)
  | .atE l k c :: rest, gs => groupsOf T r rest (walkE T (r.entity l) [(l, k)] gs c)
  | _ :: rest, gs => groupsOf T r rest gs

/-- `for each` over the entities of a list of `ent`'s type with `body`:
when they are targets, the body on one of them; otherwise the loops of the
body (in any branch) over their own lists. -/
def loopIn (T : Name) (ent : REntity) : List EStmt → List (List Stmt)
  | [] => []
  | .forEach l b :: rest =>
    (if (ent.list l).2.name = T then targetLoop b else loopIn T (ent.list l).2 b) ++
      loopIn T ent rest
  | .ite _ thn els :: rest => loopIn T ent thn ++ loopIn T ent els ++ loopIn T ent rest
  | _ :: rest => loopIn T ent rest

/-- The loops of one branch path of an aggregate action that reach targets. -/
def loopsOf (T : Name) (r : RAggregate) : List RStmt → List (List Stmt)
  | [] => []
  | .forEach l b :: rest =>
    (if (r.entity l).name = T then targetLoop b else loopIn T (r.entity l) b) ++
      loopsOf T r rest
  | _ :: rest => loopsOf T r rest

/-- Every body a step of action `act` can be, seen from one entity of type
`T` (an empty body is no step). -/
def levelBodies (T : Name) (r : RAggregate) (act : RAction) : List (List Stmt) :=
  ((pathsR act.body).flatMap fun p =>
    (groupsOf T r p []).map (·.2) ++ loopsOf T r p).filter (!·.isEmpty)

/-- The level `lvl` of entity type `T` has a step for everything every
action of every aggregate of the program can do to one such entity. -/
def covers (T : Name) (program : List RAggregate) (lvl : LAggregate) : Bool :=
  program.all fun r => r.actions.all fun act =>
    act.delete || (levelBodies T r act).all fun b =>
      lvl.actions.any fun a => decide (a.guard = .lit true) && Stmt.sameAll a.body b

end Entia.Run
