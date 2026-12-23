import Entia.Core.StateQuant

/-!
# Following one entity through a body (SPEC.md §7.14.10)

An invariant of an entity is checked as an aggregate's is: by the states
the entity can get in. `Block.track` rewrites the body of an action so that
one entity of the aggregate, wherever it is owned, is followed in a let slot
of its own. The entity is the one with given identities along a path of owned
lists, so which one it is never changes; it may not be there yet, or no
longer. Everything the body did before it still does, in slots of their own,
so the rewritten body runs as the body does; the state checker (`aBlock`)
reads it with that entity as its root and needs no rules for depth.

Slots of the rewritten body: 0 the entity, 1 whether it is there; slot `k`
of the body is in `at_ k`, `here k` says that the position in slot `k` is the
entity's (or that of the entity around it at that level), and `seen k`
that the loop in slot `k` has been at it.
-/

namespace Entia.States
open Entia.Core Entia.Run

/-- One step down a path: the field of an owned list and, of its entities,
the field that is the identity. -/
structure Down where
  field : Nat
  key : Nat
  deriving Repr, DecidableEq, Inhabited

namespace Track

def seen (k : Nat) : Nat := 3 * k + 2
def at_ (k : Nat) : Nat := 3 * k + 3
def here (k : Nat) : Nat := 3 * k + 4

/-- What a rewriting knows: the path, the parameters of the body (after them
come the identities of the path), and of a slot that holds a position in a
list of the path the slots of the positions around it. -/
structure Ctx where
  path : List Down
  params : Nat
  found : List (Nat × List Nat) := []

/-- An entity on the path, by the slots of the positions that lead to it
from the aggregate in slot 0. -/
def chain (c : Ctx) : Expr → Option (List Nat)
  | .letVal 0 => some []
  | .itemAt (.field e f) (.letVal k) =>
    match chain c e with
    | some ks =>
      if (c.path[ks.length]?).map (·.field) = some f ∧ c.found.lookup k = some ks then
        some (ks ++ [k])
      else none
    | none => none
  | _ => none

/-- An owned list of the path, by the positions that lead to the entity that
has it. -/
def chainList (c : Ctx) : Expr → Option (List Nat)
  | .field e f =>
    match chain c e with
    | some ks => if (c.path[ks.length]?).map (·.field) = some f then some ks else none
    | none => none
  | _ => none

/-- Whether the entity the positions `ks` lead to is the one followed, or
the one around it at that level. -/
def isHere (ks : List Nat) : Expr :=
  match ks.getLast? with
  | none => .bool true
  | some k => .letVal (here k)

mutual
/-- An expression of the body read in the rewritten one: slots in their new
places, and the entity followed read from slot 0. Inside the change of an
item that is that entity (`inner = some n`, `n` changes deep), parameter 0
is the entity too. -/
def expr (c : Ctx) (inner : Option Nat) (bound : Nat) : Expr → Expr
  | .param p =>
    match inner with
    | none => .param p
    | some n => if p < bound then .param p else if p = bound then .letVal 0 else .param (p - n)
  | .letVal k => .letVal (at_ k)
  | .itemAt a b =>
    let e := .itemAt (expr c inner bound a) (expr c inner bound b)
    match chain c (.itemAt a b) with
    | some ks => if ks.length = c.path.length then .choose (isHere ks) (.letVal 0) e else e
    | none => e
  | .bool b => .bool b
  | .int i => .int i
  | .text t => .text t
  | .dec x => .dec x
  | .none => .none
  | .some e => .some (expr c inner bound e)
  | .shape e s fs => .shape (expr c inner bound e) s fs
  | .field e f => .field (expr c inner bound e) f
  | .neg t e => .neg t (expr c inner bound e)
  | .not e => .not (expr c inner bound e)
  | .length e => .length (expr c inner bound e)
  | .trim e => .trim (expr c inner bound e)
  | .count e => .count (expr c inner bound e)
  | .isInt e => .isInt (expr c inner bound e)
  | .toInt e => .toInt (expr c inner bound e)
  | .isNone e => .isNone (expr c inner bound e)
  | .held e => .held (expr c inner bound e)
  | .inCase a b e => .inCase a b (expr c inner bound e)
  | .isCase a e => .isCase a (expr c inner bound e)
  | .caseOf a e => .caseOf a (expr c inner bound e)
  | .entity n fs ds => .entity n (exprs c inner bound fs) (dims c inner bound ds)
  | .entityState e d => .entityState (expr c inner bound e) d
  | .entityMove e d t fs => .entityMove (expr c inner bound e) d t (exprs c inner bound fs)
  | .stateField e d t i => .stateField (expr c inner bound e) d t i
  | .list es => .list (exprs c inner bound es)
  | .record v es => .record v (exprs c inner bound es)
  | .call f es => .call f (exprs c inner bound es)
  | .join es => .join (exprs c inner bound es)
  | .withFields e fs => .withFields (expr c inner bound e) (fields c inner bound fs)
  | .entityWith e fs => .entityWith (expr c inner bound e) (fields c inner bound fs)
  | .arith o t a b => .arith o t (expr c inner bound a) (expr c inner bound b)
  | .order o t a b => .order o t (expr c inner bound a) (expr c inner bound b)
  | .equal a b => .equal (expr c inner bound a) (expr c inner bound b)
  | .append a b => .append (expr c inner bound a) (expr c inner bound b)
  | .and a b => .and (expr c inner bound a) (expr c inner bound b)
  | .or a b => .or (expr c inner bound a) (expr c inner bound b)
  | .implies a b => .implies (expr c inner bound a) (expr c inner bound b)
  | .remainder a b => .remainder (expr c inner bound a) (expr c inner bound b)
  | .orElse t a b => .orElse t (expr c inner bound a) (expr c inner bound b)
  | .listFind a f b => .listFind (expr c inner bound a) f (expr c inner bound b)
  | .listRemoveAt a b => .listRemoveAt (expr c inner bound a) (expr c inner bound b)
  | .listUpdate a b item =>
    .listUpdate (expr c inner bound a) (expr c inner bound b) (expr c inner (bound + 1) item)
  | .listMap a item => .listMap (expr c inner bound a) (expr c inner (bound + 1) item)
  | .listAll a item => .listAll (expr c inner bound a) (expr c inner (bound + 1) item)
  | .choose a b d => .choose (expr c inner bound a) (expr c inner bound b) (expr c inner bound d)
def exprs (c : Ctx) (inner : Option Nat) (bound : Nat) : List Expr → List Expr
  | [] => []
  | e :: es => expr c inner bound e :: exprs c inner bound es
def fields (c : Ctx) (inner : Option Nat) (bound : Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (f, e) :: es => (f, expr c inner bound e) :: fields c inner bound es
def dims (c : Ctx) (inner : Option Nat) (bound : Nat) :
    List (Nat × List Expr) → List (Nat × List Expr)
  | [] => []
  | (s, es) :: ds => (s, exprs c inner bound es) :: dims c inner bound ds
end

/-- What happens to the entity followed: where the condition is true, these
slots are written, in order. -/
abbrev Change := Expr × List (Nat × Expr)

def Change.before (x : Change) (rest : Block) : Block :=
  .ifS x.1 (x.2.foldr (fun s b => .letS s.1 s.2 b) .done) .done rest

/-- The identity of the path at `level`. -/
def Ctx.key (c : Ctx) (level : Nat) : Expr := .param (c.params + level)

/-- The entity followed inside `value`, which is an entity at `level` of the
path that `cond` says has the path's identity: whether it is there, and what
it is. -/
def inside (c : Ctx) : List Down → Nat → Expr → Expr → Expr × Expr
  | [], _, cond, value => (cond, value)
  | d :: more, level, cond, value =>
    let list := Expr.field value d.field
    let pos := Expr.listFind list (some d.key) (c.key level)
    inside c more (level + 1) (.and cond (.not (.equal pos (.int (-1))))) (.itemAt list pos)

/-- Whether a new value of an entity sets this field of it. -/
def setsKey (key : Nat) : Expr → Bool
  | .entityWith e fs => fs.any (·.1 == key) || setsKey key e
  | .entityMove e _ _ _ => setsKey key e
  | _ => false

/-- What a change of an owned list, in the entity `ks` lead to, `deep`
changes deep, does to the entity followed. -/
def ofItem (c : Ctx) : Nat → List Nat → Nat → Expr → Option (List Change)
  | 0, _, _, _ => none
  | fuel + 1, ks, deep, e =>
    let self : Expr → Bool := fun
      | .letVal 0 => deep == 0
      | .param 0 => deep != 0
      | _ => false
    -- The identity of an entity on the path never changes.
    if ks ≠ [] && setsKey (c.path.getD (ks.length - 1) default).key e then none
    else if ks.length = c.path.length then
      some [(isHere ks, [(0, expr c (some deep) 0 e)])]
    else match e, c.path[ks.length]? with
    | .entityMove r _ _ _, _ => if self r then some [] else none
    | .entityWith r fs, some d =>
      if !self r then none
      else match fs.filter (·.1 == d.field) with
      | [] => some []
      | [(_, .listUpdate (.field r' f) (.letVal k) item)] =>
        if self r' && f == d.field && c.found.lookup k == some ks then
          ofItem c fuel (ks ++ [k]) (deep + 1) item
        else none
      | [(_, .append (.field r' f) item)] =>
        if self r' && f == d.field then
          let x := expr c (if deep = 0 then none else some deep) 0 item
          let (cond, value) := inside c (c.path.drop (ks.length + 1)) (ks.length + 1)
            (.and (.and (.not (.letVal 1)) (isHere ks))
              (.equal (.field x d.key) (c.key ks.length))) x
          some [(cond, [(1, .bool true), (0, value)])]
        else none
      | [(_, .listRemoveAt (.field r' f) (.letVal k))] =>
        if self r' && f == d.field && c.found.lookup k == some ks then
          some [(.letVal (here k), [(1, .bool false)])]
        else none
      | _ => none
    | _, _ => none

/-- Whether a new value of an entity on the path takes an entity out of a
list of the path below it. -/
def takes : List Down → Expr → Bool
  | d :: path, .entityWith _ fs => fs.any fun
    | (f, .listRemoveAt _ _) => f == d.field
    | (f, .listUpdate _ _ item) => f == d.field && takes path item
    | _ => false
  | _, _ => false

/-- Every slot a block writes, and whether it takes an entity out of a list
of the path. -/
def writes (path : List Down) : Block → List Nat × Bool
  | .letS k e rest =>
    let (ks, out) := writes path rest
    (k :: ks, out || takes path e)
  | .check _ _ _ rest => writes path rest
  | .ifS _ a b rest =>
    let (k1, o1) := writes path a
    let (k2, o2) := writes path b
    let (k3, o3) := writes path rest
    (k1 ++ k2 ++ k3, o1 || o2 || o3)
  | .loop k _ _ body rest =>
    let (k1, o1) := writes path body
    let (k2, o2) := writes path rest
    (k :: k1 ++ k2, o1 || o2)
  | _ => ([], false)

/-- Slot `k` is written: a position in it is known no longer. -/
def Ctx.lose (c : Ctx) (k : Nat) : Ctx :=
  { c with found := c.found.filter fun x => x.1 != k && !x.2.contains k }

/-- What is still known after a block that may have run. -/
def Ctx.after (c : Ctx) (b : Block) : Ctx :=
  let (ks, out) := writes c.path b
  if out then { c with found := [] } else ks.foldl Ctx.lose c

/-- Whether the position in slot `k`, of a list the positions `ks` lead to,
is the followed entity's: where the entity is there, for the last level. -/
def Ctx.isIt (c : Ctx) (ks : List Nat) (list : Expr) (k : Nat) : Expr :=
  let pos := Expr.listFind list ((c.path[ks.length]?).map (·.key)) (c.key ks.length)
  let there := if ks.length + 1 = c.path.length then .and (.letVal 1) (isHere ks) else isHere ks
  .and there (.and (.not (.equal (.letVal (at_ k)) (.int (-1)))) (.equal (.letVal (at_ k)) pos))

/-- The body of an action, following the entity; `none` where it changes
the aggregate in a way that is not followed. -/
def block (c : Ctx) : Block → Option Block
  | .done => some .done
  | .ret (.letVal 0) => some (.ret (.choose (.letVal 1) (.letVal 0) (.bool false)))
  | .letS 0 e rest => do
    let own : Expr → Expr := expr c none 0
    let xs ← ofItem c (c.path.length + 1) [] 0 e
    let c' := if takes c.path e then { c with found := [] } else c
    let rest' ← block c' rest
    return xs.foldr Change.before (.letS (at_ 0) (own e) rest')
  | .letS k e rest => do
    let c0 := c.lose k
    let e' := expr c none 0 e
    match e with
    | .listFind list _ _ =>
      match chainList c0 list with
      | some ks =>
        let rest' ← block { c0 with found := (k, ks) :: c0.found } rest
        return .letS (at_ k) e' (.ifS (c.isIt ks (expr c none 0 list) k)
          (.letS (here k) (.bool true) .done) (.letS (here k) (.bool false) .done) rest')
      | none => return .letS (at_ k) e' (← block c0 rest)
    | _ => return .letS (at_ k) e' (← block c0 rest)
  | .check f _ rules rest => do
    return .check f [] (rules.map fun r => (expr c none 0 r.1, [])) (← block c rest)
  | .ifS b thn els rest => do
    return .ifS (expr c none 0 b) (← block c thn) (← block c els)
      (← block ((c.after thn).after els) rest)
  | .loop k a b body rest => do
    let a' := expr c none 0 a
    let b' := expr c none 0 b
    let c0 := (c.after body).lose k
    let list := match a, b with
      | .int 0, .arith .sub false (.count l) (.int 1) => (chainList c0 l).map (l, ·)
      | _, _ => none
    match list with
    | some (l, ks) =>
      let body' ← block { c0 with found := (k, ks) :: c0.found } body
      let rest' ← block c0 rest
      return .letS (seen k) (.bool false) (.loop (at_ k) a' b'
        (.ifS (.and (.not (.letVal (seen k))) (c.isIt ks (expr c none 0 l) k))
          (.letS (seen k) (.bool true) (.letS (here k) (.bool true) .done))
          (.letS (here k) (.bool false) .done) body')
        (.check "" [] [(.or (.letVal (seen k)) (.not (.and (.letVal 1) (isHere ks))), [])] rest'))
    | none => return .loop (at_ k) a' b' (← block c0 body) (← block c0 rest)
  | _ => none

end Track
end Entia.States
