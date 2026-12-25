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

/-- What the slots of the rewritten body expect: of its own (`at_`) what
they did before. -/
def expects (lets : Nat → Option Ty) (k : Nat) : Option Ty :=
  if k % 3 = 0 ∧ k ≠ 0 then lets (k / 3 - 1) else none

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

/-- The entity the positions `ks` lead to, in the rewritten body. -/
def atPath (c : Ctx) (ks : List Nat) : Expr :=
  (ks.zip c.path).foldl (fun e (k, d) => .itemAt (.field e d.field) (.letVal (at_ k)))
    (.letVal (at_ 0))

mutual
/-- An expression of the body read in the rewritten one: slots in their new
places, and the entity followed read from slot 0. Inside the change of an
item, the last of the positions `ks`, the first parameters are that item and
those around it, inner first; `bound` more are bound in the expression. -/
def expr (c : Ctx) (ks : List Nat) (bound : Nat) : Expr → Expr
  | .param p =>
    if p < bound then .param p
    else if p - bound < ks.length then
      let level := ks.length - (p - bound)
      if level = c.path.length then .letVal 0 else atPath c (ks.take level)
    else .param (p - ks.length)
  | .letVal k => .letVal (at_ k)
  | .itemAt a b =>
    let e := .itemAt (expr c ks bound a) (expr c ks bound b)
    match chain c (.itemAt a b) with
    | some around =>
      if around.length = c.path.length then .choose (isHere around) (.letVal 0) e else e
    | none => e
  | .bool b => .bool b
  | .int i => .int i
  | .text t => .text t
  | .dec x => .dec x
  | .none => .none
  | .some e => .some (expr c ks bound e)
  | .shape e s fs => .shape (expr c ks bound e) s fs
  | .field e f => .field (expr c ks bound e) f
  | .neg t e => .neg t (expr c ks bound e)
  | .not e => .not (expr c ks bound e)
  | .length e => .length (expr c ks bound e)
  | .trim e => .trim (expr c ks bound e)
  | .count e => .count (expr c ks bound e)
  | .isInt e => .isInt (expr c ks bound e)
  | .toInt e => .toInt (expr c ks bound e)
  | .isNone e => .isNone (expr c ks bound e)
  | .distinct r e => .distinct r (expr c ks bound e)
  | .held e => .held (expr c ks bound e)
  | .inCase o a b e => .inCase o a b (expr c ks bound e)
  | .isCase a e => .isCase a (expr c ks bound e)
  | .caseOf a e => .caseOf a (expr c ks bound e)
  | .entity n fs ds => .entity n (exprs c ks bound fs) (dims c ks bound ds)
  | .entityState e d => .entityState (expr c ks bound e) d
  | .entityMove e d t fs => .entityMove (expr c ks bound e) d t (exprs c ks bound fs)
  | .stateField e d t i => .stateField (expr c ks bound e) d t i
  | .list es => .list (exprs c ks bound es)
  | .record v es => .record v (exprs c ks bound es)
  | .call f es => .call f (exprs c ks bound es)
  | .join es => .join (exprs c ks bound es)
  | .withFields e fs => .withFields (expr c ks bound e) (fields c ks bound fs)
  | .entityWith e fs => .entityWith (expr c ks bound e) (fields c ks bound fs)
  | .arith o t a b => .arith o t (expr c ks bound a) (expr c ks bound b)
  | .order o t a b => .order o t (expr c ks bound a) (expr c ks bound b)
  | .textBefore i a b => .textBefore i (expr c ks bound a) (expr c ks bound b)
  | .equal a b => .equal (expr c ks bound a) (expr c ks bound b)
  | .append a b => .append (expr c ks bound a) (expr c ks bound b)
  | .and a b => .and (expr c ks bound a) (expr c ks bound b)
  | .or a b => .or (expr c ks bound a) (expr c ks bound b)
  | .implies a b => .implies (expr c ks bound a) (expr c ks bound b)
  | .remainder a b => .remainder (expr c ks bound a) (expr c ks bound b)
  | .orElse t a b => .orElse t (expr c ks bound a) (expr c ks bound b)
  | .listFind a f b => .listFind (expr c ks bound a) f (expr c ks bound b)
  | .listRemoveAt a b => .listRemoveAt (expr c ks bound a) (expr c ks bound b)
  | .listUpdate a b item =>
    .listUpdate (expr c ks bound a) (expr c ks bound b) (expr c ks (bound + 1) item)
  | .listMap a item => .listMap (expr c ks bound a) (expr c ks (bound + 1) item)
  | .listAll a item => .listAll (expr c ks bound a) (expr c ks (bound + 1) item)
  | .choose a b d => .choose (expr c ks bound a) (expr c ks bound b) (expr c ks bound d)
def exprs (c : Ctx) (ks : List Nat) (bound : Nat) : List Expr → List Expr
  | [] => []
  | e :: es => expr c ks bound e :: exprs c ks bound es
def fields (c : Ctx) (ks : List Nat) (bound : Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (f, e) :: es => (f, expr c ks bound e) :: fields c ks bound es
def dims (c : Ctx) (ks : List Nat) (bound : Nat) :
    List (Nat × List Expr) → List (Nat × List Expr)
  | [] => []
  | (s, es) :: ds => (s, exprs c ks bound es) :: dims c ks bound ds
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

/-- What a new value of the entity `ks` lead to, a change in as many others,
does to the entity followed. -/
def ofItem (c : Ctx) : Nat → List Nat → Expr → Option (List Change)
  | 0, _, _ => none
  | fuel + 1, ks, e =>
    let self : Expr → Bool := fun
      | .letVal 0 => ks.isEmpty
      | .param 0 => !ks.isEmpty
      | _ => false
    -- The identity of an entity on the path never changes.
    if ks ≠ [] && setsKey (c.path.getD (ks.length - 1) default).key e then none
    else if ks.length = c.path.length then
      some [(isHere ks, [(0, expr c ks 0 e)])]
    else match e, c.path[ks.length]? with
    | .entityMove r _ _ _, _ => if self r then some [] else none
    | .entityWith r fs, some d =>
      if !self r then none
      else match fs.filter (·.1 == d.field) with
      | [] => some []
      | [(_, .listUpdate (.field r' f) (.letVal k) item)] =>
        if self r' && f == d.field && c.found.lookup k == some ks then
          ofItem c fuel (ks ++ [k]) item
        else none
      | [(_, .append (.field r' f) item)] =>
        if self r' && f == d.field then
          let x := expr c ks 0 item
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

/-- The first of two levels, where there is one. -/
def first : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | none, b => b
  | a, none => a

/-- The first level of the path whose list a new value of an entity on the
path takes an entity out of. -/
def takes : List Down → Expr → Option Nat
  | d :: path, .entityWith _ fs => fs.foldl (fun out change => first out (match change with
    | (f, .listRemoveAt _ _) => if f == d.field then some 0 else none
    | (f, .listUpdate _ _ item) => if f == d.field then (takes path item).map (· + 1) else none
    | _ => none)) none
  | _, _ => none

/-- Every slot a block writes, and the first level of the path whose list it
takes an entity out of. -/
def writes (path : List Down) : Block → List Nat × Option Nat
  | .letS k e rest =>
    let (ks, out) := writes path rest
    (k :: ks, first out (takes path e))
  | .check _ rest => writes path rest
  | .ifS _ a b rest =>
    let (k1, o1) := writes path a
    let (k2, o2) := writes path b
    let (k3, o3) := writes path rest
    (k1 ++ k2 ++ k3, first o1 (first o2 o3))
  | .loop k _ _ body rest =>
    let (k1, o1) := writes path body
    let (k2, o2) := writes path rest
    (k :: k1 ++ k2, first o1 o2)
  | _ => ([], none)

/-- An entity left a list of the path at this level: the entities after it
moved up, so no position in such a list is known any longer, nor one in a
list further down. A position in a list around it still is. -/
def Ctx.moved (c : Ctx) : Option Nat → Ctx
  | none => c
  | some level => { c with found := c.found.filter fun x => x.2.length < level }

/-- Slot `k` is written: a position in it is known no longer. -/
def Ctx.lose (c : Ctx) (k : Nat) : Ctx :=
  { c with found := c.found.filter fun x => x.1 != k && !x.2.contains k }

/-- What is still known after a block that may have run. -/
def Ctx.after (c : Ctx) (b : Block) : Ctx :=
  let (ks, out) := writes c.path b
  ks.foldl Ctx.lose (c.moved out)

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
  | .letS 0 (.param 0) rest => return .letS (at_ 0) (.param 0) (← block c rest)
  | .letS 0 e rest => do
    let own : Expr → Expr := expr c [] 0
    let xs ← ofItem c (c.path.length + 1) [] e
    let c' := c.moved (takes c.path e)
    let rest' ← block c' rest
    return xs.foldr Change.before (.letS (at_ 0) (own e) rest')
  | .letS k e rest => do
    let c0 := c.lose k
    let e' := expr c [] 0 e
    match e with
    | .listFind list _ _ =>
      match chainList c0 list with
      | some ks =>
        let rest' ← block { c0 with found := (k, ks) :: c0.found } rest
        return .letS (at_ k) e' (.ifS (c.isIt ks (expr c [] 0 list) k)
          (.letS (here k) (.bool true) .done) (.letS (here k) (.bool false) .done) rest')
      | none => return .letS (at_ k) e' (← block c0 rest)
    | _ => return .letS (at_ k) e' (← block c0 rest)
  | .check cond rest => do return .check (expr c [] 0 cond) (← block c rest)
  | .ifS b thn els rest => do
    return .ifS (expr c [] 0 b) (← block c thn) (← block c els)
      (← block ((c.after thn).after els) rest)
  | .loop k a b body rest => do
    let a' := expr c [] 0 a
    let b' := expr c [] 0 b
    let c0 := (c.after body).lose k
    let list := match a, b with
      | .int 0, .arith .sub false (.count l) (.int 1) => (chainList c0 l).map (l, ·)
      | _, _ => none
    match list with
    | some (l, ks) =>
      let body' ← block { c0 with found := (k, ks) :: c0.found } body
      let rest' ← block c0 rest
      return .letS (seen k) (.bool false) (.loop (at_ k) a' b'
        (.ifS (.and (.not (.letVal (seen k))) (c.isIt ks (expr c [] 0 l) k))
          (.letS (seen k) (.bool true) (.letS (here k) (.bool true) .done))
          (.letS (here k) (.bool false) .done) body')
        (.check (.or (.letVal (seen k)) (.not (.and (.letVal 1) (isHere ks)))) rest'))
    | none => return .loop (at_ k) a' b' (← block c0 body) (← block c0 rest)
  | _ => none

end Track
end Entia.States
