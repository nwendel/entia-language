import Lean.Data.Json
import Entia
import Entia.RunForm

/-!
# `entia-ref`: the Lean reference as a program

`entia-ref run` is an executor (SPEC.md §12): it reads a program's run form
as JSON on stdin, as `entia core` prints it, and runs one of its commands or
functions. With `--audit` it also checks what the proofs take of the program
and say of the run (§12.7). JSON decoding and encoding here are not verified;
the executor is.
-/

open Lean Entia.Core

namespace Entia.Ref

def fields (j : Json) : Except String (List Core.Field) := do
  (← arr j).mapM fun f => do return ⟨← str (← field f "name"), ← ty (← field f "type")⟩

def dimensions (j : Json) : Except String (List Dimension) := do
  (← arr j).mapM fun d => do
    let states ← (← arr (← field d "states")).mapM fun s => do
      return ({ name := ← str (← field s "name"), fields := ← fields (← field s "fields") } : State)
    return ({ name := ← str (← field d "name"), states } : Dimension)

/-! ## The run form (SPEC.md §11.3) -/

namespace Run
open Entia.Run

/-- Everything of the run form. -/
structure Input where
  names : Names
  program : Entia.Made.Program
  /-- What the statements about aggregates, entities and stores read. -/
  aggregates : AggProgram

def shape (j : Json) : Except String Shape := do
  let opt := fun (k : String) => (field j k).toOption
  return { name := ← str (← field j "name"), fields := ← fields (← field j "fields"),
           dims := ← ((opt "dims").map dimensions).getD (pure []),
           key := ← ((opt "key").map nat).getD (pure 0) }

def paramTypes (j : Json) : Except String (List Ty) := do
  return (← fields (← field j "params")).map (·.ty)

/-- A type with its refinements (SPEC.md §7.37.1). -/
partial def guarded (j : Json) : Except String Results.CTy :=
  (do let r ← field j "refined"; return .refined (← str (← field r "name")) (← guarded (← field r "base"))) <|>
  (do guarded (← field (← field j "identity") "base")) <|>
  (do return .list (← guarded (← field j "list"))) <|>
  (do return .option (← guarded (← field j "option"))) <|>
  match ty j with
  | .ok (.valueRef n) | .ok (.choice n) | .ok (.entityRef n) => return .named n
  | .ok _ => return .leaf
  | .error e => throw e

/-- What a value from outside is checked against, per declared type (SPEC.md
§7.37). -/
def guards (names : Names) (j : Json) : Except String Results.Guards := do
  let rule := fun (i : Json) => do
    return ({ name := ← str (← field i "name"), expr := ← exprIn names noHook (← field i "expr") } :
      Results.Rule)
  -- The invariants of the values and the refinements, by their place there.
  let own ← (← optArr j "invariants").mapM fun i => do
    return ((field i "refinement").toOption.isSome, ← nat (← field i "value"), ← rule i)
  let rulesOf := fun (refinement : Bool) (k : Nat) =>
    own.filterMap fun (r, v, rule) => if r == refinement && v == k then some rule else none
  let bodies ← (← optArr j "bodies").mapM fun b => do
    return (← str (← field b "owner"), ← (← arr (← field b "invariants")).mapM rule)
  let members ← (← optArr j "members").mapM fun m => do
    let name ← str (← field m "name")
    let types := fun (j : Json) => do (← arr j).mapM guarded
    let states ← (← optArr m "states").mapM fun d => do (← arr d).mapM types
    let rules := match names.values.idxOf? name with
      | some k => rulesOf false k
      | none => (bodies.lookup name).getD []
    return ({ name, fields := ← types (← field m "fields"), states, rules } : Results.Guard)
  let refinements ← (← optArr j "refinements").zipIdx.mapM fun (r, k) => do
    return ({ name := ← str (← field r "name"), rules := rulesOf true k } : Results.Guard)
  return members ++ refinements

/-- The entities of a body that are made without an identity, given their
own type. `key` is the field an entity's identity is in. -/
partial def draftsApart (key : Core.Name → Nat) : Json → Json
  | .arr js => .arr (js.map (draftsApart key))
  | j@(.obj _) =>
    match j.getObjVal? "entity", j.getObjVal? "fields" with
    | .ok (.str n), .ok (.arr fs) =>
      let none := match fs[key n]? with
        | some f => (f.getObjVal? "none").toOption.isSome
        | .none => false
      each (if none then j.setObjVal! "entity" (.str (draftName n)) else j)
    | _, _ => each j
  | j => j
where
  each : Json → Json
    | .obj kvs => .mkObj (kvs.toList.map fun (k, v) => (k, draftsApart key v))
    | j => j

/-- Whether a rule of an aggregate, as the run form writes it, reads the
identity of the aggregate, the field `key`: then it says nothing of one that
has none yet (SPEC.md §7.34.2) and is judged where that is given. The
aggregate is parameter `at_`: 0 of the rule, one more under each item that is
read before it, and in a function of `functions` the one it is given as.
`seen` are the functions being read, each with that parameter. A rule that
does anything else with the whole aggregate counts as one that reads it. -/
partial def readsIdentity (functions : List Json) (key : Nat) (seen : List (Nat × Nat)) (at_ : Nat) :
    Json → Bool
  | .arr js => js.any (readsIdentity functions key seen at_)
  | j@(.obj kvs) =>
    let within := readsIdentity functions key seen
    let whole := fun (e : Json) => (e.getObjValAs? Nat "param").toOption == some at_
    whole j || kvs.toList.any fun (k, v) =>
      if ["aggregateField", "entityField", "entityState", "stateField"].contains k
          && (v.getObjVal? "of").toOption.any whole then
        -- A field or a state of the aggregate itself.
        ["aggregateField", "entityField"].contains k
          && (v.getObjValAs? Nat "field").toOption == some key
      else if k == "call" then
        match (v.getObjValAs? Nat "function").toOption, (v.getObjVal? "args").toOption with
        | some f, some (.arr args) => args.toList.zipIdx.any fun (e, p) =>
          if whole e then
            !seen.contains (f, p)
              && readsIdentity functions key ((f, p) :: seen) p (functions.getD f .null)
          else within at_ e
        | _, _ => true
      else if ["listUpdate", "listMap", "listAll", "once"].contains k then
        -- The item is parameter 0 of what is made of it.
        match v with
        | .obj parts => parts.toList.any fun (part, w) =>
          within (if part == "item" then at_ + 1 else at_) w
        | _ => false
      else within at_ v
  | _ => false

/-- The names of `given` whose types have no entity in them: those that do
are taken out until none is left. -/
partial def closedNames (given : List (Core.Name × List Ty)) : List Core.Name :=
  let M : Entia.Made.Making := { owned := fun _ => [], dataNames := given.map (·.1) }
  let kept := given.filter fun (_, ts) => ts.all M.data
  if kept.length == given.length then M.dataNames else closedNames kept

def letTypes (f : Json) : Except String (List Ty) := do
  (← arr (← field f "letTypes")).mapM ty

def input (j : Json) : Except String Input := do
  let values ← (← arr (← field j "values")).mapM shape
  let aggregates ← (← arr (← field j "aggregates")).mapM fun a => do
    return { ← shape a with aggregate := true }
  let all := (← (← arr (← field j "entities")).mapM shape) ++ aggregates
  let choices ← (← optArr j "choices").mapM fun c => do
    return (← str (← field c "name"), ← (← arr (← field c "cases")).mapM ty)
  -- How JSON writes each case (SPEC.md §7.29.6).
  let caseNames ← (← optArr j "choices").mapM fun c => do
    (← arr (← field c "names")).mapM str
  let bodies ← optArr j "bodies"
  -- The actions, the deletions after them.
  let raw ← bodies.mapM fun b => do
    return (← str (← field b "owner"),
      (← arr (← field b "actions")) ++ (← arr (← field b "deletions")))
  let named := fun (fs : List Json) => fs.mapM fun f => do str (← field f "name")
  let commands ← named (← optArr j "commands")
  let owners ← raw.mapM fun (o, xs) => do return (o, ← named xs)
  let entities ← entitiesOf j
  let names : Names := { values := values.map (·.name), commands, owners, entities,
                         choices := caseNames, choiceNames := choices.map (·.1) }
  let keyOf := fun n => ((all.find? (·.name == n)).map (·.key)).getD 0
  let functionsRaw := (← optArr j "functions").map (draftsApart keyOf)
  let fns ← functionsRaw.mapM (functionIn names noHook)
  let sigs ← functionsRaw.mapM fun f => do return (← paramTypes f, ← ty (← field f "result"))
  let lets ← functionsRaw.mapM letTypes
  -- One without an identity (`draftName`), for each aggregate.
  let drafts := aggregates.map fun a => { a with
    name := draftName a.name
    draftOf := some a.name
    fields := a.fields.zipIdx.map fun (f, k) => if k == a.key then { f with ty := .option f.ty } else f }
  let all := all ++ drafts
  let env : Entia.Types.Env :=
    { fields := fun n => (values.find? (·.name == n)).map (·.fields.map (·.ty))
      cases := fun n => (choices.find? (·.1 == n)).map (·.2), sigs
      entities := fun n => (all.find? (·.name == n)).map (·.fields.map (·.ty))
      states := fun n => ((all.find? (·.name == n)).map
        (·.dims.map (·.states.map (·.fields.map (·.ty))))).getD [] }
  -- Each with the rules that hold of it before it has an identity.
  let decls ← ((bodies.zip raw).zip entities).mapM fun ((b, o, xs), entity) => do
    let creates := (← nats (← field b "creates")) ++ (← nats (← field b "drafts"))
    let deletions := (← arr (← field b "deletions")).length
    let rules ← (← arr (← field b "invariants")).mapM fun i => do
      let expr ← field i "expr"
      return (({ name := ← str (← field i "name"), expr := ← exprIn names noHook expr } :
        Entia.Made.Rule), readsIdentity functionsRaw entity.key [] 0 expr)
    let actions ← xs.zipIdx.mapM fun (x, k) => do
      let f ← functionIn names noHook x
      return ({ name := f.name, body := f.body, delete := k + deletions ≥ xs.length,
                lets := ← letTypes x } : BodyAction)
    let early := (rules.filter (!·.2)).map (·.1)
    return ({ entity with
      aggregate := aggregates.any (·.name == o), creates, draft := draftName o, actions,
      rules := rules.map (·.1) }, early)
  let drafts := (decls.filter (·.1.aggregate)).map fun (d, early) =>
    { name := d.draft, key := d.key, lists := d.lists, creates := d.creates, rules := early }
  let decls := decls.map (·.1)
  -- What a constructor of an aggregate gives, the run made (SPEC.md §12.4).
  let constructors := (decls.filter (·.aggregate)).flatMap (·.creates)
  let fns := fns.zipIdx.map fun (f, k) => { f with makes := constructors.contains k }
  let dataNames := closedNames ((values.map fun v => (v.name, v.fields.map (·.ty))) ++ choices)
  let decls := decls ++ drafts
  let choices := (choices.zip caseNames).map fun ((name, cases), names) => ({ name, cases, names } : Choice)
  let kinds : Kinds := { values, choices, shapes := all }
  return { names, program := { env, fns, lets, dataNames, decls }
           aggregates := { owners := decls.map (·.toOwner), kinds, guards := ← guards names j } }

/-! ### Commands (SPEC.md §7.16, §7.26) -/

def base (j : Json) : Except String Effects.Base := do
  match ← str j with
  | "int" => pure .int
  | "string" => pure .string
  | "bool" => pure .bool
  | other => throw s!"not a parameter type of a command: {other}"

/-- A command and the types of its let slots. -/
def commandOf (inp : Input) (j : Json) : Except String (Effects.Command × List Ty) := do
  let params ← (← arr (← field j "params")).mapM fun p => do
    let rules ← (← arr (← field p "rules")).mapM fun r => do
      return (← str (← field r "name"), ← exprIn inp.names noHook (← field r "expr"))
    return ({ name := ← str (← field p "name"), ty := ← ty (← field p "type"), typeName := ← str (← field p "typeName"),
              base := ← (match field p "base" with
                | .ok b => some <$> base b
                | .error _ => pure none)
              unreadable := ← (match field p "unreadable" with
                | .ok n => str n
                | .error _ => pure ""), rules } : Effects.Param)
  return ({
    name := ← str (← field j "name")
    params
    uses := ← (← arr (← field j "uses")).mapM str
    body := ← blockIn inp.names noHook (← arr (← field j "body")) }, ← letTypes j)

/-- The commands of the run form. -/
def commandsOf (inp : Input) (j : Json) : Except String (List (Effects.Command × List Ty)) := do
  (← optArr j "commands").mapM (commandOf inp)

/-- With `--audit`: the functions of the run form that the Lean type
checker (`Entia.Types.checkBody`, proved to follow the typing rules,
`checkProgram_sound`, `checkBody_sound`) does not find well-typed. Empty means the program is
well-typed, so `Entia.Types.type_soundness` holds of it: no function of
it gets stuck. -/
def typeProblems (inp : Input) (j : Json) : Except String (List String) := do
  let env := inp.program.env
  let fns := inp.program.fns
  let wrong := ((fns.zip env.sigs).zip inp.program.lets).filter fun ((f, sig), lts) =>
    !Entia.Types.checkFunction env sig lts f
  -- The actions and deletions are functions too.
  let mut bodies := []
  for (b, d) in (← optArr j "bodies").zip inp.program.decls do
    for (f, a) in ((← arr (← field b "actions")) ++ (← arr (← field b "deletions"))).zip d.actions do
      let sig := (← paramTypes f, ← ty (← field f "result"))
      if !Entia.Types.checkFunction env sig a.lets { name := a.name, body := a.body } then
        bodies := s!"`{d.name}.{a.name}` is not well-typed (Entia.Types)" :: bodies
  -- What a command keeps in a `let` is new (`Program.made_outside`).
  let P := inp.program
  let M := P.making
  if !M.closed P.env P.lets P.fns then
    bodies := "it is not settled what the functions do with entities (Entia.Made)" :: bodies
  for (c, lets) in ← commandsOf inp j do
    let ctx : Entia.Types.Ctx := ⟨c.params.map (·.ty), fun k => lets[k]?⟩
    if !P.keepsNew M ctx (P.held M ctx c.body (lets.length + 1) []) c.body then
      bodies := s!"`{c.name}` keeps an aggregate that is not new in a `let`" :: bodies
  -- What `run_effects_commands` and `run_failed_commands` ask.
  if !Effects.wellUsed ((← commandsOf inp j).map (·.1)) then
    bodies := "a command uses an effect that its `uses` block does not name (Entia.Effects)" :: bodies
  return wrong.map (fun ((f, _), _) => s!"the function `{f.name}` is not well-typed (Entia.Types)")
    ++ bodies.reverse

/-! ### The result as JSON, members in the order of SPEC.md §12.4 -/

/-- A name, as text. -/
def named (s : String) : Data := .text (written s)

/-- The name by which a function is run: `total` for the one of
`total.function.entia` (SPEC.md §12.8). -/
def runName (s : String) : String :=
  if s.front.isUpper then s else String.mk (s.toList.takeWhile (· != '.'))

/-- The result of running a function (SPEC.md §12.8). -/
def functionResult (inp : Input) (i : Nat) : Data :=
  let fns := inp.program.fns
  let name := named (runName (fns.getD i default).name)
  match runFunction fns i with
  | .ok v => .object [("function", name), ("result", .text "ok"), ("value", write inp.aggregates.kinds v)]
  | .error f =>
    .object [("function", name), ("result", .text "failed"),
      ("failure", .object [("name", .text f.name)])]

/-! ### `--audit`: what the proofs say, checked again on this run (SPEC.md §12.7) -/

/-- What is wrong with an aggregate or entity after a step: an invariant that
is false of it, and the same of what it owns. -/
partial def problems (inp : Input) (owner : REntity) (v : Value) (number : Nat) : List String :=
  let d := inp.program.decl owner.name
  let wrong := d.rules.filterMap fun r =>
    match (eval (callFn inp.program.fns (callDepth - 1)) [v] [] r.expr : Except Failure Value) with
    | .ok (.bool true) => none
    -- A run may go too deep or past the range of `Int` here, where the
    -- program never does.
    | .error _ => none
    | _ => some s!"step {number}: invariant {r.name} of {owner.name} is broken"
  wrong ++ owner.lists.flatMap fun (f, e) =>
    (v.toEnt.fields.getD f .none).items.flatMap fun w =>
      problems inp e w number

/-! ### Running a command (SPEC.md §12.1, §12.2, §12.4) -/

/-- What a run of a command keeps beside the host: the number of the
last call of a constructor, an action or a deletion (a step), the trace
entries, the step that failed, and the problems the audit found. -/
structure Record where
  step : Nat := 0
  trace : List Data := []
  failedAt : Option (Nat × String) := none
  problems : List String := []
  deriving Inhabited

/-- `own`, a call of a constructor, an action or a deletion, with the record
kept: the trace and where a run failed. -/
def traced (inp : Input) (rec : IO.Ref Record) (s : AggStmt) (lets : List Value)
    (own : ExceptT Failure IO (List Value)) : ExceptT Failure IO (List Value) := do
  let n ← rec.modifyGet fun r => (r.step + 1, { r with step := r.step + 1 })
  let kinds := inp.aggregates.kinds
  let owners := inp.aggregates.owners
  let (slot, dotted) := match s with
    | .make k (.call f _) => (k, (inp.program.fns.getD f default).name)
    | .act k o x _ =>
      let d := owners.getD o {}
      (k, s!"{d.name}.{(d.actions.getD x {}).name}")
    | .make k _ => (k, "let")
    | _ => (0, "")
  match ← Effects.caught own with
  | .error f =>
    rec.modify fun r => { r with failedAt := some (n, dotted) }
    throwThe Failure f
  | .ok after =>
    let now := after.getD slot .none
    let entry := match now, s with
      -- The identity of the one that is gone (SPEC.md §12.4).
      | .none, .act _ o .. => ("deleted", write kinds
        ((lets.getD slot .none).toEnt.fields.getD (owners.getD o {}).key .none))
      | _, _ => ("aggregate", writeAggregate kinds now)
    rec.modify fun r => { r with
      trace := r.trace ++ [.object [("step", .int n), ("action", named dotted), entry]] }
    return after

/-- `own`, a statement about aggregates or a store, with the record kept: a
step with its trace entry, and whatever the statement, the audit of the
aggregate it leaves: made, changed, given its identity or given to a store. -/
def recorded (inp : Input) (rec : IO.Ref Record) (audit : Bool) (s : AggStmt) (lets : List Value)
    (own : ExceptT Failure IO (List Value)) : ExceptT Failure IO (List Value) := do
  let after ← match s with
    | .make .. | .act .. => traced inp rec s lets own
    | _ => own
  if audit then
    if let .entity name .. := after.getD s.slot .none then
      let found := problems inp (inp.program.decl name).toREntity (after.getD s.slot .none) (← rec.get).step
      rec.modify fun r => { r with problems := r.problems ++ found }
  return after

/-- The result of a run (SPEC.md §12.4), or none when there is nothing to
print: it ended well, holds no aggregate and no trace was asked for. -/
def commandResult (inp : Input) (c : Effects.Command) (trace : Bool) (rec : Record)
    (made : List Value) (outcome : Effects.Outcome) : Option Data :=
  let kinds := inp.aggregates.kinds
  let failure : List (String × Data) := match outcome with
    | .ended => []
    | .failed f =>
      let place := match rec.failedAt with
        | some (n, dotted) => [("step", .int n), ("action", named dotted)]
        | none => []
      -- The value of a declared type it failed with (SPEC.md §7.60.6); a
      -- generic one is named without its types.
      let name := named (String.mk (f.name.toList.takeWhile (· != '<')))
      let held := match f.value with
        | some v => match v, write kinds v with
          | .record _ [], _ => []
          | .record .., fields => [("fields", fields)]
          -- What refines a built-in type has a value, and no fields.
          | _, d => [("value", d)]
        | none =>
          if f.fields.isEmpty then []
          else [("fields", .object (f.fields.map fun (k, v) => (k, write kinds v)))]
      [("failure", .object (place ++ [("name", name)] ++ held))]
    | .broken list =>
      [("failure", .object [("name", .text "BrokenInvariant"),
        ("fields", .object [("broken", .list (list.map fun b =>
          .object [("parameter", .text b.parameter), ("type", named b.typeName),
            ("invariant", .text b.invariant)]))])])]
  let ok := match outcome with | .ended => true | _ => false
  if ok && made.isEmpty && !trace then none
  else some (.object ([("command", .text c.name), ("result", .text (if ok then "ok" else "failed"))] ++
    failure ++ (if trace then [("trace", .list rec.trace)] else []) ++
    [("aggregates", .list (made.map (writeAggregate kinds)))]))

end Run

end Entia.Ref

/-- The store in `db.json` in `folder` (SPEC.md §7.28.5, §7.28.6): the lock is
taken when it is first used, and held to the end of the run. -/
def openFile (folder : System.FilePath) : IO (Except String Entia.Run.Store × Option IO.FS.Handle) := do
  let lock ← try IO.FS.Handle.mk (folder / "db.json.lock") .append
    catch e => return (.error s!"cannot open db.json.lock: {e}", none)
  -- Waits until no other run holds it.
  lock.lock
  let path := folder / "db.json"
  if !(← path.pathExists) then return (.ok {}, some lock)
  let bytes ← try IO.FS.readBinFile path catch e => return (.error s!"cannot read db.json: {e}", some lock)
  let json := match String.fromUTF8? bytes with
    | some text => Entia.Json.parse text
    | none => .error "it is not UTF-8"
  let store := match json with
    | .error e => .error s!"db.json is not JSON: {e}"
    | .ok d => (Entia.Run.Store.ofData d).mapError (s!"db.json: {·}")
  return (store, some lock)

/-- What a run has outside: this process's standard input and output (SPEC.md
§7.26.6) and the stores. `lineStart` says whether the last text written ended a
line. `FileDb` is a file in `folder`, and `MemoryDb` starts empty in each run
and is gone after it (SPEC.md §7.28.6). `caught` is told when a `try` caught a
failure. -/
def ioHost (folder : System.FilePath) (caught : IO Unit) (lineStart firstLine : IO.Ref Bool)
    (kept : IO.Ref (List String)) (run : IO.Ref Entia.Effects.Run)
    (file : IO.Ref (Option (Except String Entia.Run.Store × Option IO.FS.Handle))) :
    Entia.Effects.Host IO where
  write s := do
    let out ← IO.getStdout
    out.putStr (s ++ "\n")
    out.flush
    lineStart.set true
  later s := kept.modify (· ++ [s])
  kept := return (← kept.get).length
  forget n := do
    kept.modify (·.take n)
    caught
  now := run.get
  set := run.set
  outside
    | "FileDb" => do
      if let some (store, _) := ← file.get then return store
      let opened ← openFile folder
      file.set (some opened)
      return opened.1
    | _ => return .ok {}
  commit
    | "FileDb", s => do
      let next := folder / "db.json.next"
      IO.FS.writeFile next (Entia.Json.pretty "" s.toData ++ "\n")
      IO.FS.rename next (folder / "db.json")
    | _, _ => return ()
  finish := do
    let out ← IO.getStdout
    for s in ← kept.get do
      out.putStr (s ++ "\n")
    out.flush
    if !(← kept.get).isEmpty then lineStart.set true
    kept.set []
  ask q := do
    let out ← IO.getStdout
    out.putStr (q ++ " ")
    out.flush
    lineStart.set false
    let line ← (← IO.getStdin).getLine
    if line.isEmpty then return none
    let line := if line.endsWith "\n" then line.dropRight 1 else line
    let line := if line.endsWith "\r" then line.dropRight 1 else line
    let line := if (← firstLine.get) && line.startsWith "\uFEFF" then line.drop 1 else line
    firstLine.set false
    -- What was typed ended the line on the terminal.
    lineStart.set true
    return some line

/-- Runs a command with `ioHost` (SPEC.md §12.1): what it writes
and asks, then its result when there is one to print, indented unless
`compact`. Exit code 0 when it ended, 1 when it failed, 3 when the audit
found a problem. -/
def runEffects (inp : Entia.Ref.Run.Input) (cmds : List Entia.Effects.Command)
    (c : Entia.Effects.Command) (folder : String) (args : List String) (trace compact : Bool)
    (audit : Bool) : IO UInt32 := do
  if let some p := c.params.find? (·.base.isNone) then
    IO.eprintln s!"entia-ref: `{c.name}` takes `{p.name}`, which no argument from outside can give; it runs when another command calls it"
    return 2
  if args.length != c.params.length then
    IO.eprintln s!"entia-ref: `{c.name}` takes {c.params.length} argument(s), found {args.length}"
    return 2
  let lineStart ← IO.mkRef true
  let firstLine ← IO.mkRef true
  let kept ← IO.mkRef ([] : List String)
  let record ← IO.mkRef ({} : Entia.Ref.Run.Record)
  let host := ioHost folder (record.modify ({ · with failedAt := none })) lineStart firstLine kept
    (← IO.mkRef {}) (← IO.mkRef none)
  let (outcome, made) ← Entia.Effects.runResult host inp.program.fns
    (Entia.Effects.aggRun host inp.program.fns inp.aggregates
      (Entia.Ref.Run.recorded inp record audit)) cmds c args
  let done ← record.get
  -- What no step left, such as one made in a list (SPEC.md §12.4.1).
  let ends := if audit then made.flatMap fun v =>
      Entia.Ref.Run.problems inp (inp.program.decl v.toEnt.name).toREntity v done.step
    else []
  let problems := (done.problems ++ ends).eraseDups
  if !problems.isEmpty then
    for problem in problems do
      IO.eprintln s!"entia-ref: audit of {c.name}: {problem}"
    return 3
  if let .failed f := outcome then
    if f.name == Entia.Run.unchecked.name then
      IO.eprintln s!"entia-ref: {c.name}: what is proved of this run cannot be worked out within the limits of the machine"
      return 2
  let failed := match outcome with
    | .ended => false
    | _ => true
  match Entia.Ref.Run.commandResult inp c trace done made outcome with
  | none => return 0
  | some json =>
    let out ← IO.getStdout
    if !(← lineStart.get) then out.putStr "\n"
    out.putStrLn (if compact then json.compact else Entia.Json.pretty "" json)
    out.flush
    return if failed then 1 else 0

def runMain (args : List String) (audit : Bool) : IO UInt32 := do
  let usage := "usage: entia-ref [--audit] run <command> [--trace] [--compact] [--folder <folder>] [--arguments <argument>...]   (the run form on stdin)"
  if args.isEmpty then
    IO.eprintln usage
    return (2 : UInt32)
  -- The run form is the first line of standard input; for a command,
  -- what follows is what the command reads (SPEC.md §12.7).
  let stdin ← IO.getStdin
  let first ← stdin.getLine
  let name := args.headD ""
  let flags := args.drop 1
  let before := flags.takeWhile (· != "--arguments")
  let arguments := match flags.dropWhile (· != "--arguments") with
    | _ :: rest => some rest
    | [] => none
  -- Where the program is: `FileDb` keeps its file there.
  let folder := match before.dropWhile (· != "--folder") with
    | _ :: folder :: _ => folder
    | _ => "."
  let given := before.takeWhile (· != "--folder") ++ (before.dropWhile (· != "--folder")).drop 2
  if given.any (fun f => f != "--trace" && f != "--compact") then
    IO.eprintln usage
    return (2 : UInt32)
  let trace := before.contains "--trace"
  let compact := before.contains "--compact"
  -- A run form on several lines: no command reads after it.
  let parsed ← match Json.parse first with
    | .ok j => pure (Except.ok j)
    | .error _ => do pure (Json.parse (first ++ (← stdin.readToEnd)))
  let read := parsed >>= fun j => do
    let inp ← Entia.Ref.Run.input j
    return (j, inp, (← Entia.Ref.Run.commandsOf inp j).map (·.1))
  match read with
  | .error msg =>
    IO.eprintln s!"entia-ref: {msg}"
    return (2 : UInt32)
  | .ok (j, inp, commands) =>
    if audit then
      let problems := match Entia.Ref.Run.typeProblems inp j with
        | .ok problems => problems
        | .error e => [e]
      if !problems.isEmpty then
        for problem in problems do
          IO.eprintln s!"entia-ref: audit: {problem}"
        return (3 : UInt32)
    if let some c := commands.find? (·.name == name) then
      return ← runEffects inp commands c folder (arguments.getD []) trace compact audit
    if arguments.isSome then
      IO.eprintln s!"entia-ref: `{name}` is a function; it takes no arguments"
      return (2 : UInt32)
    match inp.program.fns.findIdx? (·.name == name) with
    | some i =>
      IO.println (Entia.Ref.Run.functionResult inp i).compact
      return (0 : UInt32)
    | none =>
      IO.eprintln s!"entia-ref: no command or function `{name}`"
      return (2 : UInt32)

def main (args : List String) : IO UInt32 := do
  if let "run" :: rest := args then return ← runMain rest false
  if let "--audit" :: "run" :: rest := args then return ← runMain rest true
  -- Without arguments: how it is used.
  runMain [] false
