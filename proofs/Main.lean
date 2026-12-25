import Lean.Data.Json
import Entia
import Entia.RunForm

/-!
# `entia-ref`: the Lean reference as a program

Without arguments it is a model checker (SPEC.md §11): it reads a program's
run form as JSON on stdin, as `entia core` prints it, and prints what
`Entia.States.Program.verdicts` says of it.
`entia --model-checker <this program> check <dir>` compares that with what
the checker in the compiler says; that is how the conformance suite runs
both. `entia-ref run` is an executor (§12). JSON decoding and encoding here
are not verified; the checker and the executor are.
-/

open Lean Entia.Core

namespace Entia.Ref

/-- An aggregate without an identity (SPEC.md §7.34) as a type of its own,
with an option in the field of its identity. The run form writes one as the
aggregate with `none` there (`draftsApart`). -/
def draftName (n : Core.Name) : Core.Name := s!"Unidentified<{n}>"

partial def ty (j : Json) : Except String Ty :=
  match j with
  | .str "bool" => pure .bool
  | .str "int" => pure .int
  | .str "decimal" => pure .decimal
  | .str "string" => pure .string
  | .str "date" => pure .date
  | .str "instant" => pure .instant
  | _ =>
    (do return .list (← ty (← field j "list"))) <|>
    (do return .option (← ty (← field j "option"))) <|>
    (do return .valueRef (← str (← field j "valueRef"))) <|>
    (do return .entityRef (← str (← field j "entityRef"))) <|>
    -- An aggregate is an entity that nothing owns.
    (do return .entityRef (← str (← field j "aggregate"))) <|>
    (do return .entityRef (draftName (← str (← field j "unidentified")))) <|>
    (do return .choice (← str (← field j "choice"))) <|>
    throw s!"not a Core type: {j.compress}"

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

/-- A declaration with fields and dimensions, as the printer needs it. -/
structure Shape where
  name : Core.Name := ""
  fields : List Core.Field := []
  dims : List Dimension := []
  key : Nat := 0
  deriving Inhabited

/-- Everything of the run form. -/
structure Input where
  values : List Shape
  /-- The aggregates and entities, in the order of `program.decls`. -/
  shapes : List Shape
  /-- Per choice: its name and the types of its cases (SPEC.md §7.29.6). -/
  choices : List (Core.Name × List Ty)
  names : Names
  program : Entia.States.Program

def shape (j : Json) : Except String Shape := do
  let opt := fun (k : String) => (field j k).toOption
  return { name := ← str (← field j "name"), fields := ← fields (← field j "fields"),
           dims := ← ((opt "dims").map dimensions).getD (pure []),
           key := ← ((opt "key").map nat).getD (pure 0) }

def paramTypes (j : Json) : Except String (List Ty) := do
  return (← fields (← field j "params")).map (·.ty)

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

/-- The names of `given` whose types have no entity in them: those that do
are taken out until none is left. -/
partial def closedNames (given : List (Core.Name × List Ty)) : List Core.Name :=
  let M : Entia.States.Making := { owned := fun _ => [], dataNames := given.map (·.1) }
  let kept := given.filter fun (_, ts) => ts.all M.data
  if kept.length == given.length then M.dataNames else closedNames kept

def letTypes (f : Json) : Except String (List Ty) := do
  (← arr (← field f "letTypes")).mapM ty

def input (j : Json) : Except String Input := do
  let values ← (← arr (← field j "values")).mapM shape
  let aggregates ← (← arr (← field j "aggregates")).mapM shape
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
    fields := a.fields.zipIdx.map fun (f, k) => if k == a.key then { f with ty := .option f.ty } else f }
  let all := all ++ drafts
  let env : Entia.Types.Env :=
    { fields := fun n => (values.find? (·.name == n)).map (·.fields.map (·.ty))
      cases := fun n => (choices.find? (·.1 == n)).map (·.2), sigs
      entities := fun n => (all.find? (·.name == n)).map (·.fields.map (·.ty))
      states := fun n => ((all.find? (·.name == n)).map
        (·.dims.map (·.states.map (·.fields.map (·.ty))))).getD [] }
  let decls ← ((bodies.zip raw).zip entities).mapM fun ((b, o, xs), entity) => do
    let creates := (← nats (← field b "creates")) ++ (← nats (← field b "drafts"))
    let deletions := (← arr (← field b "deletions")).length
    let rules ← (← arr (← field b "invariants")).mapM fun i => do
      return ({ name := ← str (← field i "name"), expr := ← exprIn names noHook (← field i "expr"),
                data := ← (← field i "data").getBool? } : Entia.States.Rule)
    let actions ← xs.zipIdx.mapM fun (x, k) => do
      let f ← functionIn names noHook x
      return ({ name := f.name, body := f.body, delete := k + deletions ≥ xs.length,
                lets := ← letTypes x } : BodyAction)
    return { entity with
      aggregate := aggregates.any (·.name == o), creates, draft := draftName o, actions
      actionTys := ← xs.mapM paramTypes, rules }
  let dataNames := closedNames ((values.map fun v => (v.name, v.fields.map (·.ty))) ++ choices)
  let decls := decls ++ (decls.filter (·.aggregate)).map fun d =>
    { name := d.draft, key := d.key, lists := d.lists, creates := d.creates }
  return { values, choices, names, program := { env, fns, lets, dataNames, decls }
           shapes := decls.map fun d => (all.find? (·.name == d.name)).getD {} }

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
                | .error _ => pure none), rules } : Effects.Param)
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
  let raw ← optArr j "functions"
  let env := inp.program.env
  let fns := inp.program.fns
  let wrong := ((fns.zip env.sigs).zip inp.program.lets).filter fun ((f, sig), lts) =>
    !Entia.Types.checkFunction env sig lts f
  -- The state checker reads `all` / `any` of `standard` as quantifiers
  -- (SPEC.md §7.7); `Entia.States.quantOf_sound` proves that right for every
  -- instance whose body has the shape checked here.
  let shapes := (raw.zip fns).filterMap fun (j, f) =>
    match (field j "standard" >>= str : Except String String) with
    | .ok "collections/all.function.List.function.entia" =>
      if Entia.Run.isAllBody f.body then none
      else some s!"the function `{f.name}` is not standard's `all` as Entia.Run.allBody (Quantifiers.lean)"
    | .ok "collections/any.function.List.function.entia" =>
      if Entia.Run.isAnyBody f.body then none
      else some s!"the function `{f.name}` is not standard's `any` as Entia.Run.anyBody (Quantifiers.lean)"
    | _ => none
  -- The actions and deletions are functions too.
  let mut bodies := []
  for (b, d) in (← optArr j "bodies").zip inp.program.decls do
    for (f, a) in ((← arr (← field b "actions")) ++ (← arr (← field b "deletions"))).zip d.actions do
      let sig := (← paramTypes f, ← ty (← field f "result"))
      if !Entia.Types.checkFunction env sig a.lets ⟨a.name, a.body⟩ then
        bodies := s!"`{d.name}.{a.name}` is not well-typed (Entia.Types)" :: bodies
  -- What a command keeps in a `let` is new (`Program.made_outside`).
  let P := inp.program
  let M := P.making
  for (c, lets) in ← commandsOf inp j do
    let ctx : Entia.Types.Ctx := ⟨c.params.map (·.ty), fun k => lets[k]?⟩
    if !P.keepsNew M ctx (P.held M ctx c.body (lets.length + 1) []) c.body then
      bodies := s!"`{c.name}` keeps an aggregate that is not new in a `let`" :: bodies
  return wrong.map (fun ((f, _), _) => s!"the function `{f.name}` is not well-typed (Entia.Types)")
    ++ shapes ++ bodies.reverse

/-! ### The result as JSON, members in the order of SPEC.md §12.4 -/

def object (members : List (String × String)) : String :=
  "{" ++ ",".intercalate (members.map fun (k, v) => (Json.str k).compress ++ ":" ++ v) ++ "}"

def array (items : List String) : String := "[" ++ ",".intercalate items ++ "]"

def text (s : String) : String := (Json.str s).compress

/-- A name as the source has it: one of the program that a library has too ends
in a mark in the run form (SPEC.md §11.2.1). -/
def written (s : String) : String := String.mk (s.toList.filter (· != '\uE000'))

/-- A name, as text. -/
def named (s : String) : String := text (written s)

/-- The name by which a function is run: `total` for the one of
`total.function.entia` (SPEC.md §12.8). -/
def runName (s : String) : String :=
  if s.front.isUpper then s else String.mk (s.toList.takeWhile (· != '.'))

mutual
partial def value (inp : Input) : Value → String
  | .bool b => if b then "true" else "false"
  | .int n => toString n
  | .text s => text s
  | .dec s => text s
  | .none => "null"
  | .some v => value inp v
  | .list items => array (items.map (value inp))
  | .record name fs => object (held inp name fs)
  | .entity name fs ds =>
    match inp.shapes.find? (·.name == name) with
    | some e => object (members inp e fs ds)
    | none => "null"
  | .case name _ v =>
    -- A state is written as an aggregate writes the one it is in (SPEC §7.1.3).
    match name.splitOn ".", v with
    | [owner, state], .record of fs =>
      -- What is kept as a function has the name of one in front.
      if owner.front.isUpper && state.front.isUpper then
        object (("state", text state) :: held inp of fs)
      else object [(written name, value inp v)]
    | _, _ => object [(written name, value inp v)]

/-- The fields of a value. -/
partial def held (inp : Input) (name : Core.Name) (fs : List Value) : List (String × String) :=
  match inp.values.find? (·.name == name) with
  | some v => (v.fields.zip fs).map fun (f, x) => (f.name, value inp x)
  | none => []

partial def members (inp : Input) (sh : Shape) (fs : List Value) (ds : List DimVal) :
    List (String × String) :=
  (sh.fields.zip fs).map (fun (f, x) => (f.name, value inp x)) ++
  (sh.dims.zip ds).map fun (d, (state, held)) =>
    let st := d.states.getD state { name := "" }
    (d.name, object (("state", text st.name) ::
      (st.fields.zip held).map fun (f, x) => (f.name, value inp x)))
end

def aggregateJson (inp : Input) (a : Nat) (v : AggVal) : String :=
  let sh := inp.shapes.getD a {}
  object ([("aggregate", named sh.name)] ++ members inp sh v.fields v.dims)

/-- The result of running a function (SPEC.md §12.8). -/
def functionResult (inp : Input) (i : Nat) : String :=
  let fns := inp.program.fns
  let name := named (runName (fns.getD i default).name)
  match runFunction fns i with
  | .ok v => object [("function", name), ("result", text "ok"), ("value", value inp v)]
  | .error f =>
    object [("function", name), ("result", text "failed"),
      ("failure", object [("name", text f.name)])]

/-! ### `--audit`: what the proofs say, checked again on this run (SPEC.md §12.7) -/

/-- What is wrong with the aggregate or entity `d` in the aggregate `agg`, at the
end of `path`: an invariant that is false of it, a state the checker says it
is never in, and the same of what it owns. -/
partial def problems (inp : Input) (verdicts : List Entia.States.Verdict) (agg : Core.Name)
    (path : List Nat) (owner : REntity) (v : Value) (number : Nat) : List String :=
  let d := inp.program.decl owner.name
  let states := tagsOf v.toEnt.dims
  let wrong := d.rules.filterMap fun r =>
    match eval (callFn inp.program.fns (callDepth - 1)) [v] [] r.expr with
    | .ok (.bool true) => none
    -- A run may go too deep or past the range of `Int` here, where the
    -- program never does.
    | .error _ => none
    | _ => some s!"step {number}: invariant {r.name} of {owner.name} is broken"
  let reached := match verdicts.find? fun x => x.name == agg && x.path == path with
    | some x => if x.states.contains states then []
      else [s!"step {number}: {agg} has {owner.name} in the states {states}, which the checker never found"]
    | none => [s!"step {number}: no verdict on {owner.name} in {agg}"]
  wrong ++ reached ++ owner.lists.flatMap fun (f, e) =>
    (v.toEnt.fields.getD f .none).items.flatMap fun w =>
      problems inp verdicts agg (path ++ [f]) e w number

/-- The verdicts the audit compares a run with. -/
def audited (inp : Input) : Except String (List Entia.States.Verdict) := do
  let some verdicts := inp.program.verdicts | throw "the state checker cannot follow an action"
  for v in verdicts do
    for (name, holds) in v.invariants do
      if !holds then throw s!"the state checker rejects invariant {name} in {v.name}"
  return verdicts

/-! ### Running a command (SPEC.md §12.1, §12.2, §12.4) -/

/-- What a run of a command keeps beside the console: the number of the
last call of a constructor, an action or a deletion (a step), the trace
entries, the step that failed, and the problems the audit found. -/
structure Record where
  step : Nat := 0
  trace : List String := []
  failedAt : Option (Nat × String) := none
  problems : List String := []
  deriving Inhabited

/-- The statements about aggregates and entities of a run, with the
record kept (the trace, where a run failed and the audit's problems); the
result's aggregates are `Effects.runResult`'s. -/
def aggIO (inp : Input) (rec : IO.Ref Record) (audit : Option (List Entia.States.Verdict))
    (s : AggStmt) (params lets : List Value) : ExceptT Failure IO (List Value) := do
  if let .drop _ := s then return lets
  let n ← rec.modifyGet fun r => (r.step + 1, { r with step := r.step + 1 })
  let program : AggProgram := inp.program.decls.map (·.toOwner)
  let dotted := match s with
    | .make _ (.call f _) => (inp.program.fns.getD f default).name
    | .make .. | .drop _ => "let"
    | .act _ o k _ =>
      let d := program.getD o {}
      s!"{d.name}.{(d.actions.getD k {}).name}"
  match aggStep (callFn inp.program.fns (callDepth - 1)) program s params lets with
  | .error f =>
    rec.modify fun r => { r with failedAt := some (n, dotted) }
    throwThe Failure f
  | .ok after =>
    let now := after.getD s.slot .none
    let entry := match now, s with
      | .entity name _ _, _ => match program.findIdx? (·.name == name), now.toAgg with
        | some o, some v => ("aggregate", aggregateJson inp o v)
        | _, _ => ("aggregate", "null")
      -- The identity of the one that is gone (SPEC.md §12.4).
      | _, .act _ o .. => ("deleted", value inp
        ((lets.getD s.slot .none).toEnt.fields.getD (program.getD o {}).key .none))
      | _, _ => ("aggregate", "null")
    let found := match audit, now with
      | some verdicts, .entity name _ _ =>
        problems inp verdicts name [] (inp.program.decl name).toREntity now n
      | _, _ => []
    rec.modify fun r => { r with
      trace := r.trace ++ [object [("step", toString n), ("action", named dotted), entry]],
      problems := r.problems ++ found }
    return after

/-- Indents compact JSON, keeping the order of its members, as `entia run`
prints a result without `--compact`. -/
def pretty (json : String) : String := Id.run do
  let mut out := ""
  let mut depth := 0
  let mut inString := false
  let mut escaped := false
  let mut chars := json.toList
  let newline (out : String) (depth : Nat) : String :=
    out ++ "\n" ++ String.mk (List.replicate (2 * depth) ' ')
  while true do
    match chars with
    | [] => break
    | c :: rest =>
      chars := rest
      if inString then
        out := out.push c
        if escaped then escaped := false
        else if c == '\\' then escaped := true
        else if c == '"' then inString := false
        continue
      if c == '"' then
        inString := true
        out := out.push c
      else if c == '{' || c == '[' then
        out := out.push c
        let close := if c == '{' then '}' else ']'
        match chars with
        | d :: more =>
          if d == close then
            out := out.push close
            chars := more
          else
            depth := depth + 1
            out := newline out depth
        | [] =>
          depth := depth + 1
          out := newline out depth
      else if c == '}' || c == ']' then
        depth := depth - 1
        out := (newline out depth).push c
      else if c == ',' then out := newline (out.push c) depth
      else if c == ':' then out := out ++ ": "
      else out := out.push c
  return out

/-- The result of a run (SPEC.md §12.4), or none when there is nothing to
print: it ended well, holds no aggregate and no trace was asked for. -/
def commandResult (inp : Input) (c : Effects.Command) (trace : Bool) (rec : Record)
    (made : List (Nat × AggVal)) : Effects.Outcome → Option String
  | outcome =>
    let failure : List (String × String) := match outcome with
      | .ended => []
      | .failed f =>
        let place := match rec.failedAt with
          | some (n, dotted) => [("step", toString n), ("action", named dotted)]
          | none => []
        -- The value of a declared type it failed with (SPEC.md §7.60.6); a
        -- generic one is named without its types.
        let fields : List (Core.Name × Value) := match f.value with
          | some (.record name fs) => match inp.values.find? (·.name == name) with
            | some v => (v.fields.map (·.name)).zip fs
            | none => []
          | _ => f.fields
        [("failure", object (place ++
          [("name", named (String.mk (f.name.toList.takeWhile (· != '<'))))] ++
          (match f.value with
          -- What refines a built-in type has a value, and no fields.
          | some (.record _ _) | none =>
            if fields.isEmpty then []
            else [("fields", object (fields.map fun (k, v) => (k, value inp v)))]
          | some v => [("value", value inp v)])))]
      | .broken list =>
        [("failure", object [("name", text "BrokenInvariant"),
          ("fields", object [("broken", array (list.map fun b =>
            object [("parameter", text b.parameter), ("type", named b.typeName),
              ("invariant", text b.invariant)]))])])]
    let ok := match outcome with | .ended => true | _ => false
    let aggregates := made.map fun (a, x) => aggregateJson inp a x
    if ok && aggregates.isEmpty && !trace then none
    else some (object ([("command", text c.name), ("result", text (if ok then "ok" else "failed"))] ++
      failure ++ (if trace then [("trace", array rec.trace)] else []) ++
      [("aggregates", array aggregates)]))

end Run

end Entia.Ref

/-- The console host (SPEC.md §7.26.6) on this process's standard input
and output: `lineStart` says whether the last text written ended a line. -/
def ioConsole (lineStart firstLine : IO.Ref Bool) (kept : IO.Ref (List String)) :
    Entia.Effects.Console IO where
  write s := do
    let out ← IO.getStdout
    out.putStr (s ++ "\n")
    out.flush
    lineStart.set true
  later s := kept.modify (· ++ [s])
  kept := return (← kept.get).length
  forget n := kept.modify (·.take n)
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

/-- Runs a command with the console host (SPEC.md §12.1): what it writes
and asks, then its result when there is one to print, indented unless
`compact`. Exit code 0 when it ended, 1 when it failed, 3 when the audit
found a problem. -/
def runEffects (inp : Entia.Ref.Run.Input) (cmds : List Entia.Effects.Command)
    (c : Entia.Effects.Command) (args : List String) (trace compact : Bool)
    (audit : Option (List Entia.States.Verdict)) : IO UInt32 := do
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
  let (outcome, made) ← Entia.Effects.runResult (ioConsole lineStart firstLine kept)
    inp.program.fns (inp.program.decls.map (·.toOwner))
    (fun _ s ps ls => Entia.Ref.Run.aggIO inp record audit s ps ls) cmds c args
  let done ← record.get
  if !done.problems.isEmpty then
    for problem in done.problems do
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
    out.putStrLn (if compact then json else Entia.Ref.Run.pretty json)
    out.flush
    return if failed then 1 else 0

def runMain (args : List String) (audit : Bool) : IO UInt32 := do
  -- The run form is the first line of standard input; for a command,
  -- what follows is what the command reads (SPEC.md §12.7).
  let stdin ← IO.getStdin
  let first ← stdin.getLine
  let usage := "usage: entia-ref [--audit] run <command> [--trace] [--compact] [--arguments <argument>...]   (the run form on stdin)"
  if args.isEmpty then
    IO.eprintln usage
    return (2 : UInt32)
  let name := args.headD ""
  let flags := args.drop 1
  let before := flags.takeWhile (· != "--arguments")
  let arguments := match flags.dropWhile (· != "--arguments") with
    | _ :: rest => some rest
    | [] => none
  if before.any (fun f => f != "--trace" && f != "--compact") then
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
    let checked : Except (List String) (Option (List Entia.States.Verdict)) :=
      if !audit then .ok none else
      match Entia.Ref.Run.typeProblems inp j, Entia.Ref.Run.audited inp with
      | .ok [], .ok verdicts => .ok (some verdicts)
      | .ok problems, .error e => .error (problems ++ [e])
      | .ok problems, .ok _ => .error problems
      | .error e, _ => .error [e]
    let verdicts ← match checked with
      | .ok verdicts => pure verdicts
      | .error problems =>
        for problem in problems do
          IO.eprintln s!"entia-ref: audit: {problem}"
        return (3 : UInt32)
    if let some c := commands.find? (·.name == name) then
      return ← runEffects inp commands c (arguments.getD []) trace compact verdicts
    if arguments.isSome then
      IO.eprintln s!"entia-ref: `{name}` is a function; it takes no arguments"
      return (2 : UInt32)
    match inp.program.fns.findIdx? (·.name == name) with
    | some i =>
      IO.println (Entia.Ref.Run.functionResult inp i)
      return (0 : UInt32)
    | none =>
      IO.eprintln s!"entia-ref: no command or function `{name}`"
      return (2 : UInt32)

/-- Lexicographic order on tuples of states. -/
def lexLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && lexLe as bs)

open Entia.Ref.Run in
/-- A verdict as JSON (SPEC.md §11), its sets in order. -/
def verdictJson (inp : Input) (v : Entia.States.Verdict) : String :=
  -- The names of the fields that are the owned lists on the way.
  let names := (v.path.foldl (fun (d, names) f =>
    let sh := (inp.shapes.find? (·.name == d.name)).getD {}
    (((d.lists.lookup f).getD {} : Entia.Run.REntity), names ++ [(sh.fields.getD f ⟨"", .bool⟩).name]))
    ((inp.program.decl v.name).toREntity, [v.name])).2
  let tuples := fun (ts : List (List Nat)) =>
    array ((ts.mergeSort lexLe).map fun t => array (t.map toString))
  object [("path", array (names.map text)), ("states", tuples v.states),
    ("entities", array (v.entities.map tuples)),
    ("invariants", array (v.invariants.map fun (n, holds) => array [text n, toString holds])),
    ("live", array ((v.live.mergeSort (fun a b => decide (a ≤ b))).map text))]

def main (args : List String) : IO UInt32 := do
  if let "run" :: rest := args then return ← runMain rest false
  if let "--audit" :: "run" :: rest := args then return ← runMain rest true
  let input ← (← IO.getStdin).readToEnd
  match Json.parse input >>= Entia.Ref.Run.input with
  | .error msg =>
    IO.eprintln s!"entia-ref: {msg}"
    return (2 : UInt32)
  | .ok inp =>
    match inp.program.verdicts with
    | none =>
      IO.eprintln "entia-ref: the state checker cannot follow an action"
      return (2 : UInt32)
    | some verdicts =>
      IO.println (Entia.Ref.Run.array (verdicts.map (verdictJson inp)))
      return (0 : UInt32)
