import Tazuna.Cli.LineOf

/-! The values of line fields rendered from the engine's types: faults and halts, targets and input kinds,
assumptions, bounds and scope, trace errors and explored values. A field's key and shape are `LineField.spec`'s; an
emitter adds its scalar fields (names, counts) inline, and `printLine` checks the whole line against its kind. -/

namespace Tazuna

open Trace (Wire)

def nameSet (ns : List String) : List String := (ns.mergeSort (· ≤ ·)).eraseDups

def Ir.InvariantRule.set (bs : List Ir.InvariantRule) : List Ir.InvariantRule :=
  let le (a b : Ir.InvariantRule) : Bool := match a.machine, b.machine with
    | none, some _ => true
    | some _, none => false
    | none, none => a.rule ≤ b.rule
    | some m, some m' => m < m' || (m == m' && a.rule ≤ b.rule)
  (bs.mergeSort le).eraseDups

def Ir.InvariantRule.json (b : Ir.InvariantRule) : Wire :=
  LineField.object ((b.machine.map ((.machine, Wire.str ·))).toList ++ [(.rule, Wire.str b.rule)])

/-- Rules by name, each once and in byte order, as objects as an invariant's are. -/
def rulesJson (ns : List String) : Wire := Wire.arr ((nameSet ns).map fun r => LineField.object [(.rule, Wire.str r)])

def Ir.Inadmissible.fields (w : Ir.Inadmissible) : LineFields :=
  (.cause, Wire.str w.tag.name) :: match w with
    | .callers => []
    | .rules rs => [(.rules, rulesJson rs)]

def Ir.NotEnabled.fields (w : Ir.NotEnabled) : LineFields :=
  (.cause, Wire.str w.tag.name) :: match w with
    | .answerBreaks | .unmatched | .clockBackwards | .timerNotDue | .timerLate => []

def Ir.Unaccepted.fields : Ir.Unaccepted → LineFields
  | .inadmissible w => w.fields
  | w => [(.cause, Wire.str w.tag.name)]

def Ir.Fault.fields : Ir.Fault → LineFields
  | .invariant bs => [(.rules, Wire.arr ((Ir.InvariantRule.set bs).map (·.json)))]
  | .ensures c rs => [(.command, Wire.str c), (.rules, rulesJson rs)]
  | .cascadeLimit => []
  | .invalidEffect n w => (.request, Wire.str n) :: w.fields

def Ir.Halt.json (h : Ir.Halt) : Wire :=
  LineField.object ((.tag, Wire.str h.tag.name) :: match h with
    | .answered _ | .rejected _ => []
    | .invalid w => w.fields
    | .refused w => w.fields
    | .fault f => (.fault, Wire.str f.kind.name) :: f.fields)

def Ir.Outcome.json : Ir.Outcome → Wire
  | .accepted => LineField.object [(.tag, Wire.str Ir.Outcome.Tag.accepted.name)]
  | .halted h => h.json

end Tazuna

namespace Tazuna.Cli

open Trace (Wire)
open Tazuna.Ir Tazuna.Trace Tazuna.Explore

def Assumed.json (a : Assumed) : Wire :=
  let about : LineFields := match a with
    | .run _ | .inputsOneAtATime | .timeOnClockLines | .stateDurable => []
    | .timerLate m ms => [(.machine, .str m), (.lateBy, Wire.num ms)]
    | .timerUnbounded m => [(.machine, .str m)]
    | .invariantTaken m r => (m.map ((.machine, Wire.str ·))).toList ++ [(.rule, .str r)]
  LineField.object ([(.tag, .str a.tagName)] ++ about ++ [(.checkedBy, .str a.checkedBy.ctorName)])

def assumesField (as : List Assumed) : LineField × Wire :=
  let _ : ∀ {α β : Type} [Ord α] [Ord β], Ord (α × β) := lexOrd
  let le (a b : Assumed) : Bool := compare a.key b.key != .gt
  (.assumes, Wire.arr (((as.mergeSort le).map Assumed.json).eraseDups))

def writtenFields {r : Ty} (b : BoundsV r) : LineFields :=
  [(.bounds, LineField.object [(.atMost, Wire.num b.atMostNat), (.except, Wire.arr (b.except.map fun c =>
    LineField.object [(match c.of with
      | .instances m _ _ => (.machine, Wire.str m)
      | col => (.field, Wire.arr (col.reads.toList.map Wire.str))), (.atMost, Wire.num c.atMostNat)]))])]

structure RunModel where
  name : String
  model : ModelV

def RunModel.field (m : RunModel) (values : LineFields) : LineField × Wire :=
  (.scope, LineField.object ((.model, Wire.str m.name) :: values))

def RunModel.undecided (m : RunModel) (k : Kind) (fields : LineFields) : LineFields :=
  if limitScoped.any (·.name == k.name) then fields ++ [m.field [(.resourceLimit, Wire.num m.model.resourceLimit)]]
  else fields

def variantField : Option String → LineFields
  | some k => [(.variant, .str k)]
  | none => []

def _root_.Tazuna.Ir.FaultTarget.json (g : FaultTarget) : Wire :=
  LineField.object ((.tag, .str g.tag.name) :: match g with
    | .invariant m r => (m.map ((.machine, Wire.str ·))).toList ++ [(.rule, .str r)]
    | .ensures c r => [(.command, .str c), (.rule, .str r)]
    | .cascade => []
    | .effect c => [(.request, .str c)])

def _root_.Tazuna.Ir.BehaviorTarget.json (g : BehaviorTarget) : Wire :=
  LineField.object ((.tag, .str g.tag.name) :: match g with
    | .accepted c => [(.command, .str c)]
    | .rejected c k => (.command, .str c) :: variantField k
    | .invalidCaller q => [(.request, .str q)]
    | .invalid q r => [(.request, .str q), (.rule, .str r)]
    | .answered q => [(.query, .str q)]
    | .event k => variantField k
    | .request x n => [(.external, .str x), (.name, .str n)])

def _root_.Tazuna.Ir.InputKind.json (k : InputKind) : Wire :=
  LineField.object ((.tag, .str k.tag.name) :: match k with
    | .command n v | .query n v => (.name, .str n) :: variantField v
    | .answer x n v => [(.external, .str x), (.name, .str n)] ++ variantField v
    | .event o n v => [(.source, .str o), (.name, .str n)] ++ variantField v
    | .clock m => (m.map ((.machine, Wire.str ·))).toList)

def InputStep.json : InputStep → Wire
  | .command n => LineField.object [(.tag, .str InputStep.Tag.command.name), (.name, .str n)]
  | .answer x n r p d => LineField.object ([(.tag, .str InputStep.Tag.answer.name), (.external, .str x), (.name, .str n),
    (.requester, .str r), (.payload, .str p)] ++ (d.map ((.digest, Wire.str ·))).toList)
  | .event o n => LineField.object [(.tag, .str InputStep.Tag.event.name), (.source, .str o), (.name, .str n)]
  | .clock m => LineField.object ([(.tag, .str InputStep.Tag.clock.name)] ++ (m.map ((.machine, Wire.str ·))).toList)

def Target.json : Target → Wire
  | .fault g => g.json
  | .response n => LineField.object [(.tag, .str Target.Tag.response.name), (.response, .str n)]
  | .behavior g => g.json
  | .pair a b => LineField.object [(.tag, .str Target.Tag.pair.name), (.firstInput, a.json), (.secondInput, b.json)]

/-- The target as a line names it: a response with its `within`, read off the service's response of its name, which
every response target has (`serviceItems` makes one per response). -/
def targetField (v : ServiceV) (t : Target) : Except String (LineField × Wire) :=
  match t with
  | .response n => match v.responses.find? (·.name == n) with
    | some r => .ok (.target,
      LineField.object [(.tag, .str Target.Tag.response.name), (.response, .str n), (.within, Wire.num r.within)])
    | none => .error s!"service {v.name} has no response {n}, which a target names"
  | .fault _ | .behavior _ | .pair .. => .ok (.target, t.json)

/-- A target-level line's target and its key, which `--only` keeps the line by. -/
def targetFields (v : ServiceV) (t : Target) : Except String LineFields :=
  return [← targetField v t, (.only, Wire.str (targetKey v.name t))]

def _root_.Tazuna.Trace.Unread.fields (u : Unread) : LineFields :=
  (.cause, Wire.str u.tag.name) :: match u with
    | .unlisted what name => [(.what, Wire.str what.ctorName), (.handle, Wire.str name)]
    | .notType part name => [(.part, Wire.str part.ctorName), (.handle, Wire.str name)]
    | .wideString str => [(.string, Wire.str str)]
    | .unshownId name => [(.fresh, Wire.str name)]
    | .time t now => [(.time, Wire.num t), (.now, Wire.num now)]
    | .outLine => []

def _root_.Tazuna.Trace.BadStep.fields : BadStep → LineFields
  | .refused w => w.fields
  | w => (.cause, Wire.str w.tag.name) :: match w with
    | .unlisted what name | .otherType what name => [(.what, Wire.str what.ctorName), (.handle, Wire.str name)]
    | .pendingMatches name n => [(.handle, Wire.str name), (.count, Wire.num n)]
    | .negativeWait ms => [(.ms, Wire.num ms)]
    | .refused _ | .unshownId => []

def TraceFileError.fields : TraceFileError → LineFields
  | .notTraceLine e => (.cause, Wire.str e.tag.name) :: match e with
    | .notObject => []
    | .missingKey k | .extraKey k => [(.key, Wire.str k)]
    | .keyType k t => [(.key, Wire.str k), (.jsonType, Wire.str t)]
    | .unknownTag k v => [(.key, Wire.str k), (.held, Wire.str v)]
  | e => (.cause, Wire.str e.tag.name) :: match e with
    | .otherFormat k => [(.format, Wire.num k), (.reads, Wire.num formatVersion)]
    | .unknownService name => [(.service, Wire.str name)]
    | .notJson m => [(.message, Wire.str m)]
    | .empty | .noHeader | .headerOnly | .notTraceLine _ => []

def fieldPath (path : String) : Wire := Wire.arr ((path.splitOn ".").map Wire.str)

def sourcesJson {α : Type} (wire : α → Wire) (path ty : String) (s : Sources α) : Wire :=
  LineField.object [(.field, fieldPath path), (.type, Wire.str ty),
    (.boundaries, Wire.arr (s.boundaries.map wire)),
    (.modelValues, Wire.arr (s.model.map wire))]

def _root_.Tazuna.Explore.FieldValues.json : FieldValues → Wire
  | .ints path s => sourcesJson Wire.num path "Int" s
  | .strs path s => sourcesJson (fun x => Wire.str x.1) path "String" s
  | .dates path s => sourcesJson Wire.num path "Date" s

end Tazuna.Cli

namespace Tazuna.LineOf

/-- A `Usage` line, which says what went wrong in its message. -/
def usage : (k : UsageKind) → String → LineOf (.usage k)
  | .arguments, m | .system, m => ⟨m, ⟨⟩⟩

/-- The line that says the engine has a bug, as its message says. -/
def internalEngine (message : String) : LineOf (.internal .engine) := ⟨message, ⟨⟩⟩

/-- The `Engine.version` line of the version `v`, which the engine prints run with no arguments and the launcher
compares with its own version. -/
def version (v : String) : LineOf .engineVersion := ⟨v, ⟨⟩⟩

def checkPassed (service : String) : LineOf .checkPassed := ⟨service, ⟨⟩⟩

end Tazuna.LineOf
