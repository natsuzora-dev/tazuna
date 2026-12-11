import Tazuna.Semantics.BehaviorTarget

namespace Tazuna.Ir

open Step

inductive InputKind where
  | command (name : String) (variant : Option String)
  | query (name : String) (variant : Option String)
  | response (external name : String) (variant : Option String)
  /-- An event of the source `name` that `owner` lists, as a trace's event line names it: two owners may list sources
  of one name. -/
  | event (owner : String) (name : String) (variant : Option String)
  | clock (machine : Option String)
deriving DecidableEq, Repr, Hashable

def InputKind.text : InputKind → String
  | .command c k => "command " ++ c ++ variantText k
  | .query q k => "query " ++ q ++ variantText k
  | .response x n k => "response " ++ x ++ "." ++ n ++ variantText k
  | .event o n k => "event " ++ o ++ "." ++ n ++ variantText k
  | .clock none => "clock"
  | .clock (some m) => "clock firing " ++ m
where
  variantText : Option String → String
    | some k => " " ++ k
    | none => ""

/-- The kind with its variant left out: prove asks about every variant of a command, query, answer or event at once,
so each variant's line rests on the questions about this kind. -/
def InputKind.unsplit : InputKind → InputKind
  | .command c _ => .command c none
  | .query q _ => .query q none
  | .response x n _ => .response x n none
  | .event o n _ => .event o n none
  | .clock m => .clock m

section

def kindVariant (t : Ty) (x : t.den0) : Option String :=
  if (variantsOf t).length ≥ 2 then variantOf t x else none

def kindVariants (t : Ty) : List (Option String) :=
  if (variantsOf t).length ≥ 2 then variantsOf t else [none]

/-- The kinds of an answer to a request whose answer is `output` and whose rejection is `rejection`: per constructor of
the answer, but no `Error` where the rejection is Never, which has no value, so no such answer can come. -/
def answerKindVariants (output : Ty) (rejection : Option Ty) : List (Option String) :=
  if rejection == some Ty.never then (kindVariants (answerTy output rejection)).filter (· != some "Error")
  else kindVariants (answerTy output rejection)

variable (v : ServiceV)

/-- The kind of the input at the state; none for an answer that names no pending request, which the step refuses as
unmatched, and for an event of a source no service or external lists, which check refuses (`Illegal.unknownTopic`). -/
def inputKind (s : State v) : Input v → Option InputKind
  | .command i _ x => some (.command (v.commands.get i).name (kindVariant _ x))
  | .query i _ x => some (.query (v.queries.get i).name (kindVariant _ x))
  | .answer to w => (s.pending.find? (·.id == to)).map fun p => .response p.external p.request.name (kindVariant w.1 w.2)
  | .event i x => (v.subscriptions.get i).source.map fun o => .event o (v.subscriptions.get i).name (kindVariant _ x)
  | .clock _ none => some (.clock none)
  | .clock _ (some r) => some (.clock (some (v.machines.get r.1).name))

/-- Every kind of input a run can take, in a fixed order: each command and query an outside caller may send, per
constructor of its input; an answer to each external command or query some requester can send, per constructor of the
answer that has a value; each listed source's events a subscription takes, per constructor; a clock line that names no timer; and one per machine with a timer
that names it. A command or query that lists no outside caller is no kind: every input of it is Invalid for its caller,
whatever came before. -/
def inputKinds : List InputKind :=
  (v.commands.flatMap fun x => if hasOutside x.callers then (kindVariants x.input).map (.command x.name) else []) ++
  (v.queries.flatMap fun q => if hasOutside q.callers then (kindVariants q.input).map (.query q.name) else []) ++
  dedupBy (· == ·) ((shapes v).flatMap fun sh =>
    (answerKindVariants sh.output sh.rejection).map (.response sh.external sh.name)) ++
  (v.subscriptions.flatMap fun sb => sb.source.toList.flatMap fun o => (kindVariants sb.event).map (.event o sb.name)) ++
  .clock none :: v.timed.map fun j => .clock (some (v.machines.get j).name)

/-- Every pair of kinds explore looks for a run of, in a fixed order: a first kind that can change the state, so not
a query, then any kind. -/
def inputPairs : List (InputKind × InputKind) :=
  let ks := inputKinds v
  (ks.filter fun | .query .. => false | _ => true).flatMap fun a => ks.map (a, ·)

end

end Tazuna.Ir
