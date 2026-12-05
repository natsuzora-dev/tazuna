import Tazuna.Semantics.BehaviorTarget

namespace Tazuna.Ir

open Step

inductive InputKind where
  | command (name : String) (variant : Option String)
  | query (name : String) (variant : Option String)
  | answer (external name : String) (variant : Option String)
  /-- An event of the source `name` that `owner` lists, as a trace's event line names it: two owners may list sources
  of one name. The owner is none only for a subscription check refuses (`Illegal.unknownSource`). -/
  | event (owner : Option String) (name : String) (variant : Option String)
  | clock (machine : Option String)
deriving DecidableEq, Repr, Hashable

def InputKind.text : InputKind → String
  | .command c k => "command " ++ c ++ variantText k
  | .query q k => "query " ++ q ++ variantText k
  | .answer x n k => "answer " ++ x ++ "." ++ n ++ variantText k
  | .event o n k => "event " ++ sourceText o n ++ variantText k
  | .clock none => "clock"
  | .clock (some m) => "clock firing " ++ m
where
  variantText : Option String → String
    | some k => " " ++ k
    | none => ""
  sourceText : Option String → String → String
    | some o, n => o ++ "." ++ n
    | none, n => n

section
variable (T : List TypeDecl)

def kindVariant (t : Ty) (x : t.den0) : Option String :=
  if (variantsOf T t).length ≥ 2 then variantOf T t x else none

def kindVariants (t : Ty) : List (Option String) :=
  if (variantsOf T t).length ≥ 2 then variantsOf T t else [none]

variable (v : ServiceV)

/-- The kind of the input at the state; none for an answer that names no pending request, which faults. -/
def inputKind (s : State v) : Input v → Option InputKind
  | .command i _ x => some (.command (v.commands.get i).name (kindVariant T _ x))
  | .query i _ x => some (.query (v.queries.get i).name (kindVariant T _ x))
  | .answer to w => (s.pending.find? (·.id == to)).map fun p => .answer p.external p.request.name (kindVariant T w.1 w.2)
  | .event i x => some (.event (v.subscriptions.get i).source (v.subscriptions.get i).name (kindVariant T _ x))
  | .clock _ none => some (.clock none)
  | .clock _ (some r) => some (.clock (some (v.machines.get r.1).name))

/-- Every kind of input a run can take, in a fixed order: each command and query an outside caller may send, per
constructor of its input; an answer to each external command or query some requester can send, per constructor of the
answer; each subscription's events, per constructor; a clock line that names no timer; and one per machine with a timer
that names it. A command or query that lists no outside caller is no kind: every input of it is refused for its caller,
whatever came before. -/
def inputKinds : List InputKind :=
  (v.commands.flatMap fun x => if hasOutside x.callers then (kindVariants T x.input).map (.command x.name) else []) ++
  (v.queries.flatMap fun q => if hasOutside q.callers then (kindVariants T q.input).map (.query q.name) else []) ++
  dedupBy (· == ·) ((shapes v).flatMap fun sh =>
    (kindVariants T (answerTy sh.output sh.rejection)).map (.answer sh.external sh.name)) ++
  (v.subscriptions.flatMap fun sb => (kindVariants T sb.event).map (.event sb.source sb.name)) ++
  .clock none :: v.timed.map fun j => .clock (some (v.machines.get j).name)

/-- Every pair of kinds explore looks for a run of, in a fixed order: a first kind that can change the state, so not
a query, then any kind. -/
def inputPairs : List (InputKind × InputKind) :=
  let ks := inputKinds T v
  (ks.filter fun | .query .. => false | _ => true).flatMap fun a => ks.map (a, ·)

end

end Tazuna.Ir
