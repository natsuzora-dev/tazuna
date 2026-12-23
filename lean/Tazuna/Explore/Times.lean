import Tazuna.Semantics.Rules

namespace Tazuna.Ir

def Program.namedIds (T : Program) (spec : T.Global (.fn [] Ty.spec)) : List Str :=
  (((T.outsideNames spec).filterMap id).mergeSort (·.1 ≤ ·.1)).eraseDups

def Program.spans (T : Program) (spec : T.Global (.fn [] Ty.spec)) : List Int :=
  (((T.specPrimUses spec fun p => p.spanUnit.isSome || p == .durationAdd).filterMap fun
    | .call .durationAdd [.span l, .span r] _ => some (l + r)
    | .call p (.lit (.int n) :: _) _ => p.spanUnit.map (n * ·)
    | _ => none).mergeSort (· ≤ ·)).eraseDups

inductive TimeUse where
  | durationFromValue
  | diff
  | sum
  | inputTimes
  | keptTimes
deriving DecidableEq

def TimeUse.name : TimeUse → String
  | durationFromValue => "durationFromValue"
  | diff => "diff"
  | sum => "sum"
  | inputTimes => "inputTimes"
  | keptTimes => "keptTimes"

def Prim.computesTime (p : Prim) : Bool :=
  p.spanUnit.isSome || p == .instantDiff || p == .instantAdd

def TimeUse.ofUses (uses : List PrimUse) : List TimeUse :=
  let has (f : PrimUse → Bool) := uses.any f
  let litAmount : PrimUse → Bool
    | .call _ (.lit _ :: _) _ => true
    | _ => false
  let spanAmount : PrimUse → Bool
    | .call _ [_, .span _] _ => true
    | _ => false
  let fromNow : PrimUse → Bool
    | .call _ (.now :: _) _ => true
    | _ => false
  (if has (fun u => (u.prim.spanUnit.isSome && !litAmount u) || (u.prim == .instantAdd && !spanAmount u))
      then [.durationFromValue] else []) ++
    (if has (·.prim == .instantDiff) then [.diff] else []) ++
    (if has (fun u => u.prim == .instantAdd && !fromNow u) then [.sum] else [])

#guard Prim.all.filter (fun p => p.module == .duration || p.module == .instant) ==
  [.durationMilliseconds, .durationSeconds, .durationMinutes, .durationHours, .durationAdd,
    .instantAdd, .instantDiff, .instantIsBefore, .instantIsAfter]

end Tazuna.Ir
