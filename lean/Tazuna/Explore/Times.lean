import Tazuna.Semantics.Rules

/-! What explore reads off the spec's text before it runs: the outside ids and the lengths of time it tries, and the
ways a service computes with times that the tried times are not shown to cover (`TimeUse`). -/

namespace Tazuna.Ir

/-- The outside ids the spec names, sorted and each once: `explore` tries every one in every Id field. -/
def Defs.namedIds {G : List Ty} (defs : Defs G) : List Str :=
  ((defs.outsideNames.filterMap id).mergeSort (·.1 ≤ ·.1)).eraseDups

/-- The lengths of time the spec writes as a duration of a literal amount, in milliseconds, sorted and each once:
`explore` spreads each instant a step can meet by each of them. An amount written as arithmetic on literals
(`hours(5 * 24)`) is literal, and so is a `duration.add` of two literal durations; a `const` reads as its value and
a call of a function of no arguments as what it returns (`ExprAt.spanConst`), and an amount read from a value gives
none. -/
def Defs.spans {G : List Ty} (defs : Defs G) : List Int :=
  (((defs.primUses fun p => p.spanUnit.isSome || p == .durationAdd).filterMap fun
    | .call .durationAdd [.span l, .span r] => some (l + r)
    | .call p (.lit (.int n) :: _) => p.spanUnit.map (n * ·)
    | _ => none).mergeSort (· ≤ ·)).eraseDups

/-- A way a service computes with a time that the times explore tries are not shown to cover. `times_cover` and
`clockTimes_cover` cover one step: a step that compares the time it takes only with the state's time or an instant the
node holds, each moved by at most one length the spec writes as a literal or a wait, cannot tell a tried time from any
other time on the same side of each of those. -/
inductive TimeUse where
  /-- `duration.to_milliseconds`: a duration read as an Int, on which arithmetic can tell any two times apart. -/
  | toMilliseconds
  /-- A duration whose amount is no literal: a duration built from a value, or an instant moved by a duration of no
  literal amount (`ExprAt.spanConst`), such as one a record or an input holds. -/
  | durationFromValue
  /-- `instant.diff`: a difference compared with another, or moving an instant, measures times against each other. -/
  | diff
  /-- `instant.add` on an instant other than a context's `now`: an input's instant moved by one length and compared
  with the state's time moved by another sits two lengths from it, and explore spreads a time by one. Moving a kept
  instant is listed too, though `keptTimes` already covers it. -/
  | sum
  /-- An input kind whose values hold more than one instant: a step can compare two of them with each other, and the
  times explore tries are on the right sides of the state's instants, not of each other. -/
  | inputTimes
  /-- A state that can keep an instant from one step to a later one: in its records, a machine's key or state, a
  pending request, or an event a response waits on. The time an earlier step took fixes what the state keeps, and a
  later step compares those instants, each moved by a length, with each other and with its own time; whether such a
  later comparison can hold depends on the earlier time against points that sum several lengths, which explore never
  tries. -/
  | keptTimes
deriving DecidableEq

def TimeUse.name : TimeUse → String
  | toMilliseconds => "toMilliseconds"
  | durationFromValue => "durationFromValue"
  | diff => "diff"
  | sum => "sum"
  | inputTimes => "inputTimes"
  | keptTimes => "keptTimes"

def Prim.computesTime (p : Prim) : Bool :=
  p == .durationToMilliseconds || p.spanUnit.isSome || p == .instantDiff || p == .instantAdd

def TimeUse.ofUses (uses : List PrimUse) : List TimeUse :=
  let has (f : PrimUse → Bool) := uses.any f
  let litAmount : PrimUse → Bool
    | .call _ (.lit _ :: _) => true
    | _ => false
  let spanAmount : PrimUse → Bool
    | .call _ [_, .span _] => true
    | _ => false
  let fromNow : PrimUse → Bool
    | .call _ (.now :: _) => true
    | _ => false
  (if has (·.prim == .durationToMilliseconds) then [.toMilliseconds] else []) ++
    (if has (fun u => (u.prim.spanUnit.isSome && !litAmount u) || (u.prim == .instantAdd && !spanAmount u))
      then [.durationFromValue] else []) ++
    (if has (·.prim == .instantDiff) then [.diff] else []) ++
    (if has (fun u => u.prim == .instantAdd && !fromNow u) then [.sum] else [])

-- The time built-ins `TimeUse.ofUses` reads: the duration constructors and `instant.add` by their arguments,
-- `to_milliseconds` and `diff` always; `is_before` and `is_after` compare. `duration.add` needs no reading of its own:
-- a sum of literal durations is one (`ExprAt.spanConst`), and `instant.add` by any other is `durationFromValue`. A new
-- one fails here until it is classified.
#guard Prim.all.filter (fun p => p.module == .duration || p.module == .instant) ==
  [.durationMilliseconds, .durationSeconds, .durationMinutes, .durationHours, .durationToMilliseconds, .durationAdd,
    .instantAdd, .instantDiff, .instantIsBefore, .instantIsAfter]

end Tazuna.Ir
