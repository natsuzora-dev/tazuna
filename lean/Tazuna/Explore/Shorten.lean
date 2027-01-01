import Tazuna.Explore.Name
import Tazuna.Explore.Walk
import Tazuna.Plain.Small

/-! A found run as short as it gets: turns that it does not need are left out, and the values in it are made small. What
is left is there because the run needs it, so a party that speaks in it is one that the finding rests on. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Meaning Tazuna.Plain

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

def reaches (aim : Aim s) (steps : List (Step s others)) : Bool := match steps.getLast? with
  | none => false
  | some last =>
    let turns := steps.dropLast.filterMap Step.turn?
    match turns.foldlM next (start s 0) with
    | none => false
    | some v => (match aim, last with
      | .breaks what, .turn t => what ∈ brokenBy s others 0 turns t
      | .breaks _, _ => false
      | aim, last => last.turn?.all (fun t => (next v t).isSome) && (last.shows v).contains aim) &&
      (runFrom s others 0 turns).any (·.mine.isEmpty)

def isClean (turns : List (Turn s others)) : Bool := (runFrom s others 0 turns).any (·.mine.isEmpty)

private def holdsUp (rules : Verify.Rules s) (aim : Aim s) (clean : Bool) (v : View ts) (turns : List (Turn s others)) : Bool :=
  turns.getLast?.any fun last => (follow rules v turns.dropLast false).any fun v' =>
    let t := Taken.of v' last
    (t.view v').any fun v'' =>
      let mine := t.broken rules v' v''
      (match aim with
      -- the instant at which a wait breaks it is a turn of its own
      | .breaks what => (Turn.move last).isSome && mine.contains what
      | aim => (t.shows v').contains aim) && (!clean || mine.isEmpty) && (follow rules v turns.dropLast true).isSome

private def statesOf (v : View ts) (turns : List (Turn s others)) : Array (View ts) :=
  (turns.foldl (init := (#[v], v)) fun (vs, v) t => (next v t).elim (vs, v) fun v' => (vs.push v', v')).1

mutual

private def sum : Ty → Val → Val → Option Val
  | .atom .int, .n a, .n b => some (.n (a + b))
  | .data _ cs, .con k xs, .con j ys => if k == j then (sumCtor cs k xs ys).map (.con k) else none
  | t, v, w => if Val.eqvAt t v w then some v else none
  termination_by t _ _ => sizeOf t

private def sumCtor : Ctors → Nat → List Val → List Val → Option (List Val)
  | .nil, _, _, _ => none
  | .cons _ fs _, 0, xs, ys => sumFields fs xs ys
  | .cons _ _ r, k + 1, xs, ys => sumCtor r k xs ys
  termination_by cs _ _ _ => sizeOf cs

private def sumFields : Fields → List Val → List Val → Option (List Val)
  | .cons _ t r, x :: xs, y :: ys => do return (← sum t x y) :: (← sumFields r xs ys)
  | _, [], [] => some []
  | _, _, _ => none
  termination_by fs _ _ => sizeOf fs

end

/-- The run with turn `i` left out and what it adds given to a later turn `j`: a sum that must be hit takes as many
turns as were found, and one is enough. -/
private def summed (run : List (Turn s others)) (i j : Nat) : Option (List (Turn s others)) := do
  match run[i]?, run[j]? with
  | some (.own (.command c a)), some (.own (.command d b)) =>
    if c != d then none else
    let ask ← sum (.ask s.commands[c].caller s.commands[c].payload) a b
    some (without (run.set j (.own (.command c ask))) i 1)
  | _, _ => none

private def smallerTurn : Turn s others → List (Turn s others)
  | .own (.command c ask) => (smaller plainAtom (.ask s.commands[c].caller s.commands[c].payload) ask).map fun x => .own (.command c x)
  | .other p ms =>
    (if ms.length > 1 then (List.range ms.length).map fun i => .other p (ms.eraseIdx i) else []) ++
      ms.zipIdx.flatMap fun ((t, m), i) => (smaller plainAtom (ts.message t) m).map fun x => .other p (ms.set i (t, x))
  | .wait n => (plainer n).filterMap fun m => if 0 < m then some (.wait m.toNat) else none
  | _ => []

private def smallerAsk : Step s others → List (Step s others)
  | .turn _ => []
  | .turnedAway c ask =>
    (smaller plainAtom (.ask s.commands[c].caller s.commands[c].payload) ask).map (.turnedAway c)
  | .query q ask => (smaller plainAtom (.ask s.queries[q].caller s.queries[q].payload) ask).map (.query q)

/-- An ask at the start of the service that still shows this, in at most so many smaller steps. -/
def plainAsk (aim : Aim s) : Nat → Step s others → Step s others
  | 0, step => step
  | n + 1, step => match (smallerAsk step).find? fun x => (x.shows (start s 0)).contains aim with
    | some step => plainAsk aim n step
    | none => step

/-- One id for each word that an id from outside stands under, where the run is still good: that a book and a member are
the same would only puzzle who reads it. -/
private def split (good : List (Turn s others) → Bool) (run : List (Turn s others)) : List (Turn s others) :=
  let all := (run.flatMap Turn.called).eraseDups
  let words := (all.map (·.2)).eraseDups
  let apart (n : Nat) (word : String) (run : List (Turn s others)) := run.map (Turn.renamed fun w i => match i with
    | .outside k => if w == word then .outside (100000 * (n + 1) + k) else i
    | i => i)
  words.zipIdx.foldl (fun run (word, n) =>
    let mine := (all.filter (·.2 == word)).map (·.1)
    if all.any fun x => x.2 != word && mine.contains x.1 then
      let run' := apart n word run
      if good run' then run' else run
    else run) run

private def joined : List (Turn s others) → List (Turn s others)
  | .wait a :: .wait b :: rest => joined (.wait (a + b) :: rest)
  | t :: rest => t :: joined rest
  | [] => []
  termination_by turns => turns.length

private def drops (good : View ts → List (Turn s others) → Bool) (first : View ts) (run : List (Turn s others)) :
    List (Turn s others) := Id.run do
  let mut run := run
  let mut size := run.length / 2
  while size > 0 do
    let states := statesOf first run
    let mut i := run.length
    while i > 0 do
      i := i - (size + 1) / 2
      let shorter := without run i size
      let some v := states[i]? | continue
      if run.length ≤ i + size then continue
      if good v (shorter.drop i) then run := shorter
    size := size / 2
  for i in (List.range run.length).reverse do
    for j in [i + 1, i + 2] do
      if let some shorter := summed run i j then
        if good first shorter then
          run := shorter
          break
  return run

def shorten (rules : Verify.Rules s) (aim : Aim s) (run : List (Turn s others)) : List (Turn s others) := Id.run do
  let clean := isClean run
  let first := start s 0
  let goodFrom := holdsUp rules aim clean
  let good := goodFrom first
  let mut run := run
  -- the waits before a last one stay apart where it is the one that breaks a rule
  let whole := match aim with
    | .breaks _ => joined run.dropLast ++ run.getLast?.toList
    | _ => joined run
  if good whole then run := whole
  for _ in [0:4] do
    let before := run.length
    run := split good (drops goodFrom first run)
    let mut changed := false
    for i in [0:run.length] do
      let some v := follow rules first (run.take i) false | break
      for _ in [0:12] do
        let some t := run[i]? | break
        let some smaller := (smallerTurn t).find? fun t => goodFrom v (t :: run.drop (i + 1)) | break
        run := run.set i smaller
        changed := true
    -- two of one kind that need not be two are one
    let ids := (run.flatMap Turn.called).eraseDups
    for ((n, word), k) in ids.zipIdx do
      for (m, word') in ids.take k do
        if word == word' && m != n then
          let one := run.map (Turn.map (fun i => if i = .outside n then .outside m else i) id)
          if one.any (fun t => (Turn.called t).any (·.1 == n)) || !good one then continue
          if run.any fun t => (Turn.called t).any (·.1 == n) then
            run := one
            changed := true
    if !changed && run.length = before then break
  return run

end Tazuna.Explore
