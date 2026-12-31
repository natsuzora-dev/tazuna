import Next.Explore.Name
import Next.Explore.Walk

/-! A found run as short as it gets: turns that it does not need are left out, and the values in it are made
small. What is left is there because the run needs it, so a party that speaks in it is one that the finding
rests on. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Meaning

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

private def isStep : Turn s others → Bool
  | .wait _ => false
  | _ => true

/-- The turns without `n` of them from place `i` on. What was made in one of those becomes an id from outside. -/
private def without (turns : List (Turn s others)) (i n : Nat) : List (Turn s others) :=
  let before := turns.take i
  let first : Int := (before.filter isStep).length
  let count : Int := ((turns.drop i).take n |>.filter isStep).length
  let id : Ident → Ident
    | .made step l => if step < first then .made step l else if step < first + count then .outside (1000 + step) else .made (step - count) l
    | i => i
  let step (k : Int) : Int := if k < first then k else if k < first + count then -1 else k - count
  before ++ (turns.drop (i + n)).map (Turn.map id step)

/-- The last turn of the run is the first to show this, and nothing breaks before it. -/
def reaches (now : Int) (aim : Aim) (turns : List (Turn s others)) : Bool := match turns.getLast? with
  | none => false
  | some last =>
    match turns.dropLast.foldlM next (start s now) with
    | none => false
    | some v => (match aim with
      | .breaks what => what ∈ brokenBy s others now turns.dropLast last
      | aim => (next v last).isSome && (Turn.shows v last).contains aim && (broken_ v last).isEmpty) &&
      (runFrom s others now turns.dropLast).any (·.mine.isEmpty)
where
  broken_ (v : View ts) (t : Turn s others) : List Target := (t.play v).elim [] (·.mine)

/-! ## Smaller values -/

private def smallerItems (f : Val → List Val) (xs : List Val) : List (List Val) :=
  (List.range xs.length).map xs.eraseIdx ++ xs.zipIdx.flatMap fun (x, i) => (f x).map (xs.set i)

/-- How plain a time is to read: whole days before whole hours, and so on. -/
private def plainness (n : Int) : Nat := ((units.takeWhile fun u => n % u != 0).length) * 2 ^ 60 + n.natAbs
where units : List Int := [Run.day, Run.hour, Run.minute, 1000]

/-- Times that are plainer than this one, the plainest first. -/
private def plainer (n : Int) : List Int :=
  (([0, Run.minute, Run.hour, Run.day] ++ plainness.units.flatMap fun u => [n / u * u, (n / u + 1) * u]).filter
    fun m => plainness m < plainness n).mergeSort fun a b => plainness a ≤ plainness b

mutual

/-- Values that are a little smaller, each in one place. -/
private def smaller : Ty → Val → List Val
  | .atom .int, .n n => if n = 0 then [] else
    ([0, 1, 2, 3, n / 10 * 10, n - 1] : List Int).filterMap fun m => if m.natAbs < n.natAbs then some (.n m) else none
  | .atom .instant, .n n | .atom .duration, .n n => (plainer n).map .n
  | .atom .str, .s t => if t.1 == "" || t.1 == "a" then [] else [.s (str! "a")]
  | .data _ cs, .con k xs => (smallerCtor cs k xs).map (.con k)
  | .list a, .lst xs => (smallerItems (smaller a) xs).map .lst
  | .bag a, .bag xs => (smallerItems (smaller a) xs).map .bag
  | .table k v, .tbl rows =>
    (List.range rows.length).map (fun i => .tbl (rows.eraseIdx i)) ++
      (rows.zipIdx.flatMap fun (r, i) => (smaller v r.2).map fun w => .tbl (rows.set i (r.1, w)))
  | _, _ => []
  termination_by t _ => sizeOf t

private def smallerCtor : Ctors → Nat → List Val → List (List Val)
  | .nil, _, _ => []
  | .cons _ fs _, 0, xs => smallerFields fs xs
  | .cons _ _ r, k + 1, xs => smallerCtor r k xs
  termination_by cs _ _ => sizeOf cs

private def smallerFields : Fields → List Val → List (List Val)
  | .cons _ t r, x :: xs => (smaller t x).map (· :: xs) ++ (smallerFields r xs).map (x :: ·)
  | _, _ => []
  termination_by fs _ => sizeOf fs

end

mutual

/-- One value for two that differ in their whole numbers only, with the sums of those. -/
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

/-- The run with turn `i` left out and what it adds given to a later turn `j`: a sum that must be hit takes
as many turns as were found, and one is enough. -/
private def summed (run : List (Turn s others)) (i j : Nat) : Option (List (Turn s others)) := do
  match run[i]?, run[j]? with
  | some (.own (.command c a)), some (.own (.command d b)) =>
    if c != d then none else
    let ask ← sum (.ask s.commands[c].caller s.commands[c].payload) a b
    some (without (run.set j (.own (.command c ask))) i 1)
  | _, _ => none

private def smallerTurn : Turn s others → List (Turn s others)
  | .own (.command c ask) => (smaller (.ask s.commands[c].caller s.commands[c].payload) ask).map fun x => .own (.command c x)
  | .other p ms =>
    (if ms.length > 1 then (List.range ms.length).map fun i => .other p (ms.eraseIdx i) else []) ++
      ms.zipIdx.flatMap fun ((t, m), i) => (smaller (ts.message t) m).map fun x => .other p (ms.set i (t, x))
  | .wait n => (plainer n).filterMap fun m => if 0 < m then some (.wait m.toNat) else none
  | _ => []

/-- One id for each word that an id from outside stands under, where the run is still good: that a book and
a member are the same would only puzzle who reads it. -/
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

/-- Waits after each other as one. -/
private def joined : List (Turn s others) → List (Turn s others)
  | .wait a :: .wait b :: rest => joined (.wait (a + b) :: rest)
  | t :: rest => t :: joined rest
  | [] => []
  termination_by turns => turns.length

/-- The first of these that will do, or what there was. -/
private def better (good : List (Turn s others) → Bool) (run : List (Turn s others))
    (tries : List (List (Turn s others))) : List (Turn s others) × Bool :=
  (tries.find? good).elim (run, false) (·, true)

private def drops (good : List (Turn s others) → Bool) (run : List (Turn s others)) : List (Turn s others) := Id.run do
  let mut run := run
  let mut size := run.length / 2
  while size > 0 do
    let mut i := run.length
    while i > 0 do
      i := i - 1
      let shorter := without run i size
      if i + size < run.length && good shorter then run := shorter
    size := size / 2
  for i in (List.range run.length).reverse do
    for j in [i + 1, i + 2] do
      if let some shorter := summed run i j then
        if good shorter then
          run := shorter
          break
  return run

/-- Nothing can be left out of what is given back, and no value in it made smaller, without losing the aim. -/
def shorten (now : Int) (aim : Aim) (run : List (Turn s others)) : List (Turn s others) := Id.run do
  let good := reaches now aim
  let mut run := run
  -- the waits before a last one stay apart where it is the one that breaks a rule
  let whole := match aim with
    | .breaks _ => joined run.dropLast ++ run.getLast?.toList
    | _ => joined run
  if good whole then run := whole
  run := split good run
  for _ in [0:4] do
    let before := run.length
    run := drops good run
    let mut changed := false
    for i in [0:run.length] do
      for _ in [0:12] do
        let some t := run[i]? | break
        let (r, did) := better good run ((smallerTurn t).map (run.set i))
        if !did then break
        run := r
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
