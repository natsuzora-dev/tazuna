import Tazuna.Plain.Name
import Tazuna.Plain.Small
import Tazuna.Prove.Rounds

/-! A state that a solver found, made small enough to read. What it needs not is left out: rows, past messages,
copies. Its numbers are made small, its time starts near 0, and its ids are named by what they stand for. Each try
is run, and kept where all that is given still holds and the goal still does not. The solver is not asked. -/

namespace Tazuna.Prove

open Tazuna.Core Tazuna.Ask Tazuna.Plain

/-- A state that breaks the question. -/
def BreakingState (us : Unknowns) (breaks : Env Run us.tys → Bool) := { e : Env Run us.tys // Breaks us breaks e }

/-! ## Changes to a state -/

private def mapState (f : String → Ty → Val → Val) : (us : Unknowns) → Env Run us.tys → Env Run us.tys
  | [], e => e
  | (n, t) :: us, e => (f n t e.1, mapState f us e.2)

/-- What each unknown has, the last first: the state before what is asked, since it says best what an id is. -/
def partsOf {α : Type} (f : String → Ty → Val → List α) : (us : Unknowns) → Env Run us.tys → List α
  | [], _ => []
  | (n, t) :: us, e => partsOf f us e.2 ++ f n t e.1

private def oneOf (f : Ty → Val → List Val) : (us : Unknowns) → Env Run us.tys → List (Env Run us.tys)
  | [], _ => []
  | (_, t) :: us, e => (f t e.1).map (·, e.2) ++ (oneOf f us e.2).map (e.1, ·)

/-- Each atom that `f` finds another value for, wherever it stands. -/
private def changed (us : Unknowns) (e : Env Run us.tys) (f : Atom → Val → Val) : Env Run us.tys :=
  mapState (fun n => mapAtoms (fun _ => f) n) us e

mutual

private def mentions (i : Ident) : Val → Bool
  | .id j => i == j
  | .con _ xs | .lst xs | .bag xs => anyMentions i xs
  | .tbl rows => rowMentions i rows
  | _ => false

private def anyMentions (i : Ident) : List Val → Bool
  | [] => false
  | x :: xs => mentions i x || anyMentions i xs

private def rowMentions (i : Ident) : List (Val × Val) → Bool
  | [] => false
  | (k, v) :: rows => mentions i k || mentions i v || rowMentions i rows

end

mutual

/-- Without the items that name this id. -/
private def without (i : Ident) : Val → Val
  | .con k xs => .con k (withoutIn i xs)
  | .lst xs => .lst (fewer i xs)
  | .bag xs => .bag (fewer i xs)
  | .tbl rows => .tbl (rows.filter fun r => !(mentions i r.1 || mentions i r.2))
  | v => v

private def withoutIn (i : Ident) : List Val → List Val
  | [] => []
  | x :: xs => without i x :: withoutIn i xs

private def fewer (i : Ident) : List Val → List Val
  | [] => []
  | x :: xs => if mentions i x then fewer i xs else without i x :: fewer i xs

end

/-- Every sent message, wherever it stands. -/
private def mapEntries (f : Val → Val) : String → Ty → Val → Val
  | "entry", _, v => f v
  | "sent", _, sent => inSent sent
  | "state", _, .con k [data, sent, events] => .con k [data, inSent sent, events]
  | _, _, v => v
where
  inSent : Val → Val
    | .con k bags => .con k (bags.map fun | .bag xs => .bag (xs.map f) | v => v)
    | v => v

def unknown (name : String) (us : Unknowns) (e : Env Run us.tys) : Option Val :=
  (partsOf (fun n _ v => if n == name then [v] else []) us e).head?

private def bagsIn : Option Val → List (List Val)
  | some (.con _ bags) => bags.map (·.items)
  | _ => []

/-- The bags of what was sent, one for each topic. -/
def bagsOf (us : Unknowns) (e : Env Run us.tys) : List (List Val) :=
  bagsIn ((unknown "sent" us e).or ((unknown "state" us e).bind fun | .con _ [_, sent, _] => some sent | _ => none))

/-- The bags of what a party says now. -/
def saidOf (us : Unknowns) (e : Env Run us.tys) : List (List Val) := bagsIn (unknown "said" us e)

private def sorted (xs : List Int) : List Int := (xs.eraseDups).mergeSort fun a b => a ≤ b

private def rank (xs : List Int) (x : Int) : Int := (xs.findIdx (· == x) : Nat)

/-- The steps and the places in them counted from `least` on. The ids of this step are made of its number. -/
private def counted (least : Int) (us : Unknowns) (e : Env Run us.tys) : Env Run us.tys :=
  let entries := (bagsOf us e ++ saidOf us e).flatten
  let place : Val → Option (Int × Int) := fun | .con _ [_, _, .n s, .n i, _] => some (s, i) | _ => none
  let places := entries.filterMap place
  let step := (unknown "step" us e).elim 0 Val.toInt
  let steps := sorted ((places.map (·.1)).filter (· < step))
  let new := fun s => least + rank steps s
  let fresh := unknown "fresh" us e
  mapState (fun n t v => match n with
    | "step" | "fresh" => .n (new step)
    | _ => mapEntries (fun
      | .con k [m, at_, .n s, .n i, h] =>
          .con k [m, at_, .n (new s), .n (least + rank (sorted ((places.filter (·.1 == s)).map (·.2))) i), h]
      | v => v) n t (mapIds (fun
        | .made s l => .made (if fresh.any (·.toInt == s) then new step else s) l
        | i => i) v)) us e

private def instants (us : Unknowns) (e : Env Run us.tys) : List Int :=
  sorted (partsOf (fun n t v => (atoms n t v).filterMap fun | (_, .instant, .n i) => some i | _ => none) us e)

private def mapInstants (f : Int → Int) (us : Unknowns) (e : Env Run us.tys) : Env Run us.tys :=
  changed us e fun | .instant => (fun | .n i => .n (f i) | v => v) | _ => id

private def mapNamed (f : String → Ident → Ident) (us : Unknowns) (e : Env Run us.tys) : Env Run us.tys :=
  mapState (renamed f) us e

/-- Each id from outside with its words: those that say most of it first. In a message it has a label, in the data it
may be a key. -/
def calledIn (us : Unknowns) (e : Env Run us.tys) : List (Int × String) :=
  let all := partsOf (fun name t v => match name, t, v with
    | "state", .data _ (.cons _ (.cons _ d (.cons _ s (.cons _ es .nil))) _), .con _ [data, sent, events] =>
        called name s sent ++ called name es events ++ called name d data
    | _, _, _ => called name t v) us e
  let (vague, clear) := all.partition fun x => isVague x.2
  clear ++ vague

/-- An id that a person reads as two things is two. Its vague words may go with either. -/
private def split (us : Unknowns) (e : Env Run us.tys) : List (Env Run us.tys) :=
  let all := (calledIn us e).eraseDups
  (all.map (·.1)).eraseDups.zipIdx.flatMap fun (n, k) =>
    let (vague, clear) := ((all.filter (·.1 == n)).map (·.2)).partition isVague
    if clear.length < 2 then [] else
      clear.zipIdx.flatMap fun (word, j) => ([] :: vague.map ([·]) ++ [vague]).map fun others =>
        mapNamed (fun w i => if i == .outside n && (w == word || others.contains w)
          then .outside (2000000 + 1000 * (k : Int) + (j : Int)) else i) us e

/-! ## The tries -/

private abbrev Tries (us : Unknowns) := Env Run us.tys → List (Env Run us.tys)

/-- All that names an id goes at once, since most rules want a row and the message about it together. -/
private def dropped (us : Unknowns) : Tries us := fun e =>
  (((calledIn us e).map (·.1)).eraseDups.map fun n => mapState (fun _ _ => without (.outside n)) us e) ++
    oneOf (smaller fun _ _ => []) us e

/-- Two of one word that need not be two are one. -/
private def merged (us : Unknowns) : Tries us := fun e =>
  let ids := (calledIn us e).eraseDups
  ids.zipIdx.flatMap fun ((n, word), k) => (ids.take k).filterMap fun (m, word') =>
    if word == word' && m != n then
      some (mapNamed (fun _ i => if i == .outside n then .outside m else i) us e)
    else none

/-- Time from near 0 on, fewer times, and rounder spans between those that stand in the state. -/
private def nearZero (us : Unknowns) : Tries us := fun e => match instants us e with
  | [] => []
  | first :: rest =>
    let pairs := (first :: rest).zip rest
    ([first, first / Run.day * Run.day].filter (· != 0)).map (fun by_ => mapInstants (· - by_) us e) ++
      (pairs.flatMap fun (a, b) => [(b, a), (a, b)]).map (fun (one, other) =>
        mapInstants (fun i => if i == one then other else i) us e) ++
      pairs.flatMap fun (a, b) => (plainer (b - a)).filterMap fun span =>
        if 0 ≤ span then some (mapInstants (fun i => if i < b then i else i - (b - a) + span) us e) else none

/-- Texts that a person can tell apart, where they have to be. -/
private def plainStr (s : Gleam.Str) : List Val :=
  let all := [str! "a", str! "b", str! "c", str! "d"]
  if s.1 == "" then [] else (all.takeWhile (·.1 != s.1)).map .s

/-- Each number and text a plainer one, wherever the same one stands, but for those that count messages. -/
private def plain (us : Unknowns) (counting : Int) : Tries us := fun e =>
  let all := partsOf (fun n t v => (atoms n t v).map fun x => (x.2.1, x.2.2)) us e
  let all := all.foldl (fun seen x => if seen.any (fun y => y.1 == x.1 && atomSame y.2 x.2) then seen else x :: seen) []
  all.reverse.flatMap fun (a, v) =>
    let news := match a, v with
      | .int, .n n => if counting ≤ n then [] else (nearer n).map Val.n
      | .duration, .n n => (plainer n).map .n
      | .str, .s s => plainStr s
      | _, _ => []
    news.map fun w => changed us e fun a' v' => if a' == a && atomSame v v' then w else v'
where
  atomSame : Val → Val → Bool
    | .n a, .n b => a == b
    | .s a, .s b => a.1 == b.1
    | _, _ => false

variable {us : Unknowns} {breaks : Env Run us.tys → Bool}

private def tried (e : Env Run us.tys) : Option (BreakingState us breaks) := (breaks? us breaks e).map fun h => ⟨e, h.down⟩

/-- The first of these that still breaks it. -/
private def step (tries : Tries us) (e : BreakingState us breaks) : Option (BreakingState us breaks) := (tries e.1).findSome? tried

private def orSame (f : Env Run us.tys → Env Run us.tys) (e : BreakingState us breaks) : BreakingState us breaks := (tried (f e.1)).elim e id

/-- As long as there is one, and whether there was. -/
private def often (tries : Tries us) : Nat → BreakingState us breaks → BreakingState us breaks × Bool
  | 0, e => (e, false)
  | n + 1, e => (step tries e).elim (e, false) fun e => ((often tries n e).1, true)

/-- An id of an earlier step is one from outside, since no rule can tell them apart. -/
private def fromOutside (us : Unknowns) (e : Env Run us.tys) : Env Run us.tys :=
  let fresh := unknown "fresh" us e
  let made := ((partsOf (fun _ _ v => Trace.madeIn v) us e).filter fun x => !fresh.any (·.toInt == x.1)).eraseDups
  mapState (fun _ _ => mapIds fun
    | .made n l => match made.findIdx? (· == (n, l)) with
      | some k => .outside (1000000 + (k : Int))
      | none => .made n l
    | i => i) us e

/-- The state as small as these tries make it. Their number is bounded by how much there is in it. -/
def small (e : BreakingState us breaks) : BreakingState us breaks := Id.run do
  let counting : Int := 1000000000
  let mut e := orSame (counted counting us) (orSame (fromOutside us) e)
  for _ in [0:8] do
    let mut again := false
    for (tries, most) in [(dropped us, 200), (merged us, 50), (nearZero us, 50), (plain us counting, 100)] do
      let (e', did) := often tries most e
      e := e'
      again := again || did
    if !again then break
  return orSame (counted 0 us) (often (split us) 10 e).1

end Tazuna.Prove
