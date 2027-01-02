import Tazuna.Prove.Plan
import Tazuna.Questions.Rules

/-! **What each verdict rests on.** A proof tells which rules it used. Where one of them is open, the question is asked
again without all that are. Where there is a proof without, that is the one that counts. Where there is none, its rule
rests on the open ones, and what rests on a rule rests on what that one rests on. -/

namespace Tazuna.Prove

open Tazuna.Core Tazuna.Meaning Tazuna.Questions

structure Unproved where
  q : Question
  how : NoProofOf q []

namespace Answered

def uses (c : Answered []) : List RuleOf := match c.how with
  | .proved uses _ => uses.filterMap Label.rule?
  | .noProof _ => []

def again {left : List RuleOf} (c : Answered []) (a : Answered left) : Answered [] := match a.how with
  | .proved uses picks => { c with how := .proved uses picks }
  | .noProof _ => c

def unproved (c : Answered []) : Option Unproved := match c.how with
  | .proved .. => none
  | .noProof how => some ⟨c.q, how⟩

end Answered

/-- Each of these that was asked again takes the next answer. -/
def merge {left : List RuleOf} (asked : Answered [] → Bool) : List (Answered []) → List (Answered left) → List (Answered [])
  | [], _ => []
  | c :: cs, as => match asked c, as with
    | true, a :: as => c.again a :: merge asked cs as
    | _, as => c :: merge asked cs as

def atStart (spec : Spec) : List RuleOf :=
  (List.finRange spec.services.length).flatMap fun (i : Fin _) =>
    (brokenStart spec.services[i]).map (⟨.service i, ·⟩)

def ruleOrder (spec : Spec) (cells : List (Answered [])) : List RuleOf :=
  (rulesOf spec ++ atStart spec ++ cells.map (·.q.rule)).eraseDups

def openRules (spec : Spec) (cells : List (Answered [])) : List RuleOf :=
  let missing := (cells.filterMap Answered.unproved).map (·.q.rule)
  let start := atStart spec
  (ruleOrder spec cells).filter fun r => start.contains r || missing.contains r

/-- Asks again without the rules in `bad`, and adds those that are not proved so, until none is added. -/
def spread (order : List RuleOf) : Nat → List RuleOf → List (Answered []) → Plan (List (Answered []))
  | 0, _, cells => .done cells
  | n + 1, bad, cells => do
      let concerns := fun (c : Answered []) => !bad.contains c.q.rule && c.uses.any bad.contains
      if !cells.any concerns then return cells
      let cells ← Plan.ask bad ((cells.filter concerns).map (·.q)) fun as => .done (merge concerns cells as)
      let more := (cells.filter concerns).map (·.q.rule)
      spread order n (bad ++ order.filter more.contains) cells

private theorem fewer {α : Type} {p q : α → Bool} : ∀ {l : List α} {a : α}, a ∈ l → q a = true → p a = false →
    (∀ x, p x = true → q x = true) → (l.filter p).length < (l.filter q).length
  | [], _, h, _, _, _ => nomatch h
  | x :: l, a, h, hq, hp, sub => by
      have le : (l.filter p).length ≤ (l.filter q).length := by
        rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
        exact List.countP_mono_left fun x _ => sub x
      rcases List.mem_cons.1 h with rfl | h
      · simp only [List.filter_cons, hq, hp, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
      · have := fewer h hq hp sub
        simp only [List.filter_cons]
        cases hx : p x with
        | true => simp only [sub x hx, ↓reduceIte, List.length_cons]; omega
        | false => cases q x <;> simp <;> omega

/-- Whether a proof about a rule that is not in the set used one of it. An open rule rests on nothing. -/
def Answered.joins (open_ : List RuleOf) (c : Answered []) (set : List RuleOf) : Bool :=
  !set.contains c.q.rule && !open_.contains c.q.rule && c.uses.any set.contains

def joined (open_ : List RuleOf) (cells : List (Answered [])) (set : List RuleOf) : List RuleOf :=
  cells.foldl (fun set c => if c.joins open_ set then c.q.rule :: set else set) set

theorem sub_joined {open_ : List RuleOf} {r : RuleOf} : ∀ {cells : List (Answered [])} {set : List RuleOf}, r ∈ set →
    r ∈ joined open_ cells set
  | [], _, h => h
  | c :: cells, set, h => by
      show r ∈ joined open_ cells (if c.joins open_ set then c.q.rule :: set else set)
      split
      · exact sub_joined (List.mem_cons_of_mem _ h)
      · exact sub_joined h

def restingOn (open_ : List RuleOf) (cells : List (Answered [])) (set : List RuleOf) : List RuleOf :=
  match _h : cells.find? (·.joins open_ set) with
  | none => set
  | some c => restingOn open_ cells (joined open_ cells (c.q.rule :: set))
termination_by (cells.filter fun c => !set.contains c.q.rule).length
decreasing_by
  have hs := List.find?_some _h
  simp only [Answered.joins, Bool.and_eq_true] at hs
  refine fewer (List.mem_of_find?_eq_some _h) hs.1.1 (by simpa using sub_joined (List.mem_cons_self ..)) fun x hx => ?_
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hx ⊢
  exact fun h => hx (sub_joined (List.mem_cons_of_mem _ h))

inductive Judged where
  | holds (restsOn : List RuleOf)
  | brokenAtStart
  | «open» (one : Unproved) (others : List Unproved)

def judge (spec : Spec) (cells : List (Answered [])) : List (RuleOf × Judged) :=
  let open_ := openRules spec cells
  let start := atStart spec
  let missing := cells.filterMap Answered.unproved
  let resting := open_.map fun o => (o, restingOn open_ cells [o])
  (ruleOrder spec cells).map fun r =>
    (r, if start.contains r then .brokenAtStart
      else match missing.filter (·.q.rule == r) with
        | a :: as => .open a as
        | [] => .holds ((resting.filter (·.2.contains r)).map (·.1)))

def whole (spec : Spec) : Plan (List (RuleOf × Judged)) := do
  let cells ← Plan.ask [] (allOf spec) .done
  let order := ruleOrder spec cells
  return judge spec (← spread order (order.length + 1) (openRules spec cells) cells)

end Tazuna.Prove
