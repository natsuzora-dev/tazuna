import Tazuna.Prove.Plan
import Tazuna.Questions.Rules

/-! **What each verdict rests on.** Where all is proved, nothing more is asked. Where a rule is open, the
questions that were given it are asked again without it. A rule of which all are proved without holds by
itself. One of which some is not rests on something: that is found by leaving out one rule after another, in
the order of the spec. What rests on a rule rests on what that one rests on.

It is not read off what the solver used, which another version of it may do otherwise. -/

namespace Tazuna.Prove

open Tazuna.Core Tazuna.Meaning Tazuna.Questions

/-- What is known of a question so far. -/
inductive State (q : Questions.Question) where
  /-- it was proved, the last time without these rules -/
  | proved (left : List RuleOf)
  /-- it was not proved with all that it is given -/
  | noProof (how : NoProof q.us q.breaks)

/-- A question of the spec, and what is known of it. -/
structure Cell where
  q : Questions.Question
  state : State q
  /-- of the last proof -/
  lead : Questions.Lead

namespace Cell

/-- What the first answer says, to the question with all that it is given. -/
def first (a : Answered) : Cell := ⟨a.q, match a.how with
  | .proved => .proved []
  | .noProof how => .noProof how, a.lead⟩

def asked (c : Cell) (left : List RuleOf) : Questions.Question :=
  if left.isEmpty then c.q else { c.q.without left.contains with lead := some c.lead }

/-- The rules that it is given, where these are left out. -/
def given (c : Cell) (left : List RuleOf) : List RuleOf := (c.asked left).setup.written.rules.get.1

/-- What the proof of it is given. -/
def takes (c : Cell) : List RuleOf := match c.state with
  | .proved left => c.given left
  | .noProof _ => []

/-- Where there is no proof without these, the one there was, with more of them given, stays what is known. -/
def answer (c : Cell) (left : List RuleOf) (a : Answered) : Cell := match a.how with
  | .proved => { c with state := .proved left, lead := a.lead }
  | .noProof _ => c

def unproved (c : Cell) : Option Unproved := match c.state with
  | .proved _ => none
  | .noProof how => some ⟨c.q, how⟩

end Cell

/-- Each cell with the answer about it, where one was asked. -/
def merge : List (Cell × Option (List RuleOf)) → List Answered → List Cell
  | [], _ => []
  | x :: xs, as => match x.2, as with
    | some left, a :: as => x.1.answer left a :: merge xs as
    | _, as => x.1 :: merge xs as

/-- One round: `pick` says which are asked, and without which rules. -/
def round (pick : Cell → Option (List RuleOf)) (cells : List Cell) : Plan (List Cell) :=
  let tries := cells.map fun c => (c, pick c)
  let qs := tries.filterMap fun x => x.2.map x.1.asked
  if qs.isEmpty then .done cells else .ask qs fun as => .done (merge tries as)

/-- What a service breaks as it starts. -/
def atStart (spec : Spec) : List RuleOf :=
  (List.finRange spec.services.length).flatMap fun (i : Fin _) =>
    (brokenStart spec.services[i]).map (⟨.service i, ·⟩)

/-- Every rule that anything is said of, in the order of the spec. -/
def ruleOrder (spec : Spec) (cells : List Cell) : List RuleOf :=
  (rulesOf spec ++ atStart spec ++ cells.map (·.q.rule)).eraseDups

/-- The rules that are open: a start breaks them, or a question about them was not proved. -/
def openRules (spec : Spec) (cells : List Cell) : List RuleOf :=
  let missing := (cells.filterMap Cell.unproved).map (·.q.rule)
  let start := atStart spec
  (ruleOrder spec cells).filter fun r => start.contains r || missing.contains r

/-- Asks again without the rules in `bad`, and puts with them those that are not proved so, until no more
come. -/
def spread (order : List RuleOf) : Nat → List RuleOf → List Cell → Plan (List RuleOf × List Cell)
  | 0, bad, cells => .done (bad, cells)
  | n + 1, bad, cells => do
      let concerns := fun (c : Cell) => !bad.contains c.q.rule && c.takes.any bad.contains
      let cells ← round (fun c => if concerns c then some bad else none) cells
      let more := (cells.filter concerns).map (·.q.rule)
      if more.isEmpty then return (bad, cells)
      spread order n (bad ++ order.filter more.contains) cells

/-- Leaves out one of these after another, wherever a proof was still given it. -/
def leaveOut (open_ bad : List RuleOf) : List RuleOf → List Cell → Plan (List Cell)
  | [], cells => .done cells
  | b :: bs, cells => do
      let cells ← round (fun c => match c.state with
        | .proved left => if bad.contains c.q.rule && !open_.contains c.q.rule && (c.given left).contains b
            then some (left ++ [b]) else none
        | .noProof _ => none) cells
      leaveOut open_ bad bs cells

/-! ## The verdicts -/

/-- What the proofs of a rule are given. -/
def takesOf (cells : List Cell) (r : RuleOf) : List RuleOf :=
  (cells.filter (·.q.rule == r)).flatMap Cell.takes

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

/-- Of these rules, those that one rests on, and those that they rest on. An open one rests on nothing. -/
def reach (takes : RuleOf → List RuleOf) (open_ bad set : List RuleOf) : List RuleOf :=
  match _h : bad.find? fun b => !set.contains b && set.any fun x => !open_.contains x && (takes x).contains b with
  | none => set
  | some b => reach takes open_ bad (b :: set)
termination_by (bad.filter fun b => !set.contains b).length
decreasing_by
  have hs := List.find?_some _h
  simp only [Bool.and_eq_true] at hs
  refine fewer (List.mem_of_find?_eq_some _h) hs.1 (by simp) fun x hx => ?_
  simp only [List.contains_cons, Bool.not_or, Bool.and_eq_true] at hx
  exact hx.2

inductive Judged where
  /-- it holds, if these do -/
  | holds (restsOn : List RuleOf)
  | brokenAtStart
  /-- these questions about it have no proof -/
  | «open» (one : Unproved) (others : List Unproved)

/-- Whether what is not in `bad` rests on nothing that is. -/
def apartFrom (bad open_ : List RuleOf) (cells : List Cell) : Bool :=
  open_.all bad.contains && (bad.isEmpty || cells.all fun c => bad.contains c.q.rule || c.takes.all (!bad.contains ·))

def judge (spec : Spec) (bad : List RuleOf) (cells : List Cell) : List (RuleOf × Judged) :=
  let open_ := openRules spec cells
  let order := ruleOrder spec cells
  let bad := if apartFrom bad open_ cells then bad else order
  let start := atStart spec
  order.map fun r =>
    (r, if start.contains r then .brokenAtStart
      else match (cells.filterMap Cell.unproved).filter (·.q.rule == r) with
        | a :: as => .open a as
        | [] => if bad.contains r then .holds (open_.filter (reach (takesOf cells) open_ bad [r]).contains) else .holds [])

/-- **All questions of a spec, and what is said of each rule.** -/
def whole (spec : Spec) : Plan (List (RuleOf × Judged)) := do
  let cells ← Plan.ask (allOf spec) fun as => .done (as.map Cell.first)
  let open_ := openRules spec cells
  if open_.isEmpty then return judge spec [] cells
  let order := ruleOrder spec cells
  let (bad, cells) ← spread order (order.length + 1) open_ cells
  let cells ← leaveOut open_ bad bad cells
  return judge spec bad cells

end Tazuna.Prove
