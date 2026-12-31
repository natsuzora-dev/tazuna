import Next.Questions.Whole
import Next.Ask.Valid

/-! **A question whose goal is one of the things it is given is not asked.** Most rules do not look at what
most acts change, and there the formula after the act is the formula before it. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Smt Tazuna.Ask

/-- Whether the part at this place is true wherever the known ones are, as told by `and`, `or`, `imp` and
`ite` alone. -/
def follows (G : Graph) (known : List Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, i => known.contains i || match G.nodes[i]? with
    | some (.bool true) => true
    | some (.app .and [a, b]) => follows G known n a && follows G known n b
    | some (.app .or [a, b]) => follows G known n a || follows G known n b
    | some (.app .imp [_, b]) => follows G known n b
    | some (.app .ite [_, a, b]) => follows G known n a && follows G known n b
    | _ => false

private theorem follows_true {G : Graph} {known : List Nat} {I : Interp} {ρ : Asn}
    (hk : ∀ i, i ∈ known → (G.worth I i ρ).toBool = true) : ∀ (n i : Nat), follows G known n i = true →
      (G.worth I i ρ).toBool = true
  | 0, _, h => by simp [follows] at h
  | n + 1, i, h => by
      rw [follows, Bool.or_eq_true] at h
      rcases h with h | h
      · exact hk i (by simpa using h)
      · split at h
        · rename_i hn; rw [Graph.worth_node hn]; rfl
        · rename_i a b hn
          rw [Bool.and_eq_true] at h
          rw [Graph.worth_node hn]
          change ((G.worth I a ρ).toBool && (G.worth I b ρ).toBool) = true
          rw [follows_true hk n a h.1, follows_true hk n b h.2]; rfl
        · rename_i a b hn
          rw [Bool.or_eq_true] at h
          rw [Graph.worth_node hn]
          change ((G.worth I a ρ).toBool || (G.worth I b ρ).toBool) = true
          rcases h with h | h <;> simp [follows_true hk n _ h]
        · rename_i a b hn
          rw [Graph.worth_node hn]
          change (!(G.worth I a ρ).toBool || (G.worth I b ρ).toBool) = true
          simp [follows_true hk n b h]
        · rename_i c a b hn
          rw [Bool.and_eq_true] at h
          rw [Graph.worth_node hn]
          simp only [Node.worth, List.map_cons, List.map_nil, sop]
          split
          · exact follows_true hk n a h.1
          · exact follows_true hk n b h.2
        · cases h

/-- What the question asks is among what it is given. -/
def Question.same (q : Question) : Bool :=
  let j := join (q.us.formula q.goal :: q.formulas.1)
  match j.roots with
  | goal :: given => follows j.graph given 100 goal
  | [] => false

theorem Question.same_true {q : Question} (hn : q.us.Named) (h : q.same = true) : q.True := by
  refine runs_true hn fun I ρ _ hp => ?_
  unfold same at h
  rw [q.formulas.2] at h
  generalize join (q.us.formula q.goal :: q.premises.map q.us.formula) = j at h
  obtain ⟨G, roots, len, lt, eval⟩ := j
  have eval := eval I ρ
  dsimp only at h
  split at h
  · rename_i goal given _
    simp only [List.map_cons, evalEL, List.cons.injEq] at eval
    unfold Holds
    rw [← eval.1]
    refine follows_true (fun i hi => ?_) 100 goal h
    have : G.worth I i ρ ∈ given.map fun r => G.worth I r ρ := List.mem_map.2 ⟨i, hi, rfl⟩
    rw [eval.2, List.map_map] at this
    obtain ⟨p, hm, hv⟩ := List.mem_map.1 this
    rw [← hv]; exact hp p hm
  · cases h

/-! ## The unknowns have names of their own -/

section

variable {ts : Topics} {s : Service ts} {others : List (Peer ts)}

def allNames : List String :=
  ["sent", "message", "before", "after", "ask", "entry", "row", "state", "now", "step", "fresh"]

theorem named_of {us : Unknowns} (h : (us.map (·.1)).Nodup) (sub : ∀ n, n ∈ us.map (·.1) → n ∈ allNames) :
    us.Named := by
  have all : ∀ n, n ∈ allNames → noDot n.toList := by unfold noDot; decide
  exact ⟨h, fun u hu => all _ (sub _ (List.mem_map.2 ⟨u, hu, rfl⟩))⟩

private theorem base_named : (base s).Named := by
  refine named_of (?_ : ["state", "now", "step", "fresh"].Nodup)
    (?_ : ∀ n, n ∈ ["state", "now", "step", "fresh"] → n ∈ allNames) <;> decide

private theorem with_named {n : String} {t : Ty} {extra : Option Ty} (hn : n = "ask" ∨ n = "entry" ∨ n = "row") :
    (with_ s extra (n, t)).Named := by
  cases extra <;> rcases hn with rfl | rfl | rfl
  case none.inl =>
    refine named_of (?_ : ["ask", "state", "now", "step", "fresh"].Nodup)
      (?_ : ∀ n, n ∈ ["ask", "state", "now", "step", "fresh"] → n ∈ allNames) <;> decide
  case none.inr.inl =>
    refine named_of (?_ : ["entry", "state", "now", "step", "fresh"].Nodup)
      (?_ : ∀ n, n ∈ ["entry", "state", "now", "step", "fresh"] → n ∈ allNames) <;> decide
  case none.inr.inr =>
    refine named_of (?_ : ["row", "state", "now", "step", "fresh"].Nodup)
      (?_ : ∀ n, n ∈ ["row", "state", "now", "step", "fresh"] → n ∈ allNames) <;> decide
  case some.inl =>
    refine named_of (?_ : ["message", "before", "after", "ask", "state", "now", "step", "fresh"].Nodup)
      (?_ : ∀ n, n ∈ ["message", "before", "after", "ask", "state", "now", "step", "fresh"] → n ∈ allNames) <;> decide
  case some.inr.inl =>
    refine named_of (?_ : ["message", "before", "after", "entry", "state", "now", "step", "fresh"].Nodup)
      (?_ : ∀ n, n ∈ ["message", "before", "after", "entry", "state", "now", "step", "fresh"] → n ∈ allNames) <;> decide
  case some.inr.inr =>
    refine named_of (?_ : ["message", "before", "after", "row", "state", "now", "step", "fresh"].Nodup)
      (?_ : ∀ n, n ∈ ["message", "before", "after", "row", "state", "now", "step", "fresh"] → n ∈ allNames) <;> decide

private theorem acts_named {leaf : List Ty → Type} {a : Acts s leaf} {labels : List Gleam.Str}
    (hn : a.unknown.1 = "ask" ∨ a.unknown.1 = "entry" ∨ a.unknown.1 = "row") : ∀ q, q ∈ a.questions others labels → q.us.Named := fun q hq => by
  obtain ⟨g, _, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨n, _, rfl⟩ := List.mem_map.1 hq
  exact with_named (n := a.unknown.1) (t := a.unknown.2) hn

theorem questions_named : ∀ q, q ∈ questions s others → q.us.Named := fun q hq => by
  simp only [questions, List.mem_append, List.mem_flatMap] at hq
  rcases hq with (((⟨c, _, hq⟩ | ⟨h, _, hq⟩) | ⟨f, _, hq⟩) | ⟨p, _, hq⟩) | hq
  · exact acts_named (a := commandActs c) (by simp [commandActs]) q hq
  · exact acts_named (a := hearActs h) (by simp [hearActs]) q hq
  · exact acts_named (a := fireActs f) (by simp [fireActs]) q hq
  · unfold other at hq
    dsimp only at hq; split at hq
    · cases hq
    · obtain ⟨r, _, rfl⟩ := List.mem_map.1 hq; exact base_named
  · rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨d, _, rfl⟩ := List.mem_map.1 hq <;> exact base_named

end

/-- **The questions that are asked** of a service: all but those that ask what they are given. -/
def askedOf (spec : Spec) (trust : Trust spec) (i : Fin spec.services.length) : List Question :=
  (questionsOf spec trust i).filter (!·.same)

/-- Where those that are asked are true, all are. -/
theorem true_of_asked {spec : Spec} {trust : Trust spec} {i : Fin spec.services.length} {q : Question}
    (hq : q ∈ questionsOf spec trust i) (h : q ∈ askedOf spec trust i → q.True) : q.True := by
  cases hs : q.same with
  | true => exact q.same_true (questions_named q hq) hs
  | false => exact h (List.mem_filter.2 ⟨hq, by simp [hs]⟩)

end Tazuna.Questions
