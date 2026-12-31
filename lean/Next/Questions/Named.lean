import Next.Questions.Whole

/-! The unknowns of a question have names of their own. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Smt Tazuna.Ask

section

variable {ts : Topics} {s : Service ts} {around : Around ts}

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

private theorem acts_named {leaf : List Ty → Type} {a : Acts s leaf} {labels : List Gleam.Str} {stated}
    (hn : a.unknown.1 = "ask" ∨ a.unknown.1 = "entry" ∨ a.unknown.1 = "row") :
    ∀ q, q ∈ a.questions around labels stated → q.us.Named := fun q hq => by
  obtain ⟨g, _, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨n, _, rfl⟩ := List.mem_map.1 hq
  exact with_named (n := a.unknown.1) (t := a.unknown.2) hn

theorem questions_named : ∀ q, q ∈ questions s around → q.us.Named := fun q hq => by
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

end Tazuna.Questions
