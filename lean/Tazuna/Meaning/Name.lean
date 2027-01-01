import Tazuna.Meaning.Judge

/-! How a rule is named, wherever a person or a program reads of it: who owes it, the word that the author wrote around
it, and its own name, with a dot between them. `lending.always.a_loan_is_of_one_book`.

What an author names is in snake case and has no dot, so the parts can be read back: `text_inj`. -/

namespace Tazuna.Meaning

open Tazuna.Core

variable {ts : Topics}

/-- The parts of a full name, in order. -/
abbrev Parts : Type := List String

def Parts.text (p : Parts) : String := ".".intercalate p

/-- What a party says of itself in `deadlines`, `promises` and so on; `own` are the deadlines that nobody else may rest
on. -/
def Target.parts (who : String) (own : List String) : Target → Parts
  | .always rule => [who, "always", rule]
  | .ensures command rule => [who, "ensures", command, rule]
  | .promise topic rule => [who, "promises", topic, rule]
  | .deadline rule => [who, if own.contains rule then "own_deadlines" else "deadlines", rule]
  | .rowTooLate timer => [who, "late_by", timer]
  | .timeStands => [who, "time_goes_on"]

def ruleOf (s : Service ts) (t : Target) : Parts := t.parts s.name (s.ownDeadlines.map (·.name))

/-- What a party promises to others. -/
def ruleOfParty (p : Party ts) (t : Target) : Parts := t.parts p.name []

/-- How late a message may reach an input, or a timer may fire. -/
def lateBy (s : Service ts) (input : String) : Parts := [s.name, "late_by", input]

/-- That the promises of a company outside leave it a way to keep this deadline. -/
def canKeep (company deadline : String) : Parts := [company, "can_keep", deadline]

/-- **No two rules of a party have one name.** -/
theorem Target.parts_inj {who : String} {own : List String} {a b : Target} (h : a.parts who own = b.parts who own) :
    a = b := by
  have two : ∀ r : String, (if own.contains r then "own_deadlines" else "deadlines") ∈ ["own_deadlines", "deadlines"] := by
    intro r; split <;> simp
  cases a <;> cases b <;> simp only [Target.parts, List.cons.injEq, and_true, true_and] at h <;>
    first
    | rfl
    | (exact congrArg _ h.2)
    | (exact congrArg _ h)
    | (obtain ⟨rfl, rfl⟩ := h; rfl)
    | (obtain ⟨-, rfl, rfl⟩ := h; rfl)
    | (exfalso; revert h; split <;> simp)
    | (exfalso; simp at h)

/-! ## Read back -/

private theorem intercalate_inj : ∀ {a b : List (List Char)}, a ≠ [] → b ≠ [] → (∀ x ∈ a, '.' ∉ x) → (∀ x ∈ b, '.' ∉ x) →
    ['.'].intercalate a = ['.'].intercalate b → a = b := by
  have first : ∀ {x y s t : List Char}, '.' ∉ x → '.' ∉ y → x ++ '.' :: s = y ++ '.' :: t → x = y ∧ s = t := by
    intro x
    induction x with
    | nil =>
      intro y s t _ hy h
      cases y with
      | nil => exact ⟨rfl, (List.cons.inj h).2⟩
      | cons c y => exact absurd (List.mem_cons.2 (.inl (List.cons.inj h).1)) hy
    | cons c x ih =>
      intro y s t hx hy h
      cases y with
      | nil => exact absurd (List.mem_cons.2 (.inl (List.cons.inj h).1.symm)) hx
      | cons d y =>
        have := List.cons.inj h
        have r := ih (fun m => hx (.tail _ m)) (fun m => hy (.tail _ m)) this.2
        exact ⟨by rw [this.1, r.1], r.2⟩
  intro a
  induction a with
  | nil => intro _ h; exact absurd rfl h
  | cons x a ih =>
    intro b _ hb ha hb' h
    cases b with
    | nil => exact absurd rfl hb
    | cons y b =>
      have hx := ha x (.head _)
      have hy := hb' y (.head _)
      cases a with
      | nil => cases b with
        | nil => simpa using h
        | cons z b =>
          simp only [List.intercalate_singleton, List.intercalate_cons_cons] at h
          exact absurd (by rw [h]; simp) hx
      | cons w a => cases b with
        | nil =>
          simp only [List.intercalate_singleton, List.intercalate_cons_cons] at h
          exact absurd (by rw [← h]; simp) hy
        | cons z b =>
          simp only [List.intercalate_cons_cons, List.append_assoc, List.singleton_append] at h
          have := first hx hy h
          rw [this.1, ih (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (fun _ m => ha _ (.tail _ m)) (fun _ m => hb' _ (.tail _ m)) this.2]

/-- **A name says its parts**, where none of them has a dot, and `Check` lets no other through. -/
theorem Parts.text_inj {a b : Parts} (ha : a ≠ []) (hb : b ≠ []) (da : ∀ x ∈ a, '.' ∉ x.toList) (db : ∀ x ∈ b, '.' ∉ x.toList)
    (h : a.text = b.text) : a = b := by
  have h := congrArg String.toList h
  simp only [Parts.text, String.toList_intercalate] at h
  have : a.map String.toList = b.map String.toList :=
    intercalate_inj (by simpa using ha) (by simpa using hb) (by simpa using da) (by simpa using db) h
  exact (List.map_inj_right fun _ _ => String.toList_inj.1).1 this

/-- `asked` is this name, or whole parts that it starts with. -/
def Parts.isUnder (asked : String) (p : Parts) : Bool := (asked.splitOn ".").isPrefixOf p

end Tazuna.Meaning
