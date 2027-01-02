import Tazuna.Prove.Sound

/-! Many questions, asked in rounds. What to ask next may depend on what was answered, but not on which answer came
first or on how many solvers there are: a round is over when all its questions are, and its answers come in the order of
the questions. -/

namespace Tazuna.Prove

open Tazuna.Meaning (RuleOf)
open Tazuna.Questions (Question)

structure Answered (left : List RuleOf) where
  q : Question
  how : Outcome q left

/-- Where the answer is that it is proved, there is a proof. `Keep` says where that is met. -/
def Answered.Given {left : List RuleOf} (a : Answered left) : Prop :=
  ∀ uses picks, a.how = .proved uses picks → Proof a.q uses

inductive Plan (α : Type) : Type 1 where
  | done (a : α)
  /-- all of them without what these rules say -/
  | ask (left : List RuleOf) (qs : List Question) (next : List (Answered left) → Plan α)

namespace Plan

def bind {α β : Type} : Plan α → (α → Plan β) → Plan β
  | done a, f => f a
  | ask left qs k, f => .ask left qs fun as => (k as).bind f

instance : Monad Plan where
  pure := .done
  bind := bind

def Gives {α : Type} : Plan α → α → Prop
  | done a, b => a = b
  | ask left qs k, b => ∃ as : List (Answered left), as.map (·.q) = qs ∧ (∀ a, a ∈ as → a.Given) ∧ (k as).Gives b

theorem gives_bind {α β : Type} {f : α → Plan β} {b : β} : ∀ {t : Plan α}, (t.bind f).Gives b →
    ∃ a, t.Gives a ∧ (f a).Gives b
  | done a, h => ⟨a, rfl, h⟩
  | ask _ _ _, ⟨as, h₁, h₂, h⟩ => have ⟨a, h₃, h₄⟩ := gives_bind h; ⟨a, ⟨as, h₁, h₂, h₃⟩, h₄⟩

end Plan

end Tazuna.Prove
