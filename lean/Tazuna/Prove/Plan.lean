import Tazuna.Prove.Sound
import Tazuna.Questions.Question

/-! Many questions, asked in rounds. What to ask next may depend on what was answered, but not on which
answer came first or on how many solvers there are: a round is over when all its questions are, and its
answers come in the order of the questions. -/

namespace Tazuna.Prove

/-- There is a proof of the question. -/
def Proved (q : Questions.Question) : Prop := Proof q.us q.breaks

/-- A question of a spec with how it ended. -/
structure Answered where
  q : Questions.Question
  how : Outcome q.us q.breaks
  /-- without what is aside -/
  less : Bool := false

/-- A question to ask, and what a proof of it with more given needed. -/
structure Ask where
  q : Questions.Question
  lead : Option Questions.Lead := none

/-- A question of a spec that has no proof, and what was found instead. -/
structure Unproved where
  q : Questions.Question
  how : NoProof q.us q.breaks

/-- Where the answer is that it is proved, there is a proof. `Keep` says where that is met. -/
def Answered.Given (a : Answered) : Prop := a.how matches .proved _ → Proved a.q

inductive Plan (α : Type) : Type 1 where
  | done (a : α)
  | ask (asks : List Ask) (next : List Answered → Plan α)

namespace Plan

def bind {α β : Type} : Plan α → (α → Plan β) → Plan β
  | done a, f => f a
  | ask qs k, f => .ask qs fun as => (k as).bind f

instance : Monad Plan where
  pure := .done
  bind := bind

/-- What it may end with. -/
def Gives {α : Type} : Plan α → α → Prop
  | done a, b => a = b
  | ask asks k, b => ∃ as : List Answered, as.map (·.q) = asks.map (·.q) ∧ (∀ a, a ∈ as → a.Given) ∧ (k as).Gives b

theorem gives_bind {α β : Type} {f : α → Plan β} {b : β} : ∀ {t : Plan α}, (t.bind f).Gives b →
    ∃ a, t.Gives a ∧ (f a).Gives b
  | done a, h => ⟨a, rfl, h⟩
  | ask _ _, ⟨as, h₁, h₂, h⟩ => have ⟨a, h₃, h₄⟩ := gives_bind h; ⟨a, ⟨as, h₁, h₂, h₃⟩, h₄⟩

end Plan

end Tazuna.Prove
