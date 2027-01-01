import Tazuna.Prove.Answer

/-! What a search says to a solver, as a value: the search is a function of the answers and touches
nothing. Whoever runs it holds the solver. -/

namespace Tazuna.Prove

open Tazuna.Smt

inductive Talk (α : Type) where
  | done (a : α)
  /-- Lines for the solver, and what to do with all it prints. Nothing it says to these is believed. -/
  | ask (lines : String) (next : String → Talk α)
  /-- The one question whose answer is believed, where it is `unsat`: what a solver that knows of nothing else says
  to this script. -/
  | settle (cs : List Command) (t : String) (h : text cs = some t) (next : Option Verdict → Talk α)

namespace Talk

def bind {α β : Type} : Talk α → (α → Talk β) → Talk β
  | done a, f => f a
  | ask t k, f => .ask t fun s => (k s).bind f
  | settle cs t h k, f => .settle cs t h fun b => (k b).bind f

instance : Monad Talk where
  pure := .done
  bind := bind

/-- What it may end with, where the solver says `unsat` only of a script that is. -/
def Gives {α : Type} : Talk α → α → Prop
  | done a, b => a = b
  | ask _ k, b => ∃ s, (k s).Gives b
  | settle cs _ _ k, b => ∃ r, (r = some .unsat → Unsat cs) ∧ (k r).Gives b

theorem gives_bind {α β : Type} {f : α → Talk β} {b : β} : ∀ {t : Talk α}, (t.bind f).Gives b →
    ∃ a, t.Gives a ∧ (f a).Gives b
  | done a, h => ⟨a, rfl, h⟩
  | ask _ _, ⟨s, h⟩ => have ⟨a, h₁, h₂⟩ := gives_bind h; ⟨a, ⟨s, h₁⟩, h₂⟩
  | settle .., ⟨r, hr, h⟩ => have ⟨a, h₁, h₂⟩ := gives_bind h; ⟨a, ⟨r, hr, h₁⟩, h₂⟩

end Talk

end Tazuna.Prove
