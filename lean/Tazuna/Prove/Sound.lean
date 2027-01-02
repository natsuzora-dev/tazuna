import Tazuna.Prove.Prove

/-! **What the answer to a question says**, whatever the search did on the way. -/

namespace Tazuna.Prove

open Tazuna.Core Tazuna.Meaning Tazuna.Questions Tazuna.Smt Tazuna.Ask

variable {q : Question} {uses : List Label}

/-- **A proof that used no rule but these**: with only these kept, and whatever was picked, a glance shows that what a
state that breaks it would make true cannot all be true, or no model satisfies the script. -/
def Proof (q : Question) (uses : List Label) : Prop :=
  ∃ said : SaidOf q, said.clash = some uses ∨ Unsat (said.only uses).script

/-- With a proof, what should follow does wherever these rules hold. -/
theorem Proof.is_true (hn : q.us.Named) (h : Proof q uses) : q.TrueOf (.rule · ∈ uses) := by
  refine Question.true_of_none_breaks ?_
  obtain ⟨s, h | h⟩ := h
  · exact none_breaks hn (Said.clash_sound h)
  · exact unsat_none_breaks hn s h

variable {left : List RuleOf} {picks : List Pick} {limits : Limits} {cost : Cost} {said : SaidOf q}

theorem proof_of_glance (h : glance? (left := left) said = some (.proved uses picks)) : Proof q uses := by
  obtain ⟨_, hc, he⟩ := Option.map_eq_some_iff.1 h
  cases he; exact ⟨said, .inl hc⟩

private theorem proof_of_settle {used : List Label} {picked : List Pick}
    (h : (settle (left := left) limits said used picked).Gives (.proved uses picks)) : Proof q uses := by
  unfold settle at h
  split at h
  · cases (show _ = _ from h)
  · obtain ⟨v, hu, h⟩ := h
    dsimp only at h
    split at h
    · cases (show _ = _ from h); exact ⟨_, .inr (hu rfl)⟩
    · cases (show _ = _ from h)

private theorem proof_of_look (h : (look (left := left) limits said).Gives (.proved uses picks, cost)) : Proof q uses := by
  obtain ⟨_, _, h⟩ := Talk.gives_bind h
  obtain ⟨⟨s, how⟩, _, h⟩ := Talk.gives_bind h
  dsimp only at h
  split at h
  · cases (show _ = _ from h)
  · obtain ⟨_, _, h⟩ := Talk.gives_bind h
    obtain ⟨_, h1, h⟩ := Talk.gives_bind h
    cases (show _ = _ from h)
    exact proof_of_settle h1

/-- **`proved` is a proof**, where the solver says `unsat` only of a script that no model satisfies. -/
theorem proof_of_proved (h : (prove (left := left) limits said).Gives (.proved uses picks, cost)) : Proof q uses := by
  unfold prove at h
  dsimp only at h
  split at h
  · obtain ⟨found, h1, h⟩ := Talk.gives_bind h
    split at h
    · exact proof_of_look h
    · obtain rfl : found = _ := h; exact proof_of_look h1
  · exact proof_of_look h

end Tazuna.Prove
