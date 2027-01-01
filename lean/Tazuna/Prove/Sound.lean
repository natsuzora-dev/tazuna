import Tazuna.Prove.Rounds

/-! **What the answer to a question says**, whatever the search did on the way. -/

namespace Tazuna.Prove

open Tazuna.Core Tazuna.Smt Tazuna.Ask

variable {us : Unknowns} {breaks : Env Run us.tys → Bool}

/-- **A proof**: what holds wherever a state breaks what is asked, with whatever was picked, and a glance shows that
it cannot all be true, or no model satisfies the script. -/
def Proof (us : Unknowns) (breaks : Env Run us.tys → Bool) : Prop :=
  ∃ said : Said (us.question breaks), said.clash = true ∨ Unsat said.script

/-- Where there is one, no state breaks it, of values of the unknowns' types. -/
theorem Proof.none_breaks (hn : us.Named) : Proof us breaks → ∀ e : Env Run us.tys, EnvHas e → breaks e = false
  | ⟨_, .inl h⟩ => Ask.none_breaks hn (Said.clash_sound h)
  | ⟨s, .inr h⟩ => unsat_none_breaks hn s h

/-- What a glance proves has a proof. -/
theorem proof_of_glance {said : Said (us.question breaks)} {picks : List Pick} (h : glance? said = some (.proved picks)) :
    Proof us breaks := by
  unfold glance? at h
  split at h
  · rename_i hc; exact ⟨said, .inl hc⟩
  · cases h

private theorem proof_of_settle {said : Said (us.question breaks)} {picks picks' : List Pick} {cost cost' : Cost}
    (otherwise : Option Verdict → Talk (Outcome us breaks × Cost))
    (h : (settle said picks cost otherwise).Gives (.proved picks', cost')) :
    Proof us breaks ∨ ∃ v, (otherwise v).Gives (.proved picks', cost') := by
  unfold settle at h
  split at h
  · exact .inr ⟨_, h⟩
  · obtain ⟨v, hu, h⟩ := h
    dsimp only at h
    split at h
    · exact .inl ⟨_, .inr (hu rfl)⟩
    · exact .inr ⟨_, h⟩

private theorem proof_of_looked {limits : Limits} {picks : List Pick} {cost : Cost} {said : Said (us.question breaks)}
    (h : (looked limits us breaks said).Gives (.proved picks, cost)) : Proof us breaks := by
  obtain ⟨⟨s, how⟩, _, h⟩ := Talk.gives_bind h
  have no {how : NoProof us breaks} {c : Cost} (h : (Outcome.noProof how, c) = (Outcome.proved picks, cost)) : False := nomatch h
  dsimp only at h
  split at h
  · exact (no h).elim
  · exact (proof_of_settle _ h).elim id fun ⟨_, h⟩ => (no h).elim

/-- **`proved` is a proof**, where the solver says `unsat` only of a script that no model satisfies. -/
theorem proof_of_proved {limits : Limits} {picks : List Pick} {cost : Cost} {said : Said (us.question breaks)} {led : Bool}
    (h : (prove limits us breaks said led).Gives (.proved picks, cost)) : Proof us breaks := by
  unfold prove at h
  split at h
  · exact (proof_of_settle _ h).elim id fun ⟨_, h⟩ => proof_of_looked h
  · exact proof_of_looked h

end Tazuna.Prove
