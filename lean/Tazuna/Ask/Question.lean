import Tazuna.Ask.Valid
import Tazuna.Smt.Script

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

def Unknowns.question (us : Unknowns) (breaks : Env Run us.tys → Bool) (I : Interp) (ρ : Asn) : Prop :=
  ∃ e : Env Run us.tys, EnvHas e ∧ EnvRel I ⟨0, ρ⟩ e us.shapes ∧ breaks e = true

theorem none_breaks {us : Unknowns} (hn : us.Named) {breaks : Env Run us.tys → Bool}
    (h : ∀ (I : Interp) (ρ : Asn), ¬ us.question breaks I ρ) (e : Env Run us.tys) (he : EnvHas e) : breaks e = false :=
  Bool.eq_false_iff.2 fun hb => by
    obtain ⟨I, hr⟩ := exists_reading hn he
    exact h I _ ⟨e, he, hr ⟨0, fun _ => default⟩, hb⟩

theorem unsat_none_breaks {us : Unknowns} (hn : us.Named) {breaks : Env Run us.tys → Bool} (s : Said (us.question breaks))
    (h : Unsat s.script) (e : Env Run us.tys) (he : EnvHas e) : breaks e = false :=
  none_breaks hn (s.script_sound h) e he

end Tazuna.Ask
