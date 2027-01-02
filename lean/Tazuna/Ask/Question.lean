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

theorem unsat_none_breaks {us : Unknowns} (hn : us.Named) {L : Type} [BEq L] {breaks : (L → Bool) → Env Run us.tys → Bool}
    (s : Said fun K => us.question (breaks K)) {uses : List L} (h : Unsat (s.only uses).script) (e : Env Run us.tys)
    (he : EnvHas e) : breaks uses.contains e = false :=
  none_breaks hn (s.only_sound h) e he

end Tazuna.Ask
