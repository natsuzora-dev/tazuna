import Tazuna.Ask.Valid
import Tazuna.Smt.Script

/-! **From a solver's answer to the spec.** A question asks whether some state breaks something, which is a function that is
run on it. Its script is what a solver is given, and its `unsat` is enough: this file
joins the two halves, what a script says of its formulas and what the formulas say of the runs. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

/-- This reading is one of a state that breaks what is asked. What a script says has to hold in each of these, whatever
formulas it says it with. -/
def Unknowns.question (us : Unknowns) (breaks : Env Run us.tys → Bool) (I : Interp) (ρ : Asn) : Prop :=
  ∃ e : Env Run us.tys, EnvHas e ∧ EnvRel I ⟨0, ρ⟩ e us.shapes ∧ breaks e = true

/-- Where no reading is one, no state breaks it, of values of the unknowns' types. -/
theorem none_breaks {us : Unknowns} (hn : us.Named) {breaks : Env Run us.tys → Bool}
    (h : ∀ (I : Interp) (ρ : Asn), ¬ us.question breaks I ρ) (e : Env Run us.tys) (he : EnvHas e) : breaks e = false :=
  Bool.eq_false_iff.2 fun hb => by
    obtain ⟨I, hr⟩ := exists_reading hn he
    exact h I _ ⟨e, he, hr ⟨0, fun _ => default⟩, hb⟩

/-- **A solver's `unsat` is a proof**, for any unknowns and whatever is asked of them, whatever was picked: where no
model satisfies the script. -/
theorem unsat_none_breaks {us : Unknowns} (hn : us.Named) {breaks : Env Run us.tys → Bool} (s : Said (us.question breaks))
    (h : Unsat s.script) (e : Env Run us.tys) (he : EnvHas e) : breaks e = false :=
  none_breaks hn (s.script_sound h) e he

end Tazuna.Ask
