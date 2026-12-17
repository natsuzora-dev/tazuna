import Tazuna.Smt.Step
import Tazuna.Smt.Like

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem fwd_encodeAdmit {i c : Ty} (hi : i.termCoded = true) (hc : c.termCoded = true) {validates : RulesCode L i}
    (callers : List (Term (L.sort c))) (caller caller' : Term (L.sort c))
    (payload payload' : Term (L.sort i)) :
    Fwd (fun _ _ => True) (encodeAdmit L T hi hc validates callers caller payload)
      (encodeAdmit L T hi hc validates callers caller' payload') := by
  unfold encodeAdmit
  exact fwd_bind (fwd_mapM (R := Eq) (R' := fun _ _ => True) (fun _ _ hk => hk ▸ fwd_eqCode)
    (forall2_refl (fun _ => rfl) _)) fun _ _ _ =>
    fwd_ok trivial

theorem fwd_encodeCommandWith {v : ServiceV T} (P : List (AnySite T)) (lf : LayoutFacts v)
    (senv : ServiceEnv L P v lf) (events events' : EventsFn L v lf) (finish finish' : FinishFn L v lf)
    (x : CommandV T v.data v.event v.caller) (hx : x ∈ v.commands)
    (ce : CommandEnv L v x) {S S' : SymState L v}
    (caller caller' : Term (L.sort v.caller)) (payload payload' : Term (L.sort x.payload)) :
    Fwd (fun _ _ => True) (encodeCommandWith L P v lf senv events finish x hx ce S caller payload)
      (encodeCommandWith L P v lf senv events' finish' x hx ce S' caller' payload') := by
  unfold encodeCommandWith
  exact fwd_bind (fwd_encodeAdmit _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_encodeQuery {c : Ty} (hct : c.termCoded = true) (q : QueryV T v.data c)
    (C : Found L (Ty.queryContext v.data c q.payload)) (hq : q.payload.termCoded = true ∧ q.result.termCoded = true)
    (qe : QueryEnv L q)
    (S S' : SymState L v) (caller caller' : Term (L.sort c))
    (payload payload' : Term (L.sort q.payload)) :
    Fwd (fun _ _ => True) (encodeQuery L hct q C hq qe S caller payload)
      (encodeQuery L hct q C hq qe S' caller' payload') := by
  unfold encodeQuery
  exact fwd_bind (fwd_encodeAdmit _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

/-- The two inputs are of one input kind, at the same pending slot, and differ at most in their terms. -/
def SymInput.Same {lf : LayoutFacts v} {n : Nat} : SymInput L v lf n → SymInput L v lf n → Prop
  | .command i .., .command i' .. => i = i'
  | .query i .., .query i' .. => i = i'
  | .event i _, .event i' _ => i = i'
  | .response k j .., .response k' j' .. => k = k' ∧ j = j'
  | .clock _, .clock _ => True
  | .timer j _, .timer j' _ => j = j'
  | _, _ => False

theorem SymInput.same_refl {lf : LayoutFacts v} {n : Nat} (inp : SymInput L v lf n) : inp.Same inp := by
  cases inp <;> simp [SymInput.Same]

theorem encodeStepWith_like {lf : LayoutFacts v} (P : List (AnySite T)) (senv : ServiceEnv L P v lf) (parts parts' : StepParts L v lf)
    {S S' : SymState L v} {inp inp' : SymInput L v lf senv.nT} (hs : inp.Same inp') :
    Fwd (fun _ _ => True) (encodeStepWith L P v senv parts S inp) (encodeStepWith L P v senv parts' S' inp') := by
  unfold encodeStepWith
  cases inp <;> cases inp' <;> simp only [SymInput.Same] at hs
  case command.command i caller payload i' caller' payload' =>
    obtain rfl : i = i' := hs
    exact fwd_bind (fwd_encodeCommandWith P _ senv _ _ _ _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  case query.query i caller payload i' caller' payload' =>
    obtain rfl : i = i' := hs
    exact fwd_bind (fwd_encodeQuery _ _ _ _ _ S S' _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_ok trivial
  all_goals exact fwd_ok trivial

theorem encodeStep_like {lf : LayoutFacts v} (P : List (AnySite T)) (senv : ServiceEnv L P v lf) {S S' : SymState L v}
    {inp inp' : SymInput L v lf senv.nT} (hs : inp.Same inp') :
    Fwd (fun _ _ => True) (encodeStep L P v senv S inp) (encodeStep L P v senv S' inp') :=
  encodeStepWith_like P senv _ _ hs

end

end Tazuna.Smt
