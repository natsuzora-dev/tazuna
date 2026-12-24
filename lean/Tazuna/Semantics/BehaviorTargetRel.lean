import Tazuna.Semantics.BehaviorTarget
import Tazuna.Semantics.StepShift
import Tazuna.Semantics.UsesRel

/-! Related steps on related inputs reach the same behavior targets. -/

namespace Tazuna.Ir

open Step

variable {T T' : Program}

theorem altIndex_cast {vs ws : List (Alt Ty)} (h : vs = ws) (x : (Ty.semAltsWith Dsl.base T vs).1) :
    altIndex ws (cast (congrArg (fun vs => (Ty.semAltsWith Dsl.base T vs).1) h) x) = altIndex vs x := by
  subst h; rfl

theorem altIndex_rel {P : ValRen} : (vs : List (Alt Ty)) → {x : (Ty.semAltsWith Dsl.base T vs).1} →
    {y : (Ty.semAltsWith Dsl.base T' vs).1} → Alts.Rel2 (fun _ a b => Ty.relsWith (Dsl.rel0 P) P _ a b) x y → altIndex vs x = altIndex vs y
  | [], x, _, _ => nomatch x
  | _ :: _, .inl _, .inl _, _ => rfl
  | _ :: vs, .inr _, .inr _, h => congrArg (· + 1) (altIndex_rel vs h)
  | _ :: _, .inl _, .inr _, h | _ :: _, .inr _, .inl _, h => h.elim

theorem variantOf_rel {P : ValRen} : (t : Ty) → {x : t.den0 T} → {y : t.den0 T'} → Ty.rel0 P t x y → variantOf t x = variantOf t y
  | .adt i args, x, y, h => by
    obtain ⟨e, h⟩ := (Ty.relWith.eq_def ..).mp h
    have h := (altIndex_rel _ h).trans (altIndex_cast e (Adt.toAlts y))
    simp only [variantOf, h]
    exact congrArg (fun vs => variantName vs _) e.symm
  | .bool, _, _, h => congrArg (fun b => variantName Ty.boolAlts (cond b 0 1)) (toBool_rel h)
  | .list _, _, _, _ | .bag _, _, _, _ | .table .., _, _, _ | .tuple _, _, _, _ | .int, _, _, _ | .str, _, _, _
  | .span, _, _, _ | .fn .., _, _, _ | .param _, _, _, _ | .point _, _, _, _ | .id, _, _, _ | .dsl .., _, _, _ => rfl

theorem WireVal.Rel.variantOf {R : ValRen} {w : WireVal T} {w' : WireVal T'} (h : WireVal.Rel R w w') : variantOf w.1 w.2 = Ir.variantOf w'.1 w'.2 := by
  cases h with | mk h => exact variantOf_rel _ h

theorem CommandEntry.Rel.name {R : ValRen} {d e : Ty} {s : Side} {x : CommandEntry T d e s} {y : CommandEntry T' d e s} (h : x.Rel R y) : x.name = y.name := by
  cases h; rfl

theorem QueryEntry.Rel.name {R : ValRen} {d : Ty} {s : Side} {x : QueryEntry T d s} {y : QueryEntry T' d s} (h : x.Rel R y) : x.name = y.name := by
  cases h; rfl

variable {τ : ServiceTys} {b : ServiceBody T (SubscriptionV T String) Nat τ} {b' : ServiceBody T' (SubscriptionV T' String) Nat τ}
  {ds : List (String × ExternalHandle)} {R : Renaming} {now now' : Int} {x : Input ⟨⟨τ, b⟩, ds⟩} {x' : Input ⟨⟨τ, b'⟩, ds⟩}

theorem responseClasses_rel (hx : Step.Input.Rel R now now' x x') : {o : Outcome T} → {o' : Outcome T'} → Outcome.Renaming R o o' →
    responseClasses ⟨⟨τ, b⟩, ds⟩ x o = responseClasses ⟨⟨τ, b'⟩, ds⟩ x' o' := by
  intro o o' ho
  cases hx with
  | command h =>
    have hn := h.name
    unfold responseClasses
    match o, o', ho with
    | .accepted, .accepted, _ => exact congrArg (fun n => [BehaviorTarget.accepted n]) hn
    | .halted (.rejected _), .halted (.rejected _), ho =>
      have hv := WireVal.Rel.variantOf ho
      dsimp only
      rw [hn, hv]
    | .halted (.invalid _), .halted (.invalid w), rfl =>
      cases w with
      | callers => exact congrArg (fun n => [BehaviorTarget.invalidCallers .command n]) hn
      | rules rs => exact congrArg (fun n => rs.map (BehaviorTarget.invalidRules .command n)) hn
    | .halted (.resolved _), .halted (.resolved _), _ | .halted (.notEnabled _), .halted (.notEnabled _), _
    | .halted (.fault _), .halted (.fault _), _ => rfl
  | query h =>
    have hn := h.name
    unfold responseClasses
    match o, o', ho with
    | .halted (.resolved _), .halted (.resolved _), _ => exact congrArg (fun n => [BehaviorTarget.resolved n]) hn
    | .halted (.invalid _), .halted (.invalid w), rfl =>
      cases w with
      | callers => exact congrArg (fun n => [BehaviorTarget.invalidCallers .query n]) hn
      | rules rs => exact congrArg (fun n => rs.map (BehaviorTarget.invalidRules .query n)) hn
    | .accepted, .accepted, _ | .halted (.rejected _), .halted (.rejected _), _ | .halted (.notEnabled _), .halted (.notEnabled _), _
    | .halted (.fault _), .halted (.fault _), _ => rfl
  | _ => rfl

theorem classes_rel {r : Stepped ⟨⟨τ, b⟩, ds⟩} {r' : Stepped ⟨⟨τ, b'⟩, ds⟩} (hx : Step.Input.Rel R now now' x x') (hr : SteppedBut R [] r r') :
    classes ⟨⟨τ, b⟩, ds⟩ x r = classes ⟨⟨τ, b'⟩, ds⟩ x' r' := by
  have hw : x.wraps = x'.wraps := by cases hx <;> rfl
  have he : Forall2 (Ty.rel0 R.ctr τ.event) (x.shownEvents r.events) (x'.shownEvents r'.events) := by
    unfold Input.shownEvents
    rw [hw]
    split
    · exact forall2_drop 1 hr.events
    · exact hr.events
  unfold classes
  rw [responseClasses_rel hx hr.outcome]
  refine congr (congrArg _ (congrArg _ (forall2_eq (forall2_map2 (fun _ _ h => congrArg BehaviorTarget.event (variantOf_rel _ h)) he)))) ?_
  exact forall2_eq (forall2_map2 (fun o o' h => by rw [h.2.1, h.2.2.1]) hr.out)

end Tazuna.Ir
