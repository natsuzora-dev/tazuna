import Tazuna.Ir.Ty

/-! Every `EffectClosure` a type holds keeps a function whose result no instantiation makes data. Only primitives'
signatures write the type, and each returns effects there; instantiation and the type table keep it. -/

namespace Tazuna.Ir

namespace Ty

/-- Whether a type is one no instantiation makes data: a `tazuna` type other than `Fresh`, or a list or bag of one. -/
def neverData : Ty → Bool
  | .dsl k _ => k != .fresh
  | .list t | .bag t => neverData t
  | _ => false

/-- What a kept function returning effects is written with: one function whose result is never data. -/
def effectArgs : List Ty → Bool
  | [.fn _ r] => r.neverData
  | _ => false

mutual
/-- Whether every `EffectClosure` the type holds keeps a function whose result is never data. -/
def effectsOk : Ty → Bool
  | .dsl k ts => (k != .effectClosure || effectArgs ts) && effectsOks ts
  | .adt _ ts vs => effectsOks ts && effectsOkss vs
  | .list t | .bag t => effectsOk t
  | .tuple ts => effectsOks ts
  | .fn ps r => effectsOks ps && effectsOk r
  | .table k v => effectsOk k && effectsOk v
  | .int | .str | .bool | .param _ | .point _ | .span | .id => true
def effectsOks : List Ty → Bool
  | [] => true
  | t :: ts => effectsOk t && effectsOks ts
def effectsOkss : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, fs⟩ :: vs => effectsOkFields fs && effectsOkss vs
def effectsOkFields : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: fs => effectsOk t && effectsOkFields fs
end

@[simp] theorem effectsOks_iff : {ts : List Ty} → effectsOks ts = true ↔ ∀ t ∈ ts, effectsOk t = true
  | [] => by simp [effectsOks]
  | t :: ts => by simp [effectsOks, effectsOks_iff]

@[simp] theorem effectsOkFields_iff : {fs : List (Field Ty)} →
    effectsOkFields fs = true ↔ ∀ f ∈ fs, effectsOk f.ty = true
  | [] => by simp [effectsOkFields]
  | ⟨_, t⟩ :: fs => by simp [effectsOkFields, effectsOkFields_iff]

@[simp] theorem effectsOkss_iff : {vs : List (Alt Ty)} →
    effectsOkss vs = true ↔ ∀ a ∈ vs, ∀ t ∈ a.tys, effectsOk t = true
  | [] => by simp [effectsOkss]
  | ⟨_, fs⟩ :: vs => by simp [effectsOkss, effectsOkss_iff, Alt.tys]

theorem isData_of_neverData : {r : Ty} → r.neverData = true → r.isData = false
  | .list t, h | .bag t, h => by simp only [neverData, isData] at h ⊢; exact isData_of_neverData h
  | .dsl _ _, h => by simp_all [neverData, isData]
  | .int, h | .str, h | .bool, h | .param _, h | .point _, h | .span, h | .id, h | .tuple _, h | .fn _ _, h
  | .adt .., h | .table .., h => by simp [neverData] at h

theorem neverData_inst {args : List Ty} : {r : Ty} → r.neverData = true → (inst args r).neverData = true
  | .list t, h | .bag t, h => by simp only [neverData, inst] at h ⊢; exact neverData_inst h
  | .dsl _ _, h => by simp_all [neverData, inst]
  | .int, h | .str, h | .bool, h | .param _, h | .point _, h | .span, h | .id, h | .tuple _, h | .fn _ _, h
  | .adt .., h | .table .., h => by simp [neverData] at h

theorem effectArgs_insts {args ts : List Ty} (h : effectArgs ts = true) : effectArgs (insts args ts) = true := by
  match ts, h with
  | [.fn _ r], h => simpa [effectArgs, insts, inst] using neverData_inst (args := args) (by simpa [effectArgs] using h)

mutual
theorem effectsOk_inst {args : List Ty} (ha : ∀ a ∈ args, effectsOk a = true) : (t : Ty) → effectsOk t = true →
    effectsOk (inst args t) = true
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .span, _ | .id, _ => rfl
  | .param k, _ => by
    simp only [inst]
    cases h : args[k]? with
    | none => rfl
    | some a => exact ha a (List.mem_of_getElem? h)
  | .list t, h | .bag t, h => by simp only [inst, effectsOk] at h ⊢; exact effectsOk_inst ha t h
  | .tuple ts, h => by simp only [inst, effectsOk] at h ⊢; exact effectsOks_inst ha ts h
  | .dsl k ts, h => by
    simp only [inst, effectsOk, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨h.1.imp (fun x => x) effectArgs_insts, effectsOks_inst ha ts h.2⟩
  | .fn ps r, h => by
    simp only [inst, effectsOk, Bool.and_eq_true] at h ⊢
    exact ⟨effectsOks_inst ha ps h.1, effectsOk_inst ha r h.2⟩
  | .adt i ts vs, h => by
    simp only [inst, effectsOk, Bool.and_eq_true] at h ⊢
    exact ⟨effectsOks_inst ha ts h.1, effectsOkss_inst ha vs h.2⟩
  | .table k v, h => by
    simp only [inst, effectsOk, Bool.and_eq_true] at h ⊢
    exact ⟨effectsOk_inst ha k h.1, effectsOk_inst ha v h.2⟩
theorem effectsOks_inst {args : List Ty} (ha : ∀ a ∈ args, effectsOk a = true) : (ts : List Ty) →
    effectsOks ts = true → effectsOks (insts args ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [insts, effectsOks, Bool.and_eq_true] at h ⊢
    exact ⟨effectsOk_inst ha t h.1, effectsOks_inst ha ts h.2⟩
theorem effectsOkss_inst {args : List Ty} (ha : ∀ a ∈ args, effectsOk a = true) : (vs : List (Alt Ty)) →
    effectsOkss vs = true → effectsOkss (instss args vs) = true
  | [], _ => rfl
  | ⟨_, fs⟩ :: vs, h => by
    simp only [instss, effectsOkss, Bool.and_eq_true] at h ⊢
    exact ⟨effectsOkFields_inst ha fs h.1, effectsOkss_inst ha vs h.2⟩
theorem effectsOkFields_inst {args : List Ty} (ha : ∀ a ∈ args, effectsOk a = true) : (fs : List (Field Ty)) →
    effectsOkFields fs = true → effectsOkFields (instFields args fs) = true
  | [], _ => rfl
  | ⟨_, t⟩ :: fs, h => by
    simp only [instFields, effectsOkFields, Bool.and_eq_true] at h ⊢
    exact ⟨effectsOk_inst ha t h.1, effectsOkFields_inst ha fs h.2⟩
end

end Ty

end Tazuna.Ir
