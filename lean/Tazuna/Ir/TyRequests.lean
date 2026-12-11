import Tazuna.Ir.Ty

/-! Every `RequestClosure` a type holds keeps a function whose result no instantiation makes data. Only primitives'
signatures write the type, and each returns requests there; instantiation and the type table keep it. -/

namespace Tazuna.Ir

namespace Ty

/-- Whether a type is one no instantiation makes data: a `tazuna` type other than `Fresh`, or a list or bag of one. -/
def neverData : Ty → Bool
  | .dsl k _ => k != .fresh
  | .list t | .bag t => neverData t
  | _ => false

/-- What a kept function returning requests is written with: one function whose result is never data. -/
def requestArgs : List Ty → Bool
  | [.fn _ r] => r.neverData
  | _ => false

mutual
/-- Whether every `RequestClosure` the type holds keeps a function whose result is never data. -/
def requestsOk : Ty → Bool
  | .dsl k ts => (k != .requestClosure || requestArgs ts) && requestsOks ts
  | .adt _ ts vs => requestsOks ts && requestsOkss vs
  | .list t | .bag t => requestsOk t
  | .tuple ts => requestsOks ts
  | .fn ps r => requestsOks ps && requestsOk r
  | .table k v => requestsOk k && requestsOk v
  | .int | .str | .bool | .param _ | .point _ | .span | .id => true
def requestsOks : List Ty → Bool
  | [] => true
  | t :: ts => requestsOk t && requestsOks ts
def requestsOkss : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, fs⟩ :: vs => requestsOkFields fs && requestsOkss vs
def requestsOkFields : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: fs => requestsOk t && requestsOkFields fs
end

@[simp] theorem requestsOks_iff : {ts : List Ty} → requestsOks ts = true ↔ ∀ t ∈ ts, requestsOk t = true
  | [] => by simp [requestsOks]
  | t :: ts => by simp [requestsOks, requestsOks_iff]

@[simp] theorem requestsOkFields_iff : {fs : List (Field Ty)} →
    requestsOkFields fs = true ↔ ∀ f ∈ fs, requestsOk f.ty = true
  | [] => by simp [requestsOkFields]
  | ⟨_, t⟩ :: fs => by simp [requestsOkFields, requestsOkFields_iff]

@[simp] theorem requestsOkss_iff : {vs : List (Alt Ty)} →
    requestsOkss vs = true ↔ ∀ a ∈ vs, ∀ t ∈ a.tys, requestsOk t = true
  | [] => by simp [requestsOkss]
  | ⟨_, fs⟩ :: vs => by simp [requestsOkss, requestsOkss_iff, Alt.tys]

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

theorem requestArgs_insts {args ts : List Ty} (h : requestArgs ts = true) : requestArgs (insts args ts) = true := by
  match ts, h with
  | [.fn _ r], h => simpa [requestArgs, insts, inst] using neverData_inst (args := args) (by simpa [requestArgs] using h)

mutual
theorem requestsOk_inst {args : List Ty} (ha : ∀ a ∈ args, requestsOk a = true) : (t : Ty) → requestsOk t = true →
    requestsOk (inst args t) = true
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .span, _ | .id, _ => rfl
  | .param k, _ => by
    simp only [inst]
    cases h : args[k]? with
    | none => rfl
    | some a => exact ha a (List.mem_of_getElem? h)
  | .list t, h | .bag t, h => by simp only [inst, requestsOk] at h ⊢; exact requestsOk_inst ha t h
  | .tuple ts, h => by simp only [inst, requestsOk] at h ⊢; exact requestsOks_inst ha ts h
  | .dsl k ts, h => by
    simp only [inst, requestsOk, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨h.1.imp (fun x => x) requestArgs_insts, requestsOks_inst ha ts h.2⟩
  | .fn ps r, h => by
    simp only [inst, requestsOk, Bool.and_eq_true] at h ⊢
    exact ⟨requestsOks_inst ha ps h.1, requestsOk_inst ha r h.2⟩
  | .adt i ts vs, h => by
    simp only [inst, requestsOk, Bool.and_eq_true] at h ⊢
    exact ⟨requestsOks_inst ha ts h.1, requestsOkss_inst ha vs h.2⟩
  | .table k v, h => by
    simp only [inst, requestsOk, Bool.and_eq_true] at h ⊢
    exact ⟨requestsOk_inst ha k h.1, requestsOk_inst ha v h.2⟩
theorem requestsOks_inst {args : List Ty} (ha : ∀ a ∈ args, requestsOk a = true) : (ts : List Ty) →
    requestsOks ts = true → requestsOks (insts args ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [insts, requestsOks, Bool.and_eq_true] at h ⊢
    exact ⟨requestsOk_inst ha t h.1, requestsOks_inst ha ts h.2⟩
theorem requestsOkss_inst {args : List Ty} (ha : ∀ a ∈ args, requestsOk a = true) : (vs : List (Alt Ty)) →
    requestsOkss vs = true → requestsOkss (instss args vs) = true
  | [], _ => rfl
  | ⟨_, fs⟩ :: vs, h => by
    simp only [instss, requestsOkss, Bool.and_eq_true] at h ⊢
    exact ⟨requestsOkFields_inst ha fs h.1, requestsOkss_inst ha vs h.2⟩
theorem requestsOkFields_inst {args : List Ty} (ha : ∀ a ∈ args, requestsOk a = true) : (fs : List (Field Ty)) →
    requestsOkFields fs = true → requestsOkFields (instFields args fs) = true
  | [], _ => rfl
  | ⟨_, t⟩ :: fs, h => by
    simp only [instFields, requestsOkFields, Bool.and_eq_true] at h ⊢
    exact ⟨requestsOk_inst ha t h.1, requestsOkFields_inst ha fs h.2⟩
end

end Ty

end Tazuna.Ir
