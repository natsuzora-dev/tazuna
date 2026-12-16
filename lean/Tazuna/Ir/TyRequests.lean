import Tazuna.Ir.TyFold

/-! Every `RequestClosure` a type holds keeps a function whose result no instantiation makes structure-free. Only primitives'
signatures write the type, and each returns requests there; instantiation and the type table keep it. -/

namespace Tazuna.Ir

namespace Ty

def neverStructureFree : Ty → Bool
  | .dsl k _ => k != .fresh
  | .list t | .bag t => neverStructureFree t
  | _ => false

def requestArgs : List Ty → Bool
  | [.fn _ r] => r.neverStructureFree
  | _ => false

mutual
def requestsOk : Ty → Bool
  | .dsl k ts => (k != .requestClosure || requestArgs ts) && requestsOks ts
  | .adt _ ts => requestsOks ts
  | .list t | .bag t => requestsOk t
  | .tuple ts => requestsOks ts
  | .fn ps r => requestsOks ps && requestsOk r
  | .table k v => requestsOk k && requestsOk v
  | .int | .str | .bool | .param _ | .point _ | .span | .id => true
def requestsOks : List Ty → Bool
  | [] => true
  | t :: ts => requestsOk t && requestsOks ts
end

def requestsOkFields : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: fs => requestsOk t && requestsOkFields fs

def requestsOkss : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, fs⟩ :: vs => requestsOkFields fs && requestsOkss vs

@[simp] theorem requestsOks_iff : {ts : List Ty} → requestsOks ts = true ↔ ∀ t ∈ ts, requestsOk t = true
  | [] => by simp [requestsOks]
  | t :: ts => by simp [requestsOks, requestsOks_iff]

theorem isStructureFree_of_neverStructureFree {T : List TypeDecl} : {r : Ty} → r.neverStructureFree = true →
    r.isStructureFree T = false
  | .list t, h | .bag t, h => by
    simp only [neverStructureFree, isStructureFree_list, isStructureFree_bag] at h ⊢
    exact isStructureFree_of_neverStructureFree h
  | .dsl _ _, h => by simp_all [neverStructureFree]
  | .int, h | .str, h | .bool, h | .param _, h | .point _, h | .span, h | .id, h | .tuple _, h | .fn _ _, h
  | .adt .., h | .table .., h => by simp [neverStructureFree] at h

theorem neverStructureFree_inst {args : List Ty} : {r : Ty} → r.neverStructureFree = true → (inst args r).neverStructureFree = true
  | .list t, h | .bag t, h => by simp only [neverStructureFree, inst] at h ⊢; exact neverStructureFree_inst h
  | .dsl _ _, h => by simp_all [neverStructureFree, inst]
  | .int, h | .str, h | .bool, h | .param _, h | .point _, h | .span, h | .id, h | .tuple _, h | .fn _ _, h
  | .adt .., h | .table .., h => by simp [neverStructureFree] at h

theorem requestArgs_insts {args ts : List Ty} (h : requestArgs ts = true) : requestArgs (insts args ts) = true := by
  match ts, h with
  | [.fn _ r], h => simpa [requestArgs, insts, inst] using neverStructureFree_inst (args := args) (by simpa [requestArgs] using h)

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
  | .adt i ts, h => by
    simp only [inst, requestsOk] at h ⊢
    exact requestsOks_inst ha ts h
  | .table k v, h => by
    simp only [inst, requestsOk, Bool.and_eq_true] at h ⊢
    exact ⟨requestsOk_inst ha k h.1, requestsOk_inst ha v h.2⟩
theorem requestsOks_inst {args : List Ty} (ha : ∀ a ∈ args, requestsOk a = true) : (ts : List Ty) →
    requestsOks ts = true → requestsOks (insts args ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [insts, requestsOks, Bool.and_eq_true] at h ⊢
    exact ⟨requestsOk_inst ha t h.1, requestsOks_inst ha ts h.2⟩
end

end Ty

end Tazuna.Ir
