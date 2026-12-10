import Tazuna.Ir.Ty

/-! A type as inference sees it. Inference types a kept function a built-in takes (`Closure`, `EffectClosure`) as the
function it keeps, and a custom type by its declaration and arguments, so `erase` drops both. A kept function stays
where it is anywhere but as a function's parameter: inference never sees one there, so a type whose erasure is one
inference wrote holds kept functions only as parameters. -/

namespace Tazuna.Ir

namespace Ty

mutual
def erase : Ty → Ty
  | .int => .int
  | .str => .str
  | .bool => .bool
  | .list t => .list (erase t)
  | .tuple ts => .tuple (erases ts)
  | .fn ps r => .fn (eraseParams ps) (erase r)
  | .adt i as _ => .adt i (erases as) []
  | .param k => .param k
  | .bag t => .bag (erase t)
  | .table k v => .table (erase k) (erase v)
  | .point u => .point u
  | .span => .span
  | .id => .id
  | .dsl k as => .dsl k (erases as)
def erases : List Ty → List Ty
  | [] => []
  | t :: ts => erase t :: erases ts
def eraseParams : List Ty → List Ty
  | [] => []
  | .dsl k [u] :: ps => (if k.kept then erase u else .dsl k [erase u]) :: eraseParams ps
  | p :: ps => erase p :: eraseParams ps
end

/-- A parameter's type as inference sees it: a kept function is its function. -/
def eraseParam : Ty → Ty
  | .dsl k [u] => if k.kept then erase u else erase (.dsl k [u])
  | p => erase p

theorem erases_eq : (ts : List Ty) → erases ts = ts.map erase
  | [] => rfl
  | t :: ts => by simp [erases, erases_eq ts]

theorem eraseParams_eq : (ps : List Ty) → eraseParams ps = ps.map eraseParam
  | [] => rfl
  | .dsl k [u] :: ps => by simp [eraseParams, eraseParam, eraseParams_eq ps, erase, erases]
  | .int :: ps | .str :: ps | .bool :: ps | .list _ :: ps | .tuple _ :: ps | .fn _ _ :: ps | .adt .. :: ps
  | .param _ :: ps | .bag _ :: ps | .table _ _ :: ps | .point _ :: ps | .span :: ps | .id :: ps | .dsl _ [] :: ps
  | .dsl _ (_ :: _ :: _) :: ps => by simp [eraseParams, eraseParam, eraseParams_eq ps]

/-- Types inference sees alike are alike as parameters too. -/
theorem eraseParam_of_erase {a b : Ty} (h : erase a = erase b) : eraseParam a = eraseParam b := by
  cases a <;> cases b <;> simp [erase] at h <;> simp [eraseParam, erase, h]
  rename_i k as k' bs
  obtain ⟨rfl, h⟩ := h
  rcases as with _ | ⟨u, _ | ⟨u', us⟩⟩ <;> rcases bs with _ | ⟨w, _ | ⟨w', ws⟩⟩ <;> simp [erases] at h <;>
    simp [erase, erases, h]

mutual
/-- Whether the type holds no kept function outside its variants, as `toTy` builds types. -/
def keptFree : Ty → Bool
  | .list t | .bag t => keptFree t
  | .table k v => keptFree k && keptFree v
  | .tuple ts | .adt _ ts _ => keptFrees ts
  | .fn ps r => keptFrees ps && keptFree r
  | .dsl k ts => !k.kept && keptFrees ts
  | .int | .str | .bool | .param _ | .point _ | .span | .id => true
def keptFrees : List Ty → Bool
  | [] => true
  | t :: ts => keptFree t && keptFrees ts
end

@[simp] theorem keptFrees_iff : {ts : List Ty} → keptFrees ts = true ↔ ∀ t ∈ ts, keptFree t = true
  | [] => by simp [keptFrees]
  | t :: ts => by simp [keptFrees, keptFrees_iff]

theorem eraseParam_of_keptFree {t : Ty} (h : keptFree t = true) : eraseParam t = erase t := by
  cases t <;> simp only [eraseParam]
  rename_i k as
  match as with
  | [u] =>
    simp only [keptFree, keptFrees, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [h.1]
  | [] | _ :: _ :: _ => rfl

mutual
/-- Whether the type is one inference can write once erased: every `tazuna` type but a kept one at its arity, and a
kept function, holding one type, only as a function's parameter. -/
def surfOk : Ty → Bool
  | .list t | .bag t => surfOk t
  | .table k v => surfOk k && surfOk v
  | .tuple ts | .adt _ ts _ => surfOks ts
  | .fn ps r => paramsSurfOk ps && surfOk r
  | .dsl k ts => !k.kept && ts.length == k.decl.2.1.length && surfOks ts
  | .int | .str | .bool | .param _ | .point _ | .span | .id => true
def surfOks : List Ty → Bool
  | [] => true
  | t :: ts => surfOk t && surfOks ts
def paramsSurfOk : List Ty → Bool
  | [] => true
  | .dsl k [u] :: ps => (if k.kept then surfOk u else 1 == k.decl.2.1.length && surfOk u) && paramsSurfOk ps
  | p :: ps => surfOk p && paramsSurfOk ps
end

@[simp] theorem surfOks_iff : {ts : List Ty} → surfOks ts = true ↔ ∀ t ∈ ts, surfOk t = true
  | [] => by simp [surfOks]
  | t :: ts => by simp [surfOks, surfOks_iff]

theorem paramsSurfOk_iff : {ps : List Ty} → paramsSurfOk ps = true ↔
    ∀ p ∈ ps, surfOk p = true ∨ ∃ k u, p = .dsl k [u] ∧ k.kept = true ∧ surfOk u = true
  | [] => by simp [paramsSurfOk]
  | .dsl k [u] :: ps => by
    have ih := @paramsSurfOk_iff ps
    by_cases hk : k.kept = true
    · simp only [paramsSurfOk, hk, ite_true, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨hu, hps⟩; exact ⟨Or.inr ⟨k, u, rfl, hk, hu⟩, hps⟩
      · rintro ⟨h, hps⟩
        refine ⟨?_, hps⟩
        rcases h with h | ⟨k', u', he, -, hu⟩
        · simp [surfOk, hk] at h
        · cases he; exact hu
    · simp only [Bool.not_eq_true] at hk
      simp [paramsSurfOk, hk, ih, surfOk, surfOks]
  | .int :: ps | .str :: ps | .bool :: ps | .list _ :: ps | .tuple _ :: ps | .fn _ _ :: ps | .adt .. :: ps
  | .param _ :: ps | .bag _ :: ps | .table _ _ :: ps | .point _ :: ps | .span :: ps | .id :: ps | .dsl _ [] :: ps
  | .dsl _ (_ :: _ :: _) :: ps => by simp [paramsSurfOk, paramsSurfOk_iff]


/-- The custom type's index, arguments and variants, if it is one. -/
def adt? : Ty → Option (Nat × List Ty × List (Alt Ty))
  | .adt i as vs => some (i, as, vs)
  | _ => none

theorem eq_of_adt? {t : Ty} {x : Nat × List Ty × List (Alt Ty)} (h : t.adt? = some x) : t = .adt x.1 x.2.1 x.2.2 := by
  cases t <;> simp [adt?] at h; subst h; rfl

def fn? : Ty → Option (List Ty × Ty)
  | .fn ps r => some (ps, r)
  | _ => none

theorem eq_of_fn? {t : Ty} {x : List Ty × Ty} (h : t.fn? = some x) : t = .fn x.1 x.2 := by
  cases t <;> simp [fn?] at h; subst h; rfl

def tuple? : Ty → Option (List Ty)
  | .tuple ts => some ts
  | _ => none

theorem eq_of_tuple? {t : Ty} {ts : List Ty} (h : t.tuple? = some ts) : t = .tuple ts := by
  cases t <;> simp [tuple?] at h; subst h; rfl

theorem erase_eq_fn {t : Ty} {ps : List Ty} {r : Ty} (h : erase t = .fn ps r) :
    ∃ ps' r', t = .fn ps' r' ∧ eraseParams ps' = ps ∧ erase r' = r := by
  cases t <;> simp [erase] at h; exact ⟨_, _, rfl, h.1, h.2⟩

theorem erase_eq_tuple {t : Ty} {ts : List Ty} (h : erase t = .tuple ts) : ∃ ts', t = .tuple ts' ∧ erases ts' = ts := by
  cases t <;> simp [erase] at h; exact ⟨_, rfl, h⟩

theorem erase_eq_adt {t : Ty} {i : Nat} {as : List Ty} (h : erase t = .adt i as []) :
    ∃ as' vs, t = .adt i as' vs ∧ erases as' = as := by
  cases t <;> simp [erase] at h; exact ⟨_, _, by rw [h.1], h.2⟩

theorem erase_eq_int {t : Ty} (h : erase t = .int) : t = .int := by cases t <;> simp [erase] at h ⊢
theorem erase_eq_str {t : Ty} (h : erase t = .str) : t = .str := by cases t <;> simp [erase] at h ⊢
theorem erase_eq_bool {t : Ty} (h : erase t = .bool) : t = .bool := by cases t <;> simp [erase] at h ⊢

end Ty

end Tazuna.Ir
