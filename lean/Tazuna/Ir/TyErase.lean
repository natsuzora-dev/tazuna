import Tazuna.Ir.Ty

/-! A type as inference sees it. Inference types a kept function a built-in takes (`Closure`, `RequestClosure`) as the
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

/-- Whether a parameter holds no kept function but for being one: a kept function's own function holds none. -/
def paramFree : Ty → Bool
  | .dsl k [u] => if k.kept then keptFree u else keptFree (.dsl k [u])
  | p => keptFree p

/-- Whether the type holds kept functions only as its parameters when it is a function, as a built-in's type does, and
none when it is not. -/
def headFree : Ty → Bool
  | .fn ps r => ps.all paramFree && keptFree r
  | t => keptFree t

theorem paramFree_of_keptFree {t : Ty} (h : keptFree t = true) : paramFree t = true := by
  cases t <;> simp only [paramFree] <;> try exact h
  rename_i k as
  match as with
  | [u] =>
    simp only [keptFree, keptFrees, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [h.1, keptFree, keptFrees, h.2]
  | [] | _ :: _ :: _ => exact h

theorem headFree_of_keptFree {t : Ty} (h : keptFree t = true) : headFree t = true := by
  cases t <;> simp only [headFree] <;> try exact h
  simp only [keptFree, Bool.and_eq_true, keptFrees_iff] at h
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun p hp => paramFree_of_keptFree (h.1 p hp), h.2⟩

mutual
theorem keptFree_inst {args : List Ty} (ha : ∀ a ∈ args, keptFree a = true) : (t : Ty) → keptFree t = true →
    keptFree (inst args t) = true
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .span, _ | .id, _ => rfl
  | .param k, _ => by
    simp only [inst]
    cases h : args[k]? with
    | none => rfl
    | some a => exact ha a (List.mem_of_getElem? h)
  | .list t, h | .bag t, h => by simp only [inst, keptFree] at h ⊢; exact keptFree_inst ha t h
  | .table a b, h => by
    simp only [inst, keptFree, Bool.and_eq_true] at h ⊢; exact ⟨keptFree_inst ha a h.1, keptFree_inst ha b h.2⟩
  | .tuple ts, h | .adt _ ts _, h => by simp only [inst, keptFree] at h ⊢; exact keptFrees_inst ha ts h
  | .fn ps r, h => by
    simp only [inst, keptFree, Bool.and_eq_true] at h ⊢; exact ⟨keptFrees_inst ha ps h.1, keptFree_inst ha r h.2⟩
  | .dsl k ts, h => by
    simp only [inst, keptFree, Bool.and_eq_true] at h ⊢; exact ⟨h.1, keptFrees_inst ha ts h.2⟩
theorem keptFrees_inst {args : List Ty} (ha : ∀ a ∈ args, keptFree a = true) : (ts : List Ty) → keptFrees ts = true →
    keptFrees (insts args ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [insts, keptFrees, Bool.and_eq_true] at h ⊢; exact ⟨keptFree_inst ha t h.1, keptFrees_inst ha ts h.2⟩
end

theorem paramFree_inst {args : List Ty} (ha : ∀ a ∈ args, keptFree a = true) (t : Ty) (h : paramFree t = true) :
    paramFree (inst args t) = true := by
  match t with
  | .dsl k [u] =>
    simp only [paramFree, inst, insts] at h ⊢
    split at h
    · rename_i hk; simp only [hk, ite_true]; exact keptFree_inst ha u h
    · rename_i hk; simp only [hk]; exact keptFree_inst ha (.dsl k [u]) h
  | .int | .str | .bool | .point _ | .span | .id | .param _ | .list _ | .bag _ | .table _ _ | .tuple _ | .adt .. | .fn _ _
  | .dsl _ [] | .dsl _ (_ :: _ :: _) =>
    exact paramFree_of_keptFree (keptFree_inst ha _ h)

theorem headFree_inst {args : List Ty} (ha : ∀ a ∈ args, keptFree a = true) (t : Ty) (h : headFree t = true) :
    headFree (inst args t) = true := by
  match t with
  | .fn ps r =>
    simp only [headFree, inst, Bool.and_eq_true, List.all_eq_true] at h ⊢
    refine ⟨fun p hp => ?_, keptFree_inst ha r h.2⟩
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ ps, p = inst args q := by
      clear h
      induction ps with
      | nil => cases hp
      | cons q qs ih =>
        simp only [insts, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨q, List.mem_cons_self, rfl⟩
        · obtain ⟨q', hq', e⟩ := ih hp; exact ⟨q', List.mem_cons_of_mem _ hq', e⟩
    exact paramFree_inst ha q (h.1 q hq)
  | .int | .str | .bool | .point _ | .span | .id | .param _ | .list _ | .bag _ | .table _ _ | .tuple _ | .adt .. | .dsl _ _ =>
    exact headFree_of_keptFree (keptFree_inst ha _ h)

/-- The kind and function of a kept function. -/
def kept? : Ty → Option (Dsl × Ty)
  | .dsl k [u] => if k.kept then some (k, u) else none
  | _ => none

theorem eq_of_kept? {t u : Ty} {k : Dsl} (h : t.kept? = some (k, u)) : t = .dsl k [u] ∧ k.kept = true := by
  match t with
  | .dsl k' [u'] =>
    simp only [kept?] at h
    split at h
    · rename_i hk; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, hk⟩
    · cases h
  | .int | .str | .bool | .point _ | .span | .id | .param _ | .list _ | .bag _ | .table _ _ | .tuple _ | .adt .. | .fn _ _
  | .dsl _ [] | .dsl _ (_ :: _ :: _) => simp [kept?] at h

theorem kept?_none {t : Ty} (h : t.kept? = none) {k : Dsl} {u : Ty} (hk : k.kept = true) : t ≠ .dsl k [u] := by
  rintro rfl; simp [kept?, hk] at h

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


end Ty

end Tazuna.Ir
