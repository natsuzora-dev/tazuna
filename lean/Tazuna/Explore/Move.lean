import Tazuna.Explore.Link
import Tazuna.Trace.ReplayOk
import Tazuna.Trace.Write

namespace Tazuna.Explore

variable {T : List Ir.TypeDecl}

open Tazuna.Ir Tazuna.Ir.Step

theorem perm_flatMap_congr {α β : Type} {f g : α → List β} :
    (xs : List α) → (∀ a ∈ xs, (f a).Perm (g a)) → (xs.flatMap f).Perm (xs.flatMap g)
  | [], _ => .refl _
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    exact (h x List.mem_cons_self).append (perm_flatMap_congr xs fun a ha => h a (List.mem_cons_of_mem _ ha))

section Ids
variable {R : ValRen}

variable {α : Type} {leaf : (t : Ty) → t.den0 → List α} {Q : α → α → Prop}

mutual
theorem leavesIn_rel (hleaf : ∀ t x y, Ty.rel0 R t x y → Multi Q (leaf t x) (leaf t y)) :
    (t : Ty) → (x y : t.den0) → Ty.rel0 R t x y → Multi Q (leavesIn leaf t x) (leavesIn leaf t y)
  | .list t, _, _, h => Multi.flatMap (fun a b hab => leavesIn_rel hleaf t a b hab) (Multi.of_forall2 h)
  | .bag t, _, _, h => Multi.flatMap (fun a b hab => leavesIn_rel hleaf t a b hab) h
  | .table k v, _, _, h =>
    Multi.flatMap (fun _ _ hab => (leavesIn_rel hleaf k _ _ hab.1).append (leavesIn_rel hleaf v _ _ hab.2)) h
  | .tuple ts, x, y, h => leavessIn_rel hleaf ts x y h
  | .adt _ _ vs, x, y, h => leavesAltsIn_rel hleaf vs x y h
  | .int, x, y, h => hleaf .int x y h
  | .str, x, y, h => hleaf .str x y h
  | .bool, x, y, h => hleaf .bool x y h
  | .fn ps r, x, y, h => hleaf (.fn ps r) x y h
  | .param k, x, y, h => hleaf (.param k) x y h
  | .point u, x, y, h => hleaf (.point u) x y h
  | .span, x, y, h => hleaf .span x y h
  | .id, x, y, h => hleaf .id x y h
  | .dsl k a, x, y, h => hleaf (.dsl k a) x y h
theorem leavessIn_rel (hleaf : ∀ t x y, Ty.rel0 R t x y → Multi Q (leaf t x) (leaf t y)) :
    (ts : List Ty) → (x y : (Ty.semsWith Dsl.base ts).1) →
    Ty.relsWith Dsl.base (Dsl.rel0 R) R ts x y → Multi Q (leavessIn leaf ts x) (leavessIn leaf ts y)
  | [], (), (), _ => Multi.nil
  | t :: ts, (x, xs), (y, ys), ⟨h, hs⟩ => (leavesIn_rel hleaf t x y h).append (leavessIn_rel hleaf ts xs ys hs)
theorem leavesAltsIn_rel (hleaf : ∀ t x y, Ty.rel0 R t x y → Multi Q (leaf t x) (leaf t y)) :
    (vs : List (Alt Ty)) → (x y : (Ty.semAltsWith Dsl.base vs).1) →
    Ty.relAltsWith Dsl.base (Dsl.rel0 R) R vs x y → Multi Q (leavesAltsIn leaf vs x) (leavesAltsIn leaf vs y)
  | [], x, _, _ => nomatch x
  | ⟨_, fs⟩ :: _, .inl x, .inl y, h => leaveFieldsIn_rel hleaf fs x y h
  | _ :: vs, .inr x, .inr y, h => leavesAltsIn_rel hleaf vs x y h
  | _ :: _, .inl _, .inr _, h | _ :: _, .inr _, .inl _, h => h.elim
theorem leaveFieldsIn_rel (hleaf : ∀ t x y, Ty.rel0 R t x y → Multi Q (leaf t x) (leaf t y)) :
    (ts : List (Field Ty)) → (x y : (Ty.semFieldsWith Dsl.base ts).1) →
    Ty.relFieldsWith Dsl.base (Dsl.rel0 R) R ts x y → Multi Q (leaveFieldsIn leaf ts x) (leaveFieldsIn leaf ts y)
  | [], (), (), _ => Multi.nil
  | ⟨_, t⟩ :: ts, (x, xs), (y, ys), ⟨h, hs⟩ => (leavesIn_rel hleaf t x y h).append (leaveFieldsIn_rel hleaf ts xs ys hs)
end

theorem idLeaf_rel : ∀ t x y, Ty.rel0 R t x y → Multi (IdV.Rel R) (idLeaf t x) (idLeaf t y)
  | .id, _, _, h => Multi.of_forall2 ⟨h, trivial⟩
  | .int, _, _, _ | .str, _, _, _ | .bool, _, _, _ | .list _, _, _, _ | .tuple _, _, _, _ | .fn .., _, _, _
  | .adt .., _, _, _ | .param _, _, _, _ | .bag _, _, _, _ | .table .., _, _, _ | .point _, _, _, _ | .span, _, _, _
  | .dsl .., _, _, _ => Multi.nil

theorem instantLeaf_rel : ∀ t x y, Ty.rel0 R t x y → Multi (R.point .ms) (instantLeaf t x) (instantLeaf t y)
  | .point .ms, _, _, h => Multi.of_forall2 ⟨h, trivial⟩
  | .int, _, _, _ | .str, _, _, _ | .bool, _, _, _ | .list _, _, _, _ | .tuple _, _, _, _ | .fn .., _, _, _
  | .adt .., _, _, _ | .param _, _, _, _ | .bag _, _, _, _ | .table .., _, _, _ | .point .day, _, _, _
  | .span, _, _, _ | .id, _, _, _ | .dsl .., _, _, _ => Multi.nil


mutual
theorem idsOf_perm : (t : Ty) → (x : t.den0) → (Ir.idsOf t x).Perm (leavesIn idLeaf t x)
  | .list t, xs => by
    simp only [Ir.idsOf, leavesIn]
    exact perm_flatMap_congr xs fun a _ => idsOf_perm t a
  | .bag t, xs => by
    simp only [Ir.idsOf, leavesIn]
    exact ((List.mergeSort_perm _ _).flatMap_right _).trans (perm_flatMap_congr xs fun a _ => idsOf_perm t a)
  | .table k v, x => by
    simp only [Ir.idsOf, leavesIn]
    exact ((List.mergeSort_perm _ _).flatMap_right _).trans
      (perm_flatMap_congr x.1 fun a _ => (idsOf_perm k a.1).append (idsOf_perm v a.2))
  | .tuple ts, x => idsOfs_perm ts x
  | .adt _ _ vs, x => idsOfAlts_perm vs x
  | .id, _ => .refl _
  | .int, _ | .str, _ | .point _, _ | .fn .., _ | .param _, _ | .dsl .., _ | .span, _ | .bool, _ => .refl _
theorem idsOfs_perm : (ts : List Ty) → (x : (Ty.semsWith Dsl.base ts).1) → (Ir.idsOfs ts x).Perm (leavessIn idLeaf ts x)
  | [], () => .refl _
  | t :: ts, (x, xs) => (idsOf_perm t x).append (idsOfs_perm ts xs)
theorem idsOfAlts_perm : (vs : List (Alt Ty)) → (x : (Ty.semAltsWith Dsl.base vs).1) →
    (Ir.idsOfAlts vs x).Perm (leavesAltsIn idLeaf vs x)
  | [], x => nomatch x
  | ⟨_, fs⟩ :: _, .inl x => idsOfFields_perm fs x
  | _ :: vs, .inr y => idsOfAlts_perm vs y
theorem idsOfFields_perm : (ts : List (Field Ty)) → (x : (Ty.semFieldsWith Dsl.base ts).1) → (Ir.idsOfFields ts x).Perm (leaveFieldsIn idLeaf ts x)
  | [], () => .refl _
  | ⟨_, t⟩ :: ts, (x, xs) => (idsOf_perm t x).append (idsOfFields_perm ts xs)
end

theorem idsOf_rel {t : Ty} {x y : t.den0} (h : Ty.rel0 R t x y) :
    Multi (IdV.Rel R) (Ir.idsOf t x) (Ir.idsOf t y) :=
  ((leavesIn_rel idLeaf_rel _ _ _ h).perm_left (idsOf_perm t x).symm).perm_right (idsOf_perm t y).symm

end Ids

section StateLeaves
variable {v : ServiceV T} {R : Renaming} {α : Type} {leaf : (t : Ty) → t.den0 → List α} {Q : α → α → Prop}
  (hleaf : ∀ t x y, Ty.rel0 R.ctr t x y → Multi Q (leaf t x) (leaf t y))
include hleaf

theorem machineLeaves_rel {d e : Ty} : {ms : List (MachineV T d e)} → {l l' : Machines ms} →
    Machines.Renaming R.ctr l l' → Multi Q (machineLeaves leaf l) (machineLeaves leaf l')
  | [], .nil, .nil, _ => Multi.nil
  | _ :: _, .cons _ _, .cons _ _, h => by
    simp only [machineLeaves, PerMachine.toSigma_cons, List.flatMap_cons]
    exact (Multi.flatMap (fun _ _ hab => (leavesIn_rel hleaf _ _ _ hab.1).append (leavesIn_rel hleaf _ _ _ hab.2))
      (Multi.of_forall2 h.1)).append (machineLeaves_rel h.2)

theorem pendingLeaves_rel {e : Ty} {p q : Pending T e} (h : Pending.Rel R p q) :
    Multi Q (pendingLeaves leaf p) (pendingLeaves leaf q) := by
  obtain ⟨id, snd, ext, xr⟩ := p
  obtain ⟨id', snd', ext', xr'⟩ := q
  obtain ⟨-, hs, -, hr⟩ := h
  have hfun : ∀ {t : Ty} {f g : Fun T t}, Fun.Rel R.ctr f g → Multi Q (funLeaves leaf f) (funLeaves leaf g) := by
    intro t f g hf
    obtain ⟨env', rfl, he⟩ := hf
    exact leavesIn_rel hleaf _ _ _ he
  refine ((Multi.append ?_ ?_).append ?_).append ?_
  · cases hs with
    | machine n hk => cases hk with | mk hk => exact leavesIn_rel hleaf _ _ _ hk
    | reaction n => exact Multi.nil
  · cases hr with
    | mk _ _ _ _ hv _ _ => exact leavesIn_rel hleaf _ _ _ hv
  · cases hr with
    | mk _ _ _ _ _ he _ =>
      cases he with
      | command => exact Multi.nil
      | query he => simpa [Ensures.get?] using hfun he
  · cases hr with
    | mk _ _ _ _ _ _ ha => exact hfun ha

theorem stateLeaves_rel {s s' : State v} (h : StateRen R s s') : Multi Q (stateLeaves leaf s) (stateLeaves leaf s') :=
  ((leavesIn_rel hleaf _ _ _ h.1).append (machineLeaves_rel hleaf h.2.1)).append
    (Multi.flatMap (fun _ _ hab => pendingLeaves_rel hleaf hab) (Multi.of_forall2 h.2.2.1))

end StateLeaves

section Sorting
variable {R : ValRen}

theorem contains_rel {l l' : List IdV} (h : Multi (IdV.Rel R) l l') {x x' : IdV} (hx : IdV.Rel R x x') :
    l.contains x = l'.contains x' := by
  simp only [List.contains_eq_any_beq]
  exact Multi.any_eq (fun a b hab => by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact IdV.rel_eq hx hab) h

theorem IdV.le_total (a b : IdV) : (IdV.le a b || IdV.le b a) = true := by
  cases a <;> cases b <;> simp only [IdV.le, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.true_or, Bool.or_true]
  · rename_i c i c' i'
    rcases Nat.lt_trichotomy c c' with h | rfl | h
    · simp [h]
    · rcases String.le_total i.1 i'.1 with h | h <;> simp [h]
    · simp [h]
  · exact String.le_total _ _

theorem IdV.le_antisymm {a b : IdV} (h : IdV.le a b = true) (h' : IdV.le b a = true) : a = b := by
  cases a <;> cases b <;> simp only [IdV.le, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    reduceCtorEq] at h h' ⊢
  · rename_i c i c' i'
    rcases Nat.lt_trichotomy c c' with hc | rfl | hc
    · rcases h' with h' | ⟨h', -⟩ <;> omega
    · simp only [Nat.lt_irrefl, true_and, false_or] at h h'
      rw [Subtype.ext (String.le_antisymm h h')]
    · rcases h with h | ⟨h, -⟩ <;> omega
  · rename_i x y
    rw [Subtype.ext (String.le_antisymm h h')]

theorem IdV.le_trans {a b c : IdV} (h : IdV.le a b = true) (h' : IdV.le b c = true) : IdV.le a c = true := by
  cases a <;> cases b <;> cases c <;> simp only [IdV.le, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, reduceCtorEq] at h h' ⊢
  · rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨rfl, h'⟩
    · exact .inl (by omega)
    · exact .inl h
    · exact .inl h'
    · exact .inr ⟨rfl, String.le_trans h h'⟩
  · exact String.le_trans h h'

theorem sort_perm_eq {l l' : List IdV} (h : l.Perm l') : l.mergeSort IdV.le = l'.mergeSort IdV.le :=
  List.Perm.eq_of_pairwise (le := fun a b => IdV.le a b = true) (fun _ _ _ _ => IdV.le_antisymm)
    (List.pairwise_mergeSort (le := IdV.le) (fun _ _ _ => IdV.le_trans) IdV.le_total l)
    (List.pairwise_mergeSort (le := IdV.le) (fun _ _ _ => IdV.le_trans) IdV.le_total l')
    (((List.mergeSort_perm _ _).trans h).trans (List.mergeSort_perm _ _).symm)

theorem forall2_eraseDups {α β : Type} [BEq α] [BEq β] {r : α → β → Prop}
    (hb : ∀ a b a' b', r a b → r a' b' → (a == a') = (b == b')) :
    (xs : List α) → (ys : List β) → Forall2 r xs ys → Forall2 r xs.eraseDups ys.eraseDups
  | [], [], _ => by simp only [List.eraseDups_nil]; trivial
  | a :: xs, b :: ys, ⟨hab, h⟩ => by
    rw [List.eraseDups_cons, List.eraseDups_cons]
    exact ⟨hab, forall2_eraseDups hb _ _ (forall2_filter (fun a' b' h' => by rw [hb _ _ _ _ h' hab]) h)⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim
termination_by xs => xs.length
decreasing_by simp only [List.length_cons]; have := List.length_filter_le (fun b => !b == a) xs; omega

theorem IdV.le_rel (hmo : R.Mono) {a b a' b' : IdV} (ha : IdV.Rel R a a') (hb : IdV.Rel R b b') :
    IdV.le a b = IdV.le a' b' := by
  rcases ha with ⟨s, rfl, rfl⟩ | ⟨c, c', i, hc, rfl, rfl⟩ <;> rcases hb with ⟨t, rfl, rfl⟩ | ⟨d, d', j, hd, rfl, rfl⟩
  · rfl
  · rfl
  · rfl
  · have := hmo hc hd
    rw [Bool.eq_iff_iff]
    simp only [IdV.le, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    rcases Nat.lt_trichotomy c d with h | rfl | h
    · rw [Nat.compare_eq_lt.2 h] at this
      have h' := Nat.compare_eq_lt.1 this.symm
      simp [h, h', Nat.ne_of_lt h, Nat.ne_of_lt h']
    · rw [Nat.compare_eq_eq.2 rfl] at this
      have h' := Nat.compare_eq_eq.1 this.symm
      simp [h']
    · rw [Nat.compare_eq_gt.2 h] at this
      have h' := Nat.compare_eq_gt.1 this.symm
      simp [Nat.not_lt.2 (Nat.le_of_lt h), Nat.not_lt.2 (Nat.le_of_lt h'), Nat.ne_of_gt h, Nat.ne_of_gt h']

theorem sortIds_rel (hmo : R.Mono) {l l' : List IdV} (h : Multi (IdV.Rel R) l l') :
    Forall2 (IdV.Rel R) (sortIds l) (sortIds l') := by
  obtain ⟨zs, hz, hp⟩ := h
  have h1 := forall2_mergeSort (le := IdV.le) (le' := IdV.le) hz fun _ _ _ _ ha hb => IdV.le_rel hmo ha hb
  rw [sort_perm_eq hp] at h1
  exact forall2_eraseDups (fun _ _ _ _ ha hb => by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact IdV.rel_eq ha hb) _ _ h1

end Sorting

section Lists
variable {α β γ δ : Type} {r : α → β → Prop}

theorem seqs_rel {xs : List α} {ys : List β} (h : Forall2 r xs ys) :
    (n : Nat) → Forall2 (Forall2 r) (seqs xs n) (seqs ys n)
  | 0 => ⟨trivial, trivial⟩
  | n + 1 => ⟨trivial, forall2_flatMap2 (fun _ _ hab => forall2_map2 (fun _ _ h' => ⟨hab, h'⟩) (seqs_rel h n)) h⟩

theorem picks_rel (strict : Bool) : (xs : List α) → (ys : List β) → Forall2 r xs ys →
    (n : Nat) → Forall2 (Forall2 r) (picks strict xs n) (picks strict ys n)
  | _, _, _, 0 => by simp only [picks]; exact ⟨trivial, trivial⟩
  | [], [], _, _ + 1 => by simp only [picks]; exact ⟨trivial, trivial⟩
  | x :: xs, y :: ys, ⟨hxy, h⟩, n + 1 => by
    simp only [picks]
    refine forall2_append (forall2_map2 (fun _ _ h' => ⟨hxy, h'⟩) ?_) (picks_rel strict xs ys h (n + 1))
    cases strict
    · exact picks_rel false (x :: xs) (y :: ys) ⟨hxy, h⟩ n
    · exact picks_rel true xs ys h n
  | [], _ :: _, h, _ + 1 | _ :: _, [], h, _ + 1 => h.elim
termination_by xs _ _ n => (n, xs.length)

theorem pairsOf_rel {κ κ' ν ν' : Type} {rk : κ → κ' → Prop} {rv : ν → ν' → Prop} {vs : List ν} {vs' : List ν'}
    (hv : Forall2 rv vs vs') : {ks : List κ} → {ks' : List κ'} → Forall2 rk ks ks' →
    Forall2 (Forall2 fun e e' => rk e.1 e'.1 ∧ rv e.2 e'.2) (pairsOf vs ks) (pairsOf vs' ks')
  | [], [], _ => ⟨trivial, trivial⟩
  | _ :: _, _ :: _, ⟨hk, h⟩ => by
    simp only [pairsOf]
    exact forall2_flatMap2 (fun a b hab => forall2_map2 (fun _ _ h' => ⟨⟨hk, hab⟩, h'⟩) (pairsOf_rel hv h)) hv
  | [], _ :: _, h | _ :: _, [], h => h.elim

end Lists

section Domain
variable {v : ServiceV T} {R : ValRen} {d d' : Domain}

structure DomRel (R : ValRen) (d d' : Domain) : Prop where
  ints : d.ints = d'.ints
  strs : d.strs = d'.strs
  dates : d.dates = d'.dates
  ids : Forall2 (IdV.Rel R) d.ids d'.ids
  instants : Forall2 (R.point .ms) d.instants d'.instants
  items : d.items = d'.items

mutual
theorem cands_rel (hd : DomRel R d d') (p : Place) : (t : Ty) → t.comparable = true →
    Forall2 (Ty.rel0 R t) (cands d p t) (cands d' p t)
  | .int, _ | .span, _ => by simp only [cands, hd.ints]; exact forall2_refl_of fun _ _ => rfl
  | .bool, _ => by simp only [cands]; exact forall2_refl_of fun _ _ => rfl
  | .str, _ => by simp only [cands, hd.strs]; exact forall2_refl_of fun _ _ => rfl
  | .point .ms, _ => hd.instants
  | .point .day, _ => by simp only [cands, hd.dates]; exact forall2_refl_of fun _ _ => rfl
  | .id, _ => hd.ids
  | .list t, hc => by simp only [cands, hd.items]; exact seqs_rel (cands_rel hd p t hc) _
  | .bag t, hc => by
    simp only [cands, hd.items]
    exact forall2_imp (fun _ _ h => Multi.of_forall2 h) (picks_rel false _ _ (cands_rel hd p t hc) _)
  | .table k v, hc => by
    simp only [Ty.comparable, Bool.and_eq_true] at hc
    simp only [cands, hd.items]
    refine forall2_flatMap2 (fun ks ks' hks => forall2_filterMap (fun xs ys hxy => ?_)
      (pairsOf_rel (cands_rel hd p v hc.2) hks)) (picks_rel true _ _ (cands_rel hd p k hc.1) _)
    have hu : KeysUnique (Ty.semWith Dsl.base k).2 xs ↔ KeysUnique (Ty.semWith Dsl.base k).2 ys :=
      pairwise_forall2 (fun a b a' b' hab hab' => by
        have e1 : Ty.deq0 k a.1 a'.1 = Ty.deq0 k b.1 b'.1 := Ty.rel0_deq k hc.1 hab.1 hab'.1
        have e2 : Ty.deq0 k a'.1 a.1 = Ty.deq0 k b'.1 b.1 := Ty.rel0_deq k hc.1 hab'.1 hab.1
        unfold Ty.deq0 at e1 e2
        rw [e1, e2]) hxy
    by_cases h : KeysUnique (Ty.semWith Dsl.base k).2 xs
    · simp only [h, hu.1 h, ↓reduceDIte]
      exact .some (Multi.of_forall2 hxy)
    · simp only [h, mt hu.2 h, ↓reduceDIte]
      exact .none
  | .tuple ts, hc => candss_rel hd p none 0 ts hc
  | .adt i _ vs, hc => candAlts_rel hd p i vs hc
  | .fn .., hc => by simp [Ty.comparable] at hc
  | .param _, _ | .dsl .., _ => trivial
theorem candss_rel (hd : DomRel R d d') (p : Place) (decl : Option Nat) : (k : Nat) → (ts : List Ty) →
    Ty.comparables ts = true →
    Forall2 (Ty.relsWith Dsl.base (Dsl.rel0 R) R ts) (candss d p decl k ts) (candss d' p decl k ts)
  | _, [], _ => ⟨trivial, trivial⟩
  | k, t :: ts, hc => by
    simp only [Ty.comparables, Bool.and_eq_true] at hc
    simp only [candss]
    exact forall2_flatMap2
      (fun a b hab => forall2_map2 (fun _ _ h => ⟨hab, h⟩) (candss_rel hd p decl (k + 1) ts hc.2))
      (cands_rel hd _ t hc.1)
theorem candAlts_rel (hd : DomRel R d d') (p : Place) (i : Nat) : (vs : List (Alt Ty)) →
    Ty.comparabless vs = true → Forall2 (Ty.relAltsWith Dsl.base (Dsl.rel0 R) R vs) (candAlts d p i vs) (candAlts d' p i vs)
  | [], _ => trivial
  | ⟨_, fs⟩ :: vs, hc => by
    simp only [Ty.comparabless, Bool.and_eq_true] at hc
    simp only [candAlts]
    exact forall2_append
      (forall2_map2 (f := Sum.inl) (g := Sum.inl) (fun _ _ h => h) (candFields_rel hd p (some i) 0 fs hc.1))
      (forall2_map2 (f := Sum.inr) (g := Sum.inr) (fun _ _ h => h) (candAlts_rel hd p i vs hc.2))
theorem candFields_rel (hd : DomRel R d d') (p : Place) (decl : Option Nat) : (k : Nat) → (ts : List (Field Ty)) →
    Ty.comparableFields ts = true →
    Forall2 (Ty.relFieldsWith Dsl.base (Dsl.rel0 R) R ts) (candFields d p decl k ts) (candFields d' p decl k ts)
  | _, [], _ => ⟨trivial, trivial⟩
  | k, ⟨_, t⟩ :: ts, hc => by
    simp only [Ty.comparableFields, Bool.and_eq_true] at hc
    simp only [candFields]
    exact forall2_flatMap2
      (fun a b hab => forall2_map2 (fun _ _ h => ⟨hab, h⟩) (candFields_rel hd p decl (k + 1) ts hc.2))
      (cands_rel hd _ t hc.1)
end

end Domain

section Nodes
variable {v : ServiceV T} {R : Renaming}

theorem ids_rel (hmo : R.ctr.Mono) {a b : Node v} (h : NodeRen R a b) (sc : Tries T) (count : Nat) :
    Forall2 (IdV.Rel R.ctr) (a.ids sc count) (b.ids sc count) := by
  have hc : ∀ x ∈ (sc.named ++ anonNames sc.named count).map IdV.named, IdV.Rel R.ctr x x := fun x hx => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
    exact .inl ⟨s, rfl, rfl⟩
  have hs := sortIds_rel hmo ((Multi.filter (p := IdV.isNamed) (q := IdV.isNamed)
    (fun x y hxy => by rcases hxy with ⟨s, rfl, rfl⟩ | ⟨c, c', i, -, rfl, rfl⟩ <;> rfl) (stateLeaves_rel idLeaf_rel h.state)).append
    (Multi.of_forall2 (forall2_refl_of hc)))
  exact forall2_append h.shown hs

theorem point_add {P : ValRen} {a b : Int} (h : P.point .ms a b) (w : Int) : P.point .ms (a + w) (b + w) :=
  ValRen.point_ms_of (by rw [ValRen.point_ms_eq h]; omega)

theorem domainOf_rel (hmo : R.ctr.Mono) {a b : Node v} (h : NodeRen R a b) (sc : Tries T) {ts ts' : List Int}
    (ht : Forall2 (R.ctr.point .ms) ts ts') (kind : DeclKind) (owner : Option String) (name : String) :
    DomRel R.ctr (domainOf sc a ts kind owner name) (domainOf sc b ts' kind owner name) :=
  ⟨rfl, rfl, rfl, ids_rel hmo h sc _, ht, rfl⟩

theorem timers_rel {data data' : v.data.den0} (hdata : Ty.rel0 R.ctr v.data data data') :
    {ms : List (MachineV T v.data v.event)} → (∀ m ∈ ms, m.Equivariant) → {l l' : Machines ms} → Machines.Renaming R.ctr l l' →
    Forall2 (R.ctr.point .ms)
      (l.toSigma.flatMap fun ⟨_, insts⟩ => insts.1.filterMap fun i => (timerOf data i).map (·.1))
      (l'.toSigma.flatMap fun ⟨_, insts⟩ => insts.1.filterMap fun i => (timerOf data' i).map (·.1))
  | [], _, .nil, .nil, _ => trivial
  | m :: _, hms, .cons _ _, .cons _ _, h => by
    simp only [PerMachine.toSigma_cons, List.flatMap_cons]
    refine forall2_append (forall2_filterMap (fun i i' hi => ?_) h.1)
      (timers_rel hdata (fun m' h' => hms m' (List.mem_cons_of_mem _ h')) h.2)
    have ht := timerAt_rel (hms m List.mem_cons_self) hdata hi.1 hi.2
    unfold timerOf
    revert ht
    generalize m.timerAt data i.key i.state = x
    generalize m.timerAt data' i'.key i'.state = y
    intro ht
    cases ht with
    | none => exact .none
    | some hxy => exact .some hxy.1

theorem bounds_rel {data data' : v.data.den0} (hdata : Ty.rel0 R.ctr v.data data data') :
    {ms : List (MachineV T v.data v.event)} → (∀ m ∈ ms, m.Equivariant) → {l l' : Machines ms} → Machines.Renaming R.ctr l l' →
    Forall2 (R.ctr.point .ms)
      (l.toSigma.flatMap fun ⟨m, insts⟩ => match m.bound with
        | some b => insts.1.filterMap fun i => (timerOf data i).map (·.1 + b)
        | none => [])
      (l'.toSigma.flatMap fun ⟨m, insts⟩ => match m.bound with
        | some b => insts.1.filterMap fun i => (timerOf data' i).map (·.1 + b)
        | none => [])
  | [], _, .nil, .nil, _ => trivial
  | m :: _, hms, .cons _ _, .cons _ _, h => by
    simp only [PerMachine.toSigma_cons, List.flatMap_cons]
    refine forall2_append ?_ (bounds_rel hdata (fun m' h' => hms m' (List.mem_cons_of_mem _ h')) h.2)
    cases hf : m.bound with
    | none => trivial
    | some b =>
      refine forall2_filterMap (fun i i' hi => ?_) h.1
      have ht := timerAt_rel (hms m List.mem_cons_self) hdata hi.1 hi.2
      unfold timerOf
      revert ht
      generalize m.timerAt data i.key i.state = x
      generalize m.timerAt data' i'.key i'.state = y
      intro ht
      cases ht with
      | none => exact .none
      | some hxy => exact .some (point_add hxy.1 b)

theorem eraseDups_sort_rel {P : ValRen} {l l' : List Int} (h : Forall2 (P.point .ms) l l') :
    Forall2 (P.point .ms) ((l.mergeSort (· ≤ ·)).eraseDups) ((l'.mergeSort (· ≤ ·)).eraseDups) :=
  forall2_eraseDups (fun _ _ _ _ ha hb => ValRen.point_beq ha hb) _ _
    (forall2_mergeSort h fun _ _ _ _ ha hb => by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; exact (ValRen.point_ms_iff ha hb).2.1)

theorem int_sort_perm_eq {l l' : List Int} (h : l.Perm l') : l.mergeSort (· ≤ ·) = l'.mergeSort (· ≤ ·) :=
  List.Perm.eq_of_pairwise (le := fun a b => decide (a ≤ b) = true) (fun _ _ _ _ h h' => by
      simp only [decide_eq_true_eq] at h h'; omega)
    (List.pairwise_mergeSort (le := fun a b => decide (a ≤ b)) (fun _ _ _ h h' => by
      simp only [decide_eq_true_eq] at h h' ⊢; omega) (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l)
    (List.pairwise_mergeSort (le := fun a b => decide (a ≤ b)) (fun _ _ _ h h' => by
      simp only [decide_eq_true_eq] at h h' ⊢; omega) (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l')
    (((List.mergeSort_perm _ _).trans h).trans (List.mergeSort_perm _ _).symm)

theorem sortInts_rel {P : ValRen} {l l' : List Int} (h : Multi (P.point .ms) l l') :
    Forall2 (P.point .ms) ((l.mergeSort (· ≤ ·)).eraseDups) ((l'.mergeSort (· ≤ ·)).eraseDups) := by
  obtain ⟨zs, hz, hp⟩ := h
  have h1 := eraseDups_sort_rel hz
  rwa [int_sort_perm_eq hp] at h1

theorem held_rel (ho : Ordered v) {a b : Node v} (h : NodeRen R a b) :
    Multi (R.ctr.point .ms) a.held b.held := by
  unfold Node.held
  simp only
  refine ((stateLeaves_rel instantLeaf_rel h.state).append (Multi.of_forall2
    (timers_rel h.state.1 ho.equi.machines h.state.2.1))).append (Multi.of_forall2
    (bounds_rel h.state.1 ho.equi.machines h.state.2.1)) |>.append (Multi.of_forall2 ?_)
  refine forall2_flatMap2 (fun x y hxy => ?_) (forall2_zip_same v.deadlines h.watch)
  obtain ⟨hr, htrs⟩ := hxy
  rw [hr]
  exact forall2_map2 (fun e e' he => point_add he.2 _) htrs

theorem spread_rel {P : ValRen} (spans : List Int) {l l' : List Int} (h : Multi (P.point .ms) l l') :
    Multi (P.point .ms) (spread spans l) (spread spans l') :=
  h.append (Multi.flatMap (fun x y hxy => Multi.of_forall2
    (forall2_flatMap2 (f := fun d => [x + d, x - d]) (g := fun d => [y + d, y - d])
      (fun d d' (e : d = d') => by subst e; exact ⟨point_add hxy d, point_add hxy (-d), trivial⟩)
      (forall2_refl_of (xs := spans) fun _ _ => rfl))) h)

theorem around_rel {P : ValRen} {l l' : List Int} (h : Multi (P.point .ms) l l') :
    Forall2 (P.point .ms) (around l) (around l') :=
  sortInts_rel (Multi.flatMap (f := fun t => [t - 1, t, t + 1]) (g := fun t => [t - 1, t, t + 1])
    (fun x y hxy => Multi.of_forall2
      ⟨by simpa [Int.sub_eq_add_neg] using point_add hxy (-1), hxy, point_add hxy 1, trivial⟩) h)

theorem times_rel (ho : Ordered v) (sc : Tries T) {a b : Node v} (h : NodeRen R a b) :
    Forall2 (R.ctr.point .ms) (a.times sc) (b.times sc) :=
  around_rel (spread_rel _ (Multi.cons h.state.2.2.2.1 (held_rel ho h)))

theorem clockTimes_rel (ho : Ordered v) (sc : Tries T) {a b : Node v} (h : NodeRen R a b) :
    Forall2 (R.ctr.point .ms) (a.clockTimes sc) (b.clockTimes sc) := by
  have hnow := h.state.2.2.2.1
  unfold Node.clockTimes
  refine eraseDups_sort_rel (forall2_map2 (fun x y hxy => ?_) (around_rel (Multi.cons hnow
    ((Multi.of_forall2 (forall2_map2 (fun w w' (e : w = w') => by subst e; exact point_add hnow w)
      (forall2_refl_of (xs := sc.scope.advances) fun _ _ => rfl))).append (spread_rel _ (held_rel ho h))))))
  have e1 := ValRen.point_ms_eq hnow
  have e2 := ValRen.point_ms_eq hxy
  exact ValRen.point_ms_of (by rw [e1, e2]; omega)

end Nodes

section Inputs
variable {v : ServiceV T} {R : Renaming}

theorem responseTy_comparable {o : Ty} {rj : Option Ty} (ho : o.comparable = true)
    (hj : ∀ j, rj = some j → j.comparable = true) : (responseTy o rj).comparable = true := by
  cases rj with
  | none => exact ho
  | some j => simp [responseTy, Ty.result, Ty.comparable, Ty.comparabless, Ty.comparableFields, ho, hj j rfl]

theorem machinesGet_ren {d e : Ty} {R : ValRen} : {ms : List (MachineV T d e)} → {l l' : Machines ms} →
    Machines.Renaming R l l' → (j : Fin ms.length) → Instances.Renaming R (l.get j) (l'.get j)
  | _ :: _, .cons _ _, .cons _ _, h, ⟨0, _⟩ => h.1
  | _ :: _, .cons _ _, .cons _ _, h, ⟨j + 1, hj⟩ => machinesGet_ren h.2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩

theorem dueAt_ren {d e : Ty} {R : ValRen} {m : MachineV T d e} (hm : m.Equivariant) {data data' : d.den0}
    (hdata : Ty.rel0 R d data data') {now now' : Int} (hnow : R.point .ms now now') {i i' : Instance m}
    (hi : Instance.Rel R i i') : dueAt data now i = dueAt data' now' i' := by
  have ht := timerAt_rel hm hdata hi.1 hi.2
  unfold dueAt timerOf
  revert ht
  generalize m.timerAt data i.key i.state = a
  generalize m.timerAt data' i'.key i'.state = b
  intro ht
  cases ht with
  | none => rfl
  | @some a b hab =>
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    exact decide_eq_decide.2 (ValRen.point_ms_iff hab.1 hnow).2.1

theorem timerLines_rel (ho : Ordered v) {a b : Node v} (h : NodeRen R a b) :
    Forall2 (Input.Renaming R a.state.now b.state.now) (timerLines a) (timerLines b) :=
  forall2_flatMap_same _ fun j _ => forall2_map2 (fun _ _ hi => .timer (.some j hi.1))
    (forall2_filter (fun _ _ hi => dueAt_ren (ho.equi.machines _ (List.get_mem _ _)) h.state.1 h.state.2.2.2.1 hi)
      (machinesGet_ren h.state.2.1 j))

theorem point_advance {s s' : State v} (hs : StateRen R s s') {t t' : Int} (ht : R.ctr.point .ms t t') :
    R.ctr.point .ms (s.now + ((t - s.now).toNat : Nat)) (s'.now + ((t' - s'.now).toNat : Nat)) := by
  have h := (ValRen.point_ms_iff ht hs.2.2.2.1).2.2
  by_cases hlt : t < s.now
  · have hlt' := h.1 hlt
    rw [show s.now + ((t - s.now).toNat : Nat) = s.now by omega, show s'.now + ((t' - s'.now).toNat : Nat) = s'.now by omega]
    exact hs.2.2.2.1
  · have hlt' : ¬ t' < s'.now := fun h' => hlt (h.2 h')
    rw [show s.now + ((t - s.now).toNat : Nat) = t by omega, show s'.now + ((t' - s'.now).toNat : Nat) = t' by omega]
    exact ht

theorem inputsOf_rel {P : List (AnySite T)} (chk : Ir.Checked P v) (ho : Ordered v)
    (hmo : R.ctr.Mono) (sc : Tries T) {a b : Node v} (ha : PendingInv P a.state) (h : NodeRen R a b) :
    Forall2 (Input.Renaming R a.state.now b.state.now) (inputsOf sc a) (inputsOf sc b) := by
  have hw : ∀ t ∈ v.wireTys, t.comparable = true := fun t ht => (Trace.wire_ordered chk ht).2
  have hcaller := hw _ Trace.caller_wire
  have hts := times_rel ho sc h
  unfold inputsOf
  simp only
  refine forall2_append (forall2_append (forall2_append (forall2_append (forall2_append ?_ ?_) ?_) ?_)
    (forall2_map2 (fun _ _ ht => .clock (point_advance h.state ht)) (clockTimes_rel ho sc h))) (timerLines_rel ho h)
  · refine forall2_flatMap_same _ fun i _ => ?_
    have hd := domainOf_rel hmo h sc hts .command none (v.commands.get i).name
    exact forall2_flatMap2 (r := Ty.rel0 R.ctr v.caller) (fun c c' hc => forall2_map2 (fun x x' hx => Input.Renaming.command i hc hx)
      (cands_rel hd _ _ (hw _ (Trace.command_wire i)))) (cands_rel hd _ _ hcaller)
  · refine forall2_flatMap_same _ fun i _ => ?_
    have hd := domainOf_rel hmo h sc hts .query none (v.queries.get i).name
    exact forall2_flatMap2 (r := Ty.rel0 R.ctr v.caller) (fun c c' hc => forall2_map2 (fun x x' hx => Input.Renaming.query i hc hx)
      (cands_rel hd _ _ (hw _ (Trace.query_wire i)))) (cands_rel hd _ _ hcaller)
  · refine forall2_flatMap_mem (fun p hp q hpq => ?_) h.state.2.2.1
    have htys := Trace.atShapes_tys (ha.shaped p hp)
    obtain ⟨id, snd, ext, xr⟩ := p
    obtain ⟨id', snd', ext', xr'⟩ := q
    obtain ⟨hid, -, hext, hreq⟩ := hpq
    cases hext
    cases hreq with
    | mk name payload result rejection hval hholds hon =>
      exact forall2_map2 (fun x x' hx => Input.Renaming.response hid (.mk hx)) (cands_rel (domainOf_rel hmo h sc hts _ _ name.name) _ _
        (responseTy_comparable (hw _ htys.2.1) fun j hj => hw _ (htys.2.2 j hj)))
  · refine forall2_flatMap_same _ fun i _ => ?_
    have hd := domainOf_rel hmo h sc hts .topic (some (v.subscriptions.get i).declaredBy) (v.subscriptions.get i).name
    exact forall2_map2 (fun x x' hx => Input.Renaming.event i hx) (cands_rel hd _ _ (hw _ (Trace.subscribe_wire i)))

end Inputs

section Written
variable {P : ValRen} (n : Option Nat)

theorem and_eq_and {a b c d : Bool} (h1 : a = b) (h2 : c = d) : (a && c) = (b && d) := by rw [h1, h2]

mutual
theorem Ty.maxItemsOk_rel : (t : Ty) → {x y : t.den0} → Ty.rel0 P t x y → Ty.maxItemsOk n t x = Ty.maxItemsOk n t y
  | .list t, xs, ys, h => by
    have h' : Forall2 (Ty.rel0 P t) (xs : List t.den0) (ys : List t.den0) := h
    simp only [Ty.maxItemsOk, forall2_length h', forall2_all_eq (fun _ _ he => Ty.maxItemsOk_rel t he) h']
  | .bag t, xs, ys, h => by
    have h' : Multi (Ty.rel0 P t) (xs : List t.den0) (ys : List t.den0) := h
    simp only [Ty.maxItemsOk, Multi.length_eq h', Multi.all_eq (fun _ _ he => Ty.maxItemsOk_rel t he) h']
  | .table k w, x, y, h => by
    have h' : Multi (fun e e' => Ty.rel0 P k e.1 e'.1 ∧ Ty.rel0 P w e.2 e'.2) x.1 y.1 := h
    have ha : (x.1.all fun e => Ty.maxItemsOk n k e.1 && Ty.maxItemsOk n w e.2) =
        y.1.all fun e => Ty.maxItemsOk n k e.1 && Ty.maxItemsOk n w e.2 :=
      Multi.all_eq (fun _ _ he => by rw [Ty.maxItemsOk_rel k he.1, Ty.maxItemsOk_rel w he.2]) h'
    simp only [Ty.maxItemsOk, Multi.length_eq h', ha]
  | .tuple ts, _, _, h => Ty.maxItemsOks_rel ts h
  | .adt _ _ vs, _, _, h => Ty.maxItemsOkAlts_rel vs h
  | .int, _, _, _ | .str, _, _, _ | .bool, _, _, _ | .span, _, _, _ | .fn .., _, _, _ | .param _, _, _, _
  | .point _, _, _, _ | .id, _, _, _ | .dsl .., _, _, _ => rfl
theorem Ty.maxItemsOks_rel : (ts : List Ty) → {x y : (Ty.semsWith Dsl.base ts).1} →
    Ty.relsWith Dsl.base (Dsl.rel0 P) P ts x y → Ty.maxItemsOks n ts x = Ty.maxItemsOks n ts y
  | [], _, _, _ => rfl
  | t :: ts, _, _, h => and_eq_and (Ty.maxItemsOk_rel t h.1) (Ty.maxItemsOks_rel ts h.2)
theorem Ty.maxItemsOkAlts_rel : (vs : List (Alt Ty)) → {x y : (Ty.semAltsWith Dsl.base vs).1} →
    Ty.relAltsWith Dsl.base (Dsl.rel0 P) P vs x y → Ty.maxItemsOkAlts n vs x = Ty.maxItemsOkAlts n vs y
  | [], x, _, _ => nomatch x
  | ⟨_, fs⟩ :: _, .inl _, .inl _, h => Ty.maxItemsOkFields_rel fs h
  | _ :: vs, .inr _, .inr _, h => Ty.maxItemsOkAlts_rel vs h
  | _ :: _, .inl _, .inr _, h | _ :: _, .inr _, .inl _, h => h.elim
theorem Ty.maxItemsOkFields_rel : (ts : List (Field Ty)) → {x y : (Ty.semFieldsWith Dsl.base ts).1} →
    Ty.relFieldsWith Dsl.base (Dsl.rel0 P) P ts x y → Ty.maxItemsOkFields n ts x = Ty.maxItemsOkFields n ts y
  | [], _, _, _ => rfl
  | ⟨_, t⟩ :: ts, _, _, h => and_eq_and (Ty.maxItemsOk_rel t h.1) (Ty.maxItemsOkFields_rel ts h.2)
end

theorem Ty.named_rel (m : Nat) : (t : Ty) → {x y : t.den0} → Ty.rel0 P t x y → Ty.named n m t x = Ty.named n m t y
  | .list t, xs, ys, h => by
    have h' : Forall2 (Ty.rel0 P t) (xs : List t.den0) (ys : List t.den0) := h
    simp only [Ty.named, forall2_length h', forall2_all_eq (fun _ _ he => Ty.maxItemsOk_rel n t he) h']
  | .bag t, xs, ys, h => by
    have h' : Multi (Ty.rel0 P t) (xs : List t.den0) (ys : List t.den0) := h
    simp only [Ty.named, Multi.length_eq h', Multi.all_eq (fun _ _ he => Ty.maxItemsOk_rel n t he) h']
  | .table k w, x, y, h => by
    have h' : Multi (fun e e' => Ty.rel0 P k e.1 e'.1 ∧ Ty.rel0 P w e.2 e'.2) x.1 y.1 := h
    have ha : (x.1.all fun e => Ty.maxItemsOk n k e.1 && Ty.maxItemsOk n w e.2) =
        y.1.all fun e => Ty.maxItemsOk n k e.1 && Ty.maxItemsOk n w e.2 :=
      Multi.all_eq (fun _ _ he => by rw [Ty.maxItemsOk_rel n k he.1, Ty.maxItemsOk_rel n w he.2]) h'
    simp only [Ty.named, Multi.length_eq h', ha]
  | .tuple _, _, _, h | .adt .., _, _, h | .int, _, _, h | .str, _, _, h | .bool, _, _, h | .span, _, _, h
  | .fn .., _, _, h | .param _, _, _, h | .point _, _, _, h | .id, _, _, h | .dsl .., _, _, h => Ty.maxItemsOk_rel n _ h

theorem Written.fieldsFrom_rel (w : Written) : (j : Nat) → (ts : List Ty) → {x y : (Ty.semsWith Dsl.base ts).1} →
    Ty.relsWith Dsl.base (Dsl.rel0 P) P ts x y → w.fieldsFrom j ts x = w.fieldsFrom j ts y
  | _, [], _, _, _ => rfl
  | j, t :: ts, x, y, h => by
    have hf : w.field j t x.1 = w.field j t y.1 := by
      unfold Written.field
      split
      · exact Ty.named_rel _ _ t h.1
      · exact Ty.maxItemsOk_rel _ t h.1
    exact and_eq_and hf (Written.fieldsFrom_rel w (j + 1) ts h.2)

theorem Written.alts_rel (w : Written) : (vs : List (Alt Ty)) → {x y : (Ty.semAltsWith Dsl.base vs).1} →
    Ty.relAltsWith Dsl.base (Dsl.rel0 P) P vs x y → w.alts vs x = w.alts vs y
  | [], x, _, _ => nomatch x
  | ⟨_, fs⟩ :: _, .inl _, .inl _, h => Written.fieldsFrom_rel w 0 _ ((Ty.relFieldsWith_iff _ _ _ fs _ _).1 h)
  | _ :: vs, .inr _, .inr _, h => Written.alts_rel w vs h
  | _ :: _, .inl _, .inr _, h | _ :: _, .inr _, .inl _, h => h.elim

theorem Written.data_rel (w : Written) : (t : Ty) → {x y : t.den0} → Ty.rel0 P t x y →
    w.data t x = w.data t y
  | .adt _ _ vs, _, _, h => Written.alts_rel w vs h
  | .list _, _, _, h | .bag _, _, _, h | .table .., _, _, h | .tuple _, _, _, h | .int, _, _, h | .str, _, _, h
  | .bool, _, _, h | .span, _, _, h | .fn .., _, _, h | .param _, _, _, h | .point _, _, _, h | .id, _, _, h
  | .dsl .., _, _, h => Ty.maxItemsOk_rel w.maxItems _ h

theorem Written.instances_rel (w : Written) {d e : Ty} : (ms : List (MachineV T d e)) → {l l' : Step.Machines ms} →
    Step.Machines.Renaming P l l' → w.instances ms l = w.instances ms l'
  | [], .nil, .nil, _ => rfl
  | m :: ms, .cons l _, .cons l' _, h => by
    have ha : (l.1.all fun i => Ty.maxItemsOk w.maxItems m.key i.key && Ty.maxItemsOk w.maxItems m.state i.state) =
        l'.1.all fun i => Ty.maxItemsOk w.maxItems m.key i.key && Ty.maxItemsOk w.maxItems m.state i.state :=
      forall2_all_eq (fun _ _ hi => by rw [Ty.maxItemsOk_rel w.maxItems m.key hi.1, Ty.maxItemsOk_rel w.maxItems m.state hi.2]) h.1
    simp only [Written.instances, forall2_length h.1, Written.instances_rel w ms h.2, ha]

theorem Written.state_ren (w : Written) {v : ServiceV T} {R : Renaming} {s s' : State v} (h : Step.StateRen R s s') :
    w.state s = w.state s' := by
  simp only [Written.state, Written.data_rel w _ h.1, Written.instances_rel w _ h.2.1]

end Written

section Moves
variable {v : ServiceV T} {R : Renaming}

theorem altIndex_rel {P : ValRen} : (vs : List (Alt Ty)) → {x y : (Ty.semAltsWith Dsl.base vs).1} →
    Ty.relAltsWith Dsl.base (Dsl.rel0 P) P vs x y → altIndex vs x = altIndex vs y
  | [], x, _, _ => nomatch x
  | _ :: _, .inl _, .inl _, _ => rfl
  | _ :: vs, .inr _, .inr _, h => by simp only [altIndex, altIndex_rel vs h]
  | _ :: _, .inl _, .inr _, h | _ :: _, .inr _, .inl _, h => h.elim

theorem variantOf_rel {P : ValRen} : {t : Ty} → {x y : t.den0} → Ty.rel0 P t x y → variantOf t x = variantOf t y
  | .adt _ _ vs, _, _, h => by simp only [variantOf, altIndex_rel vs h]
  | .int, _, _, _ | .str, _, _, _ | .list _, _, _, _ | .tuple _, _, _, _ | .fn .., _, _, _ | .param _, _, _, _
  | .bag _, _, _, _ | .table .., _, _, _ | .point _, _, _, _ | .span, _, _, _ | .id, _, _, _ | .dsl .., _, _, _ => rfl
  | .bool, _, _, h => by obtain rfl : _ = _ := h; rfl

theorem _root_.Tazuna.Ir.ExternalRequestV.Rel.name_eq {P : ValRen} {e : Ty} {r r' : ExternalRequestV T e} (h : ExternalRequestV.Rel P r r') : r.name = r'.name := by
  cases h; rfl

theorem inputKind_rel {s s' : State v} (hs : StateRen R s s') {x x' : Input v} (hx : Input.Renaming R s.now s'.now x x') :
    inputKind v s x = inputKind v s' x' := by
  cases hx with
  | command i _ hx => simp only [inputKind, kindVariant, variantOf_rel hx]
  | query i _ hx => simp only [inputKind, kindVariant, variantOf_rel hx]
  | event i hx => simp only [inputKind, kindVariant, variantOf_rel hx]
  | clock _ => rfl
  | timer htm => cases htm; rfl
  | @response to to' w w' hto hw =>
    have hf := forall2_find? (p := (·.id == to)) (q := (·.id == to')) (fun _ _ h => PartialBijection.rel_beq h.1 hto) hs.2.2.1
    cases hw with
    | mk hxy =>
      simp only [inputKind]
      revert hf
      cases s.pending.find? (·.id == to) <;> cases s'.pending.find? (·.id == to') <;> intro hf <;> cases hf
      · rfl
      · rename_i hpq
        obtain ⟨-, -, hext, hreq⟩ := hpq
        simp only [Option.map_some, hext, hreq.name_eq, kindVariant, variantOf_rel hxy]

theorem classes_rel {now now' : Int} {x x' : Input v} (hx : Input.Renaming R now now' x x') {r r' : Stepped v} (hr : SteppedRen R r r') :
    classes v x r = classes v x' r' := by
  obtain ⟨-, ho, hev, hout⟩ := hr
  have hw : x.wraps = x'.wraps := by cases hx <;> rfl
  have hev' : Forall2 (Ty.rel0 R.ctr v.event) (x.shownEvents r.events) (x'.shownEvents r'.events) := by
    unfold Input.shownEvents
    rw [hw]
    split
    · exact forall2_drop 1 hev
    · exact hev
  unfold classes
  rw [forall2_map_eq _ (fun ev => BehaviorTarget.event (variantOf v.event ev)) (fun _ _ h => by rw [variantOf_rel h]) hev',
    forall2_map_eq (fun o => BehaviorTarget.request o.external o.name) (fun o => BehaviorTarget.request o.external o.name)
      (fun _ _ h => by rw [h.2.1, h.2.2.1]) hout]
  congr 1
  revert ho
  rcases r.outcome with _ | (_ | _ | _ | _ | _) <;>
    rcases r'.outcome with _ | (_ | _ | _ | _ | _) <;> intro ho <;> cases ho <;> cases hx <;> try rfl
  all_goals first
    | (simp only [responseClasses]; done)
    | (cases ‹Inadmissible› <;> rfl)
    | (rename_i h _ _ _ _ _ _ _; simp only [responseClasses, variantOf_rel h])

abbrev TrigRel (R : ValRen) (a b : v.event.den0 × Int) : Prop := Ty.rel0 R v.event a.1 b.1 ∧ R.point .ms a.2 b.2

theorem watchStep_rel (ho : Ordered v) {deadline : DeadlineV T Nat v.data v.event} (hdeadline : deadline ∈ v.deadlines)
    {m m' : Moment v.event} (ht : R.ctr.point .ms m.time m'.time) (hev : Forall2 (Ty.rel0 R.ctr v.event) m.events m'.events)
    {trs trs' : List (v.event.den0 × Int)} (htrs : Forall2 (TrigRel R.ctr) trs trs') :
    (watchStep deadline m trs).1 = (watchStep deadline m' trs').1 ∧
      Forall2 (TrigRel R.ctr) (watchStep deadline m trs).2 (watchStep deadline m' trs').2 := by
  have hself := (ho.equi.self R.ctr).deadlines deadline hdeadline
  have hans : ∀ a a', Ty.rel0 R.ctr v.event a a' → deadline.meets a m = deadline.meets a' m' := fun a a' ha =>
    forall2_any (fun e e' he => toBool_rel (hself.then_.fn (a, e, ()) (a', e', ()) ⟨ha, he, trivial⟩)) hev
  have hop : ∀ a a', Ty.rel0 R.ctr v.event a a' → deadline.opens a = deadline.opens a' := fun a a' ha =>
    toBool_rel (hself.after.fn (a, ()) (a', ()) ⟨ha, trivial⟩)
  have hlate : ∀ a b : v.event.den0 × Int, TrigRel R.ctr a b → decide (m.time > a.2 + (deadline.within : Int)) =
      decide (m'.time > b.2 + (deadline.within : Int)) := fun a b hab => by
    have e1 := ValRen.point_ms_eq ht
    have e2 := ValRen.point_ms_eq hab.2
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    omega
  unfold watchStep
  refine ⟨forall2_any (fun a b hab => hlate a b hab) htrs, forall2_append
    (forall2_filter (fun a b hab => by
      obtain ⟨e1, t1⟩ := a; obtain ⟨e2, t2⟩ := b
      simp only
      rw [hlate (e1, t1) (e2, t2) hab, hans _ _ hab.1]) htrs)
    (forall2_map2 (fun a b hab => ⟨hab, ht⟩) (forall2_filter (fun a b hab => by rw [hop _ _ hab, hans _ _ hab]) hev))⟩

theorem zipIdx_filter_eq {α β : Type} {r : (Bool × α) → (Bool × β) → Prop} (h1 : ∀ p q, r p q → p.1 = q.1) :
    {l : List (Bool × α)} → {l' : List (Bool × β)} → (k : Nat) → Forall2 r l l' →
    ((l.zipIdx k).filter (·.1.1)).map (·.2) = ((l'.zipIdx k).filter (·.1.1)).map (·.2)
  | [], [], _, _ => rfl
  | p :: l, q :: l', k, ⟨hpq, h⟩ => by
    simp only [List.zipIdx_cons, List.filter_cons, h1 p q hpq]
    split <;> simp only [List.map_cons, zipIdx_filter_eq h1 (k + 1) h]
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim

theorem watchNext_rel (ho : Ordered v) {a b : Node v} (h : NodeRen R a b) {r r' : Stepped v}
    (hr : SteppedRen R r r') :
    (watchNext a r).1 = (watchNext b r').1 ∧ WatchRel R.ctr (watchNext a r).2 (watchNext b r').2 := by
  unfold watchNext
  have hsteps : Forall2 (fun p q => p.1 = q.1 ∧ Forall2 (TrigRel R.ctr) p.2 q.2)
      ((v.deadlines.zip a.watch).map fun (deadline, trs) => watchStep deadline r.moment trs)
      ((v.deadlines.zip b.watch).map fun (deadline, trs) => watchStep deadline r'.moment trs) :=
    forall2_map_mem (fun p hp q hpq => by
      obtain ⟨deadline, trs⟩ := p; obtain ⟨deadline', trs'⟩ := q
      obtain ⟨hr1, hr2⟩ := hpq
      simp only at hr1 hr2 ⊢
      subst hr1
      exact watchStep_rel ho (List.of_mem_zip hp).1 hr.1.2.2.2.1 hr.2.2.1 hr2)
      (forall2_zip_same v.deadlines h.watch)
  exact ⟨zipIdx_filter_eq (fun _ _ h => h.1) 0 hsteps, forall2_map2 (fun _ _ h => h.2) hsteps⟩

theorem shownIds_rel {now now' : Int} {x x' : Input v} (hx : Input.Renaming R now now' x x') {r r' : Stepped v} (hr : SteppedRen R r r') :
    Multi (IdV.Rel R.ctr) (r.shownIds x) (r'.shownIds x') := by
  obtain ⟨-, ho, hev, hout⟩ := hr
  have hw : x.wraps = x'.wraps := by cases hx <;> rfl
  have hev' : Forall2 (Ty.rel0 R.ctr v.event) (x.shownEvents r.events) (x'.shownEvents r'.events) := by
    unfold Input.shownEvents
    rw [hw]
    split
    · exact forall2_drop 1 hev
    · exact hev
  unfold Stepped.shownIds
  refine Multi.append (Multi.append ?_ (Multi.flatMap (fun _ _ h => idsOf_rel h) (Multi.of_forall2 hev')))
    (Multi.flatMap (fun o o' h => ?_) (Multi.of_forall2 hout))
  · revert ho
    rcases r.outcome with _ | (_ | _ | _ | _ | _) <;>
      rcases r'.outcome with _ | (_ | _ | _ | _ | _) <;> intro ho <;> cases ho <;> first | exact Multi.nil | skip
    all_goals (rename_i hw; exact idsOf_rel hw)
  · obtain ⟨-, -, -, hw⟩ := h
    revert hw
    generalize o.payload = w
    generalize o'.payload = w'
    intro hw
    cases hw with | mk h => exact idsOf_rel h

theorem shownNext_rel (hmo : R.ctr.Mono) {a b : Node v} (h : NodeRen R a b) {x x' : Input v}
    (hx : Input.Renaming R a.state.now b.state.now x x') {r r' : Stepped v} (hr : SteppedRen R r r') :
    Forall2 (IdV.Rel R.ctr) (shownNext a x r) (shownNext b x' r') :=
  sortIds_rel hmo (Multi.filter (fun _ _ hxy => contains_rel (stateLeaves_rel idLeaf_rel hr.1) hxy)
    ((Multi.of_forall2 h.shown).append (Multi.filter (fun x y hxy => by
      rcases hxy with ⟨s, rfl, rfl⟩ | ⟨c, c', i, -, rfl, rfl⟩ <;> rfl) (shownIds_rel hx hr))))

theorem move_rel [Runnable v] (w : Written) (ho : Ordered v) (hmo : R.ctr.Mono) {a b : Node v} (h : NodeRen R a b) {x x' : Input v}
    (hx : Input.Renaming R a.state.now b.state.now x x') :
    classes v x (move w a x).result = classes v x' (move w b x').result ∧
      (∀ f, (move w a x).result.outcome = .halted (.fault f) ↔ (move w b x').result.outcome = .halted (.fault f)) ∧
      (move w a x).broken = (move w b x').broken ∧ Option.Rel (NodeRen R) (move w a x).next (move w b x').next ∧
      ((move w a x).result.outcome = .accepted ↔ (move w b x').result.outcome = .accepted) ∧
      inputKind v a.state x = inputKind v b.state x' ∧
      (move w a x).result.outcome.taken = (move w b x').result.outcome.taken := by
  have hr := step_ren ho hmo h.state hx
  have hw := watchNext_rel ho h hr
  have hro := hr.2.1
  refine ⟨classes_rel hx hr, fun f => ?_, hw.1, ?_, ?_, inputKind_rel h.state hx, ?_⟩
  · show (step v a.state x).outcome = .halted (.fault f) ↔ (step v b.state x').outcome = .halted (.fault f)
    revert hro
    rcases (step v a.state x).outcome with _ | (_ | _ | _ | _ | _) <;>
      rcases (step v b.state x').outcome with _ | (_ | _ | _ | _ | _) <;> intro hro <;> cases hro <;>
      simp
  · unfold move moveOf
    simp only
    revert hro hr hw
    generalize step v a.state x = ra
    generalize step v b.state x' = rb
    intro hr hw hro
    obtain ⟨st, oc, evs, out⟩ := ra
    obtain ⟨st', oc', evs', out'⟩ := rb
    dsimp only at hro ⊢
    rcases oc with _ | (_ | _ | _ | _ | _) <;>
      rcases oc' with _ | (_ | _ | _ | _ | _) <;>
      first | exact .none | exact .some h | (simp [Outcome.Renaming, Halt.Renaming] at hro; done) |
      (dsimp only; rw [Written.state_ren w hr.1]; cases w.state st' <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        first | exact .none | exact .some ⟨hr.1, shownNext_rel hmo h hx hr, hw.2⟩)
  · show (step v a.state x).outcome = .accepted ↔ (step v b.state x').outcome = .accepted
    revert hro
    rcases (step v a.state x).outcome with _ | (_ | _ | _ | _ | _) <;>
      rcases (step v b.state x').outcome with _ | (_ | _ | _ | _ | _) <;> intro hro <;> cases hro <;>
      simp
  · show (step v a.state x).outcome.taken = (step v b.state x').outcome.taken
    revert hro
    rcases (step v a.state x).outcome with _ | (_ | _ | _ | _ | _) <;>
      rcases (step v b.state x').outcome with _ | (_ | _ | _ | _ | _) <;> intro hro <;> cases hro <;>
      rfl

theorem option_rel_mono {α β : Type} {r s : α → β → Prop} (h : ∀ a b, r a b → s a b) :
    {x : Option α} → {y : Option β} → Option.Rel r x y → Option.Rel s x y
  | _, _, .none => .none
  | _, _, .some hab => .some (h _ _ hab)

theorem link_move [Runnable v] {P : List (AnySite T)} (chk : Ir.Checked P v) (ho : Ordered v) (w : Written)
    (sc : Tries T) {a b : Node v} (hl : Link a b) (ha : PendingInv P a.state) {x : Input v} (hx : x ∈ inputsOf sc a) :
    ∃ x' ∈ inputsOf sc b, classes v x (move w a x).result = classes v x' (move w b x').result ∧
      (∀ f, (move w a x).result.outcome = .halted (.fault f) ↔ (move w b x').result.outcome = .halted (.fault f)) ∧
      (move w a x).broken = (move w b x').broken ∧ Option.Rel Link (move w a x).next (move w b x').next ∧
      ((move w a x).result.outcome = .accepted ↔ (move w b x').result.outcome = .accepted) ∧
      inputKind v a.state x = inputKind v b.state x' ∧
      (move w a x).result.outcome.taken = (move w b x').result.outcome.taken := by
  obtain ⟨R, hmo, hwo, h⟩ := hl
  obtain ⟨x', hx', hxx⟩ := forall2_mem_left (inputsOf_rel chk ho hmo sc ha h) x hx
  obtain ⟨h1, h2, h3, h4, h5, h6, h8⟩ := move_rel w ho hmo h hxx
  exact ⟨x', hx', h1, h2, h3, option_rel_mono (fun _ _ hn => ⟨R, hmo, hwo, hn⟩) h4, h5, h6, h8⟩

end Moves

end Tazuna.Explore
