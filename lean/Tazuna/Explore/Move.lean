import Tazuna.Explore.Link
import Tazuna.Trace.ReplayOk
import Tazuna.Trace.WriteOk

/-! Related nodes move alike: from nodes `Link` relates, each input explore tries from the first has a related one it
tries from the second, and the two transitions show the same classes, fault and broken responses and reach related
nodes (`link_move`). -/

namespace Tazuna.Explore

open Tazuna.Ir Tazuna.Ir.Step

theorem perm_flatMap_congr {α β : Type} {f g : α → List β} :
    (xs : List α) → (∀ a ∈ xs, (f a).Perm (g a)) → (xs.flatMap f).Perm (xs.flatMap g)
  | [], _ => .refl _
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    exact (h x List.mem_cons_self).append (perm_flatMap_congr xs fun a ha => h a (List.mem_cons_of_mem _ ha))

section Ids
variable {R : ValRen}

mutual
theorem idsIn_rel : (t : Ty) → (x y : t.den0) → Ty.rel0 R t x y → Multi (IdV.Rel R) (idsIn t x) (idsIn t y)
  | .list t, _, _, h => Multi.flatMap (fun a b hab => idsIn_rel t a b hab) (Multi.of_forall2 h)
  | .bag t, _, _, h => Multi.flatMap (fun a b hab => idsIn_rel t a b hab) h
  | .table k v, _, _, h => Multi.flatMap (fun _ _ hab => (idsIn_rel k _ _ hab.1).append (idsIn_rel v _ _ hab.2)) h
  | .tuple ts, x, y, h => idssIn_rel ts x y h
  | .adt _ _ vs, x, y, h => idsAltsIn_rel vs x y h
  | .id, _, _, h => Multi.of_forall2 ⟨h, trivial⟩
  | .int, _, _, _ | .str, _, _, _ | .point _, _, _, _ | .fn .., _, _, _ | .param _, _, _, _ | .dsl .., _, _, _ | .span, _, _, _ | .bool, _, _, _ =>
    Multi.nil
theorem idssIn_rel : (ts : List Ty) → (x y : (Ty.semsWith Dsl.base ts).1) →
    Ty.relsWith Dsl.base (Dsl.rel0 R) R ts x y → Multi (IdV.Rel R) (idssIn ts x) (idssIn ts y)
  | [], (), (), _ => Multi.nil
  | t :: ts, (x, xs), (y, ys), ⟨h, hs⟩ => (idsIn_rel t x y h).append (idssIn_rel ts xs ys hs)
theorem idsAltsIn_rel : (vs : List (List Ty)) → (x y : (Ty.semAltsWith Dsl.base vs).1) →
    Ty.relAltsWith Dsl.base (Dsl.rel0 R) R vs x y → Multi (IdV.Rel R) (idsAltsIn vs x) (idsAltsIn vs y)
  | [], x, _, _ => nomatch x
  | fs :: _, .inl x, .inl y, h => idssIn_rel fs x y h
  | _ :: vs, .inr x, .inr y, h => idsAltsIn_rel vs x y h
  | _ :: _, .inl _, .inr _, h | _ :: _, .inr _, .inl _, h => h.elim
end

mutual
theorem instantsIn_rel : (t : Ty) → (x y : t.den0) → Ty.rel0 R t x y →
    Multi (R.point .ms) (instantsIn t x) (instantsIn t y)
  | .list t, _, _, h => Multi.flatMap (fun a b hab => instantsIn_rel t a b hab) (Multi.of_forall2 h)
  | .bag t, _, _, h => Multi.flatMap (fun a b hab => instantsIn_rel t a b hab) h
  | .table k v, _, _, h =>
    Multi.flatMap (fun _ _ hab => (instantsIn_rel k _ _ hab.1).append (instantsIn_rel v _ _ hab.2)) h
  | .tuple ts, x, y, h => instantssIn_rel ts x y h
  | .adt _ _ vs, x, y, h => instantsAltsIn_rel vs x y h
  | .point .ms, _, _, h => Multi.of_forall2 ⟨h, trivial⟩
  | .int, _, _, _ | .str, _, _, _ | .point .day, _, _, _ | .id, _, _, _ | .fn .., _, _, _ | .param _, _, _, _
  | .dsl .., _, _, _ | .span, _, _, _ | .bool, _, _, _ => Multi.nil
theorem instantssIn_rel : (ts : List Ty) → (x y : (Ty.semsWith Dsl.base ts).1) →
    Ty.relsWith Dsl.base (Dsl.rel0 R) R ts x y → Multi (R.point .ms) (instantssIn ts x) (instantssIn ts y)
  | [], (), (), _ => Multi.nil
  | t :: ts, (x, xs), (y, ys), ⟨h, hs⟩ => (instantsIn_rel t x y h).append (instantssIn_rel ts xs ys hs)
theorem instantsAltsIn_rel : (vs : List (List Ty)) → (x y : (Ty.semAltsWith Dsl.base vs).1) →
    Ty.relAltsWith Dsl.base (Dsl.rel0 R) R vs x y → Multi (R.point .ms) (instantsAltsIn vs x) (instantsAltsIn vs y)
  | [], x, _, _ => nomatch x
  | fs :: _, .inl x, .inl y, h => instantssIn_rel fs x y h
  | _ :: vs, .inr x, .inr y, h => instantsAltsIn_rel vs x y h
  | _ :: _, .inl _, .inr _, h | _ :: _, .inr _, .inl _, h => h.elim
end

variable (T : List TypeDecl)

mutual
theorem idsOf_perm : (t : Ty) → (x : t.den0) → (Ir.idsOf T t x).Perm (idsIn t x)
  | .list t, xs => by
    simp only [Ir.idsOf, idsIn]
    exact perm_flatMap_congr xs fun a _ => idsOf_perm t a
  | .bag t, xs => by
    simp only [Ir.idsOf, idsIn]
    exact ((List.mergeSort_perm _ _).flatMap_right _).trans (perm_flatMap_congr xs fun a _ => idsOf_perm t a)
  | .table k v, x => by
    simp only [Ir.idsOf, idsIn]
    exact ((List.mergeSort_perm _ _).flatMap_right _).trans
      (perm_flatMap_congr x.1 fun a _ => (idsOf_perm k a.1).append (idsOf_perm v a.2))
  | .tuple ts, x => idsOfs_perm ts x
  | .adt _ _ vs, x => idsOfAlts_perm vs x
  | .id, _ => .refl _
  | .int, _ | .str, _ | .point _, _ | .fn .., _ | .param _, _ | .dsl .., _ | .span, _ | .bool, _ => .refl _
theorem idsOfs_perm : (ts : List Ty) → (x : (Ty.semsWith Dsl.base ts).1) → (Ir.idsOfs T ts x).Perm (idssIn ts x)
  | [], () => .refl _
  | t :: ts, (x, xs) => (idsOf_perm t x).append (idsOfs_perm ts xs)
theorem idsOfAlts_perm : (vs : List (List Ty)) → (x : (Ty.semAltsWith Dsl.base vs).1) →
    (Ir.idsOfAlts T vs x).Perm (idsAltsIn vs x)
  | [], x => nomatch x
  | fs :: _, .inl x => idsOfs_perm fs x
  | _ :: vs, .inr y => idsOfAlts_perm vs y
end

theorem idsOf_rel {t : Ty} {x y : t.den0} (h : Ty.rel0 R t x y) :
    Multi (IdV.Rel R) (Ir.idsOf T t x) (Ir.idsOf T t y) :=
  ((idsIn_rel t x y h).perm_left (idsOf_perm T t x).symm).perm_right (idsOf_perm T t y).symm

end Ids

section StateIds
variable {v : ServiceV} {R : Renaming}

theorem machineIds_rel {r e : Ty} : {ms : List (MachineV r e)} → {l l' : Machines ms} → Machines.Renaming R.ctr l l' →
    Multi (IdV.Rel R.ctr) (l.toSigma.flatMap fun ⟨m, insts⟩ => insts.1.flatMap fun i => idsIn m.key i.key ++ idsIn m.state i.state)
      (l'.toSigma.flatMap fun ⟨m, insts⟩ => insts.1.flatMap fun i => idsIn m.key i.key ++ idsIn m.state i.state)
  | [], .nil, .nil, _ => Multi.nil
  | _ :: _, .cons _ _, .cons _ _, h => by
    simp only [PerMachine.toSigma_cons, List.flatMap_cons]
    exact (Multi.flatMap (fun _ _ hab => (idsIn_rel _ _ _ hab.1).append (idsIn_rel _ _ _ hab.2))
      (Multi.of_forall2 h.1)).append (machineIds_rel h.2)

theorem pendingIds_rel {e : Ty} {p q : Pending e} (h : Pending.Rel R p q) :
    Multi (IdV.Rel R.ctr) (pendingIds p) (pendingIds q) := by
  obtain ⟨id, snd, ext, req⟩ := p
  obtain ⟨id', snd', ext', req'⟩ := q
  obtain ⟨-, hs, -, hr⟩ := h
  have hfun : ∀ {t : Ty} {f g : Fun t}, Fun.Rel R.ctr f g → Multi (IdV.Rel R.ctr) (funIds f) (funIds g) := by
    intro t f g hf
    obtain ⟨env', rfl, he⟩ := hf
    exact idsIn_rel _ _ _ he
  refine ((Multi.append ?_ ?_).append ?_).append ?_
  · cases hs with
    | machine n hk => cases hk with | mk hk => exact idsIn_rel _ _ _ hk
    | reaction n => exact Multi.nil
  · cases hr with
    | mk _ _ _ _ hv _ _ => exact idsIn_rel _ _ _ hv
  · cases hr with
    | mk _ _ _ _ _ he _ =>
      cases he with
      | command => exact Multi.nil
      | query he => simpa [Ensures.get?] using hfun he
  · cases hr with
    | mk _ _ _ _ _ _ ha => exact hfun ha

theorem stateIds_rel {s s' : State v} (h : StateRen R s s') :
    Multi (IdV.Rel R.ctr) (stateIds s) (stateIds s') :=
  ((idsIn_rel _ _ _ h.1).append (machineIds_rel h.2.1)).append
    (Multi.flatMap (fun _ _ hab => pendingIds_rel hab) (Multi.of_forall2 h.2.2.1))

theorem machineInstants_rel {r e : Ty} : {ms : List (MachineV r e)} → {l l' : Machines ms} → Machines.Renaming R.ctr l l' →
    Multi (R.ctr.point .ms)
      (l.toSigma.flatMap fun ⟨m, insts⟩ => insts.1.flatMap fun i => instantsIn m.key i.key ++ instantsIn m.state i.state)
      (l'.toSigma.flatMap fun ⟨m, insts⟩ => insts.1.flatMap fun i => instantsIn m.key i.key ++ instantsIn m.state i.state)
  | [], .nil, .nil, _ => Multi.nil
  | _ :: _, .cons _ _, .cons _ _, h => by
    simp only [PerMachine.toSigma_cons, List.flatMap_cons]
    exact (Multi.flatMap (fun _ _ hab => (instantsIn_rel _ _ _ hab.1).append (instantsIn_rel _ _ _ hab.2))
      (Multi.of_forall2 h.1)).append (machineInstants_rel h.2)

theorem pendingInstants_rel {e : Ty} {p q : Pending e} (h : Pending.Rel R p q) :
    Multi (R.ctr.point .ms) (pendingInstants p) (pendingInstants q) := by
  obtain ⟨id, snd, ext, req⟩ := p
  obtain ⟨id', snd', ext', req'⟩ := q
  obtain ⟨-, hs, -, hr⟩ := h
  have hfun : ∀ {t : Ty} {f g : Fun t}, Fun.Rel R.ctr f g →
      Multi (R.ctr.point .ms) (funInstants f) (funInstants g) := by
    intro t f g hf
    obtain ⟨env', rfl, he⟩ := hf
    exact instantsIn_rel _ _ _ he
  refine ((Multi.append ?_ ?_).append ?_).append ?_
  · cases hs with
    | machine n hk => cases hk with | mk hk => exact instantsIn_rel _ _ _ hk
    | reaction n => exact Multi.nil
  · cases hr with
    | mk _ _ _ _ hv _ _ => exact instantsIn_rel _ _ _ hv
  · cases hr with
    | mk _ _ _ _ _ he _ =>
      cases he with
      | command => exact Multi.nil
      | query he => simpa [Ensures.get?] using hfun he
  · cases hr with
    | mk _ _ _ _ _ _ ha => exact hfun ha

theorem stateInstants_rel {s s' : State v} (h : StateRen R s s') :
    Multi (R.ctr.point .ms) (stateInstants s) (stateInstants s') :=
  ((instantsIn_rel _ _ _ h.1).append (machineInstants_rel h.2.1)).append
    (Multi.flatMap (fun _ _ hab => pendingInstants_rel hab) (Multi.of_forall2 h.2.2.1))

end StateIds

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

/-- Related ids, sorted and deduplicated, relate item by item. -/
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

theorem forall2_zip_same {κ : Type} : (ks : List κ) → {xs : List α} → {ys : List β} → Forall2 r xs ys →
    Forall2 (fun p q => p.1 = q.1 ∧ r p.2 q.2) (ks.zip xs) (ks.zip ys)
  | [], _, _, _ => by simp only [List.zip_nil_left]; trivial
  | _ :: _, [], [], _ => by simp only [List.zip_nil_right]; trivial
  | k :: ks, _ :: _, _ :: _, ⟨h, hs⟩ => ⟨⟨rfl, h⟩, forall2_zip_same ks hs⟩
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => h.elim

theorem forall2_map2 {r' : γ → δ → Prop} {f : α → γ} {g : β → δ} (hfg : ∀ a b, r a b → r' (f a) (g b)) :
    {xs : List α} → {ys : List β} → Forall2 r xs ys → Forall2 r' (xs.map f) (ys.map g)
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨hfg _ _ h, forall2_map2 hfg hs⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem forall2_map_mem {r' : γ → δ → Prop} {f : α → γ} {g : β → δ} :
    {xs : List α} → {ys : List β} → (∀ a ∈ xs, ∀ b, r a b → r' (f a) (g b)) → Forall2 r xs ys →
    Forall2 r' (xs.map f) (ys.map g)
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, hfg, ⟨h, hs⟩ =>
    ⟨hfg _ List.mem_cons_self _ h, forall2_map_mem (fun a ha b hab => hfg a (List.mem_cons_of_mem _ ha) b hab) hs⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim

theorem forall2_filterMap {r' : γ → δ → Prop} {f : α → Option γ} {g : β → Option δ}
    (hfg : ∀ a b, r a b → Option.Rel r' (f a) (g b)) :
    {xs : List α} → {ys : List β} → Forall2 r xs ys → Forall2 r' (xs.filterMap f) (ys.filterMap g)
  | [], [], _ => trivial
  | a :: _, b :: _, ⟨h, hs⟩ => by
    have := hfg a b h
    simp only [List.filterMap_cons]
    revert this
    cases f a <;> cases g b <;> intro ho <;> cases ho
    · exact forall2_filterMap hfg hs
    · exact ⟨by assumption, forall2_filterMap hfg hs⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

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

theorem pairwise_forall2 {p : α → α → Prop} {q : β → β → Prop} (hpq : ∀ a b a' b', r a b → r a' b' → (p a a' ↔ q b b')) :
    {xs : List α} → {ys : List β} → Forall2 r xs ys → (xs.Pairwise p ↔ ys.Pairwise q)
  | [], [], _ => by simp
  | a :: xs, b :: ys, ⟨hab, h⟩ => by
    simp only [List.pairwise_cons, pairwise_forall2 hpq h]
    refine and_congr_left fun _ => ⟨fun h' b' hb' => ?_, fun h' a' ha' => ?_⟩
    · obtain ⟨a', ha', hr⟩ := forall2_mem_right h b' hb'
      exact (hpq _ _ _ _ hab hr).1 (h' a' ha')
    · obtain ⟨b', hb', hr⟩ := forall2_mem_left h a' ha'
      exact (hpq _ _ _ _ hab hr).2 (h' b' hb')
  | [], _ :: _, h | _ :: _, [], h => h.elim

end Lists

section Domain
variable {v : ServiceV} {R : ValRen} {d d' : Domain}

/-- Domains whose leaves relate by `R`. -/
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
theorem candAlts_rel (hd : DomRel R d d') (p : Place) (i : Nat) : (vs : List (List Ty)) →
    Ty.comparabless vs = true → Forall2 (Ty.relAltsWith Dsl.base (Dsl.rel0 R) R vs) (candAlts d p i vs) (candAlts d' p i vs)
  | [], _ => trivial
  | fs :: vs, hc => by
    simp only [Ty.comparabless, Bool.and_eq_true] at hc
    simp only [candAlts]
    exact forall2_append
      (forall2_map2 (f := Sum.inl) (g := Sum.inl) (fun _ _ h => h) (candss_rel hd p (some i) 0 fs hc.1))
      (forall2_map2 (f := Sum.inr) (g := Sum.inr) (fun _ _ h => h) (candAlts_rel hd p i vs hc.2))
end

end Domain

section Nodes
variable {T : List TypeDecl} {v : ServiceV} {R : Renaming}

/-- Related nodes offer related ids, in the same order. -/
theorem ids_rel (hmo : R.ctr.Mono) {a b : Node v} (h : NodeRen R a b) (sc : Tries) (count : Nat) :
    Forall2 (IdV.Rel R.ctr) (a.ids sc count) (b.ids sc count) := by
  have hc : ∀ x ∈ (sc.named ++ anonNames sc.named count).map IdV.named, IdV.Rel R.ctr x x := fun x hx => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
    exact .inl ⟨s, rfl, rfl⟩
  have hs := sortIds_rel hmo ((Multi.filter (p := IdV.isNamed) (q := IdV.isNamed)
    (fun x y hxy => by rcases hxy with ⟨s, rfl, rfl⟩ | ⟨c, c', i, -, rfl, rfl⟩ <;> rfl) (stateIds_rel h.state)).append
    (Multi.of_forall2 (forall2_refl_of hc)))
  exact forall2_append h.shown hs

theorem point_add {P : ValRen} {a b : Int} (h : P.point .ms a b) (w : Int) : P.point .ms (a + w) (b + w) :=
  ValRen.point_ms_of (by rw [ValRen.point_ms_eq h]; omega)

theorem domainOf_rel (hmo : R.ctr.Mono) {a b : Node v} (h : NodeRen R a b) (sc : Tries) {ts ts' : List Int}
    (ht : Forall2 (R.ctr.point .ms) ts ts') (kind : DeclKind) (owner : Option String) (name : String) :
    DomRel R.ctr (domainOf sc a ts kind owner name) (domainOf sc b ts' kind owner name) :=
  ⟨rfl, rfl, rfl, ids_rel hmo h sc _, ht, rfl⟩

theorem timers_rel {records records' : v.records.den0} (hrec : Ty.rel0 R.ctr v.records records records') :
    {ms : List (MachineV v.records v.event)} → (∀ m ∈ ms, m.Equi) → {l l' : Machines ms} → Machines.Renaming R.ctr l l' →
    Forall2 (R.ctr.point .ms)
      (l.toSigma.flatMap fun ⟨_, insts⟩ => insts.1.filterMap fun i => (timerOf records i).map (·.1))
      (l'.toSigma.flatMap fun ⟨_, insts⟩ => insts.1.filterMap fun i => (timerOf records' i).map (·.1))
  | [], _, .nil, .nil, _ => trivial
  | m :: _, hms, .cons _ _, .cons _ _, h => by
    simp only [PerMachine.toSigma_cons, List.flatMap_cons]
    refine forall2_append (forall2_filterMap (fun i i' hi => ?_) h.1)
      (timers_rel hrec (fun m' h' => hms m' (List.mem_cons_of_mem _ h')) h.2)
    have ht := timerAt_rel (hms m List.mem_cons_self) hrec hi.1 hi.2
    unfold timerOf
    revert ht
    generalize m.timerAt records i.key i.state = x
    generalize m.timerAt records' i'.key i'.state = y
    intro ht
    cases ht with
    | none => exact .none
    | some hxy => exact .some hxy.1

theorem bounds_rel {records records' : v.records.den0} (hrec : Ty.rel0 R.ctr v.records records records') :
    {ms : List (MachineV v.records v.event)} → (∀ m ∈ ms, m.Equi) → {l l' : Machines ms} → Machines.Renaming R.ctr l l' →
    Forall2 (R.ctr.point .ms)
      (l.toSigma.flatMap fun ⟨m, insts⟩ => match m.bound with
        | some b => insts.1.filterMap fun i => (timerOf records i).map (·.1 + b)
        | none => [])
      (l'.toSigma.flatMap fun ⟨m, insts⟩ => match m.bound with
        | some b => insts.1.filterMap fun i => (timerOf records' i).map (·.1 + b)
        | none => [])
  | [], _, .nil, .nil, _ => trivial
  | m :: _, hms, .cons _ _, .cons _ _, h => by
    simp only [PerMachine.toSigma_cons, List.flatMap_cons]
    refine forall2_append ?_ (bounds_rel hrec (fun m' h' => hms m' (List.mem_cons_of_mem _ h')) h.2)
    cases hf : m.bound with
    | none => trivial
    | some b =>
      refine forall2_filterMap (fun i i' hi => ?_) h.1
      have ht := timerAt_rel (hms m List.mem_cons_self) hrec hi.1 hi.2
      unfold timerOf
      revert ht
      generalize m.timerAt records i.key i.state = x
      generalize m.timerAt records' i'.key i'.state = y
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

/-- Instants that relate up to order, sorted and deduplicated, relate item by item. -/
theorem sortInts_rel {P : ValRen} {l l' : List Int} (h : Multi (P.point .ms) l l') :
    Forall2 (P.point .ms) ((l.mergeSort (· ≤ ·)).eraseDups) ((l'.mergeSort (· ≤ ·)).eraseDups) := by
  obtain ⟨zs, hz, hp⟩ := h
  have h1 := eraseDups_sort_rel hz
  rwa [int_sort_perm_eq hp] at h1

/-- Related nodes hold related instants, up to order. -/
theorem held_rel (ho : Ordered T v) {a b : Node v} (h : NodeRen R a b) :
    Multi (R.ctr.point .ms) a.held b.held := by
  unfold Node.held
  simp only
  refine ((stateInstants_rel h.state).append (Multi.of_forall2
    (timers_rel h.state.1 ho.equi.machines h.state.2.1))).append (Multi.of_forall2
    (bounds_rel h.state.1 ho.equi.machines h.state.2.1)) |>.append (Multi.of_forall2 ?_)
  refine forall2_flatMap2 (fun x y hxy => ?_) (forall2_zip_same v.responses h.watch)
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

/-- Related nodes give related times to instant fields, in the same order. -/
theorem times_rel (ho : Ordered T v) (sc : Tries) {a b : Node v} (h : NodeRen R a b) :
    Forall2 (R.ctr.point .ms) (a.times sc) (b.times sc) :=
  around_rel (spread_rel _ (Multi.cons h.state.2.2.2.1 (held_rel ho h)))

/-- Related nodes move the clock to related times. -/
theorem clockTimes_rel (ho : Ordered T v) (sc : Tries) {a b : Node v} (h : NodeRen R a b) :
    Forall2 (R.ctr.point .ms) (a.clockTimes sc) (b.clockTimes sc) := by
  have hnow := h.state.2.2.2.1
  unfold Node.clockTimes
  refine eraseDups_sort_rel (forall2_map2 (fun x y hxy => ?_) (around_rel (Multi.cons hnow
    ((Multi.of_forall2 (forall2_map2 (fun w w' (e : w = w') => by subst e; exact point_add hnow w)
      (forall2_refl_of (xs := sc.scope.waits) fun _ _ => rfl))).append (spread_rel _ (held_rel ho h))))))
  have e1 := ValRen.point_ms_eq hnow
  have e2 := ValRen.point_ms_eq hxy
  exact ValRen.point_ms_of (by rw [e1, e2]; omega)

end Nodes

section Inputs
variable {T : List TypeDecl} {v : ServiceV} {R : Renaming}

theorem forall2_flatMap_same {α γ δ : Type} {r : γ → δ → Prop} {f : α → List γ} {g : α → List δ} :
    (xs : List α) → (∀ a ∈ xs, Forall2 r (f a) (g a)) → Forall2 r (xs.flatMap f) (xs.flatMap g)
  | [], _ => trivial
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    exact forall2_append (h x List.mem_cons_self) (forall2_flatMap_same xs fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem forall2_flatMap_mem {α β γ δ : Type} {r : α → β → Prop} {r' : γ → δ → Prop} {f : α → List γ}
    {g : β → List δ} : {xs : List α} → {ys : List β} → (∀ a ∈ xs, ∀ b, r a b → Forall2 r' (f a) (g b)) →
    Forall2 r xs ys → Forall2 r' (xs.flatMap f) (ys.flatMap g)
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, hfg, ⟨h, hs⟩ => by
    simp only [List.flatMap_cons]
    exact forall2_append (hfg _ List.mem_cons_self _ h)
      (forall2_flatMap_mem (fun a ha b hab => hfg a (List.mem_cons_of_mem _ ha) b hab) hs)
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim

theorem answerTy_comparable {o : Ty} {rj : Option Ty} (ho : o.comparable = true)
    (hj : ∀ j, rj = some j → j.comparable = true) : (answerTy o rj).comparable = true := by
  cases rj with
  | none => exact ho
  | some j => simp [answerTy, Ty.result, Ty.comparable, Ty.comparables, Ty.comparabless, ho, hj j rfl]

theorem machinesGet_ren {r e : Ty} {R : ValRen} : {ms : List (MachineV r e)} → {l l' : Machines ms} →
    Machines.Renaming R l l' → (j : Fin ms.length) → Insts.Renaming R (l.get j) (l'.get j)
  | _ :: _, .cons _ _, .cons _ _, h, ⟨0, _⟩ => h.1
  | _ :: _, .cons _ _, .cons _ _, h, ⟨j + 1, hj⟩ => machinesGet_ren h.2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩

theorem dueAt_ren {r e : Ty} {R : ValRen} {m : MachineV r e} (hm : m.Equi) {records records' : r.den0}
    (hrec : Ty.rel0 R r records records') {now now' : Int} (hnow : R.point .ms now now') {i i' : Instance m}
    (hi : Instance.Rel R i i') : dueAt records now i = dueAt records' now' i' := by
  have ht := timerAt_rel hm hrec hi.1 hi.2
  unfold dueAt timerOf
  revert ht
  generalize m.timerAt records i.key i.state = a
  generalize m.timerAt records' i'.key i'.state = b
  intro ht
  cases ht with
  | none => rfl
  | @some a b hab =>
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    exact decide_eq_decide.2 (ValRen.point_ms_iff hab.1 hnow).2.1

/-- Related nodes offer related clock lines to related times. -/
theorem clockLines_rel (ho : Ordered T v) {a b : Node v} (h : NodeRen R a b) {t t' : Int} (ht : R.ctr.point .ms t t') :
    Forall2 (Input.Renaming R) (clockLines a t) (clockLines b t') := by
  refine ⟨.clock ht .none, forall2_flatMap_same _ fun j _ => forall2_map2 (fun i i' hi => .clock ht (.some j hi.1))
    (forall2_filter (fun i i' hi => dueAt_ren (ho.equi.machines _ (List.get_mem _ _)) h.state.1 ht hi)
      (machinesGet_ren h.state.2.1 j))⟩

/-- Related nodes offer related inputs, in the same order. -/
theorem inputsOf_rel {P : List AnySite} (chk : Ir.Checked P T v) (ho : Ordered T v)
    (hmo : R.ctr.Mono) (sc : Tries) {a b : Node v} (ha : PendingInv P a.state) (h : NodeRen R a b) :
    Forall2 (Input.Renaming R) (inputsOf sc a) (inputsOf sc b) := by
  have hw : ∀ t ∈ v.wireTys, t.comparable = true := fun t ht => (Trace.wire_ordered chk ht).2
  have hcaller := hw _ Trace.caller_wire
  have hts := times_rel ho sc h
  unfold inputsOf
  simp only
  refine forall2_append (forall2_append (forall2_append (forall2_append ?_ ?_) ?_) ?_)
    (forall2_flatMap2 (fun _ _ ht => clockLines_rel ho h ht) (clockTimes_rel ho sc h))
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
    obtain ⟨id, snd, ext, req⟩ := p
    obtain ⟨id', snd', ext', req'⟩ := q
    obtain ⟨hid, -, hext, hreq⟩ := hpq
    cases hext
    cases hreq with
    | mk name input output rejection hval hholds hon =>
      exact forall2_map2 (fun x x' hx => Input.Renaming.answer hid (.mk hx)) (cands_rel (domainOf_rel hmo h sc hts _ _ name) _ _
        (answerTy_comparable (hw _ htys.2.1) fun j hj => hw _ (htys.2.2 j hj)))
  · refine forall2_flatMap_same _ fun i _ => ?_
    have hd := domainOf_rel hmo h sc hts .source (v.subscribes.get i).source (v.subscribes.get i).name
    exact forall2_map2 (fun x x' hx => Input.Renaming.event i hx) (cands_rel hd _ _ (hw _ (Trace.subscribe_wire i)))

end Inputs

section Written
variable {P : ValRen} (n : Option Nat)

theorem and_eq_and {a b c d : Bool} (h1 : a = b) (h2 : c = d) : (a && c) = (b && d) := by rw [h1, h2]

mutual
/-- A renaming keeps every collection's number of items, so values it relates are within the same bounds. -/
theorem Ty.atMost_rel : (t : Ty) → {x y : t.den0} → Ty.rel0 P t x y → Ty.atMost n t x = Ty.atMost n t y
  | .list t, xs, ys, h => by
    have h' : Forall2 (Ty.rel0 P t) (xs : List t.den0) (ys : List t.den0) := h
    simp only [Ty.atMost, forall2_length h', forall2_all_eq (fun _ _ he => Ty.atMost_rel t he) h']
  | .bag t, xs, ys, h => by
    have h' : Multi (Ty.rel0 P t) (xs : List t.den0) (ys : List t.den0) := h
    simp only [Ty.atMost, Multi.length_eq h', Multi.all_eq (fun _ _ he => Ty.atMost_rel t he) h']
  | .table k w, x, y, h => by
    have h' : Multi (fun e e' => Ty.rel0 P k e.1 e'.1 ∧ Ty.rel0 P w e.2 e'.2) x.1 y.1 := h
    have ha : (x.1.all fun e => Ty.atMost n k e.1 && Ty.atMost n w e.2) =
        y.1.all fun e => Ty.atMost n k e.1 && Ty.atMost n w e.2 :=
      Multi.all_eq (fun _ _ he => by rw [Ty.atMost_rel k he.1, Ty.atMost_rel w he.2]) h'
    simp only [Ty.atMost, Multi.length_eq h', ha]
  | .tuple ts, _, _, h => Ty.atMosts_rel ts h
  | .adt _ _ vs, _, _, h => Ty.atMostAlts_rel vs h
  | .int, _, _, _ | .str, _, _, _ | .bool, _, _, _ | .span, _, _, _ | .fn .., _, _, _ | .param _, _, _, _
  | .point _, _, _, _ | .id, _, _, _ | .dsl .., _, _, _ => rfl
theorem Ty.atMosts_rel : (ts : List Ty) → {x y : (Ty.semsWith Dsl.base ts).1} →
    Ty.relsWith Dsl.base (Dsl.rel0 P) P ts x y → Ty.atMosts n ts x = Ty.atMosts n ts y
  | [], _, _, _ => rfl
  | t :: ts, _, _, h => and_eq_and (Ty.atMost_rel t h.1) (Ty.atMosts_rel ts h.2)
theorem Ty.atMostAlts_rel : (vs : List (List Ty)) → {x y : (Ty.semAltsWith Dsl.base vs).1} →
    Ty.relAltsWith Dsl.base (Dsl.rel0 P) P vs x y → Ty.atMostAlts n vs x = Ty.atMostAlts n vs y
  | [], x, _, _ => nomatch x
  | fs :: _, .inl _, .inl _, h => Ty.atMosts_rel fs h
  | _ :: vs, .inr _, .inr _, h => Ty.atMostAlts_rel vs h
  | _ :: _, .inl _, .inr _, h | _ :: _, .inr _, .inl _, h => h.elim
end

theorem Ty.named_rel (m : Nat) : (t : Ty) → {x y : t.den0} → Ty.rel0 P t x y → Ty.named n m t x = Ty.named n m t y
  | .list t, xs, ys, h => by
    have h' : Forall2 (Ty.rel0 P t) (xs : List t.den0) (ys : List t.den0) := h
    simp only [Ty.named, forall2_length h', forall2_all_eq (fun _ _ he => Ty.atMost_rel n t he) h']
  | .bag t, xs, ys, h => by
    have h' : Multi (Ty.rel0 P t) (xs : List t.den0) (ys : List t.den0) := h
    simp only [Ty.named, Multi.length_eq h', Multi.all_eq (fun _ _ he => Ty.atMost_rel n t he) h']
  | .table k w, x, y, h => by
    have h' : Multi (fun e e' => Ty.rel0 P k e.1 e'.1 ∧ Ty.rel0 P w e.2 e'.2) x.1 y.1 := h
    have ha : (x.1.all fun e => Ty.atMost n k e.1 && Ty.atMost n w e.2) =
        y.1.all fun e => Ty.atMost n k e.1 && Ty.atMost n w e.2 :=
      Multi.all_eq (fun _ _ he => by rw [Ty.atMost_rel n k he.1, Ty.atMost_rel n w he.2]) h'
    simp only [Ty.named, Multi.length_eq h', ha]
  | .tuple _, _, _, h | .adt .., _, _, h | .int, _, _, h | .str, _, _, h | .bool, _, _, h | .span, _, _, h
  | .fn .., _, _, h | .param _, _, _, h | .point _, _, _, h | .id, _, _, h | .dsl .., _, _, h => Ty.atMost_rel n _ h

theorem Written.fieldsFrom_rel (w : Written) : (j : Nat) → (ts : List Ty) → {x y : (Ty.semsWith Dsl.base ts).1} →
    Ty.relsWith Dsl.base (Dsl.rel0 P) P ts x y → w.fieldsFrom j ts x = w.fieldsFrom j ts y
  | _, [], _, _, _ => rfl
  | j, t :: ts, x, y, h => by
    have hf : w.field j t x.1 = w.field j t y.1 := by
      unfold Written.field
      split
      · exact Ty.named_rel _ _ t h.1
      · exact Ty.atMost_rel _ t h.1
    exact and_eq_and hf (Written.fieldsFrom_rel w (j + 1) ts h.2)

theorem Written.alts_rel (w : Written) : (vs : List (List Ty)) → {x y : (Ty.semAltsWith Dsl.base vs).1} →
    Ty.relAltsWith Dsl.base (Dsl.rel0 P) P vs x y → w.alts vs x = w.alts vs y
  | [], x, _, _ => nomatch x
  | fs :: _, .inl _, .inl _, h => Written.fieldsFrom_rel w 0 fs h
  | _ :: vs, .inr _, .inr _, h => Written.alts_rel w vs h
  | _ :: _, .inl _, .inr _, h | _ :: _, .inr _, .inl _, h => h.elim

theorem Written.records_rel (w : Written) : (t : Ty) → {x y : t.den0} → Ty.rel0 P t x y →
    w.records t x = w.records t y
  | .adt _ _ vs, _, _, h => Written.alts_rel w vs h
  | .list _, _, _, h | .bag _, _, _, h | .table .., _, _, h | .tuple _, _, _, h | .int, _, _, h | .str, _, _, h
  | .bool, _, _, h | .span, _, _, h | .fn .., _, _, h | .param _, _, _, h | .point _, _, _, h | .id, _, _, h
  | .dsl .., _, _, h => Ty.atMost_rel w.atMost _ h

theorem Written.instances_rel (w : Written) {r e : Ty} : (ms : List (MachineV r e)) → {l l' : Step.Machines ms} →
    Step.Machines.Renaming P l l' → w.instances ms l = w.instances ms l'
  | [], .nil, .nil, _ => rfl
  | m :: ms, .cons l _, .cons l' _, h => by
    have ha : (l.1.all fun i => Ty.atMost w.atMost m.key i.key && Ty.atMost w.atMost m.state i.state) =
        l'.1.all fun i => Ty.atMost w.atMost m.key i.key && Ty.atMost w.atMost m.state i.state :=
      forall2_all_eq (fun _ _ hi => by rw [Ty.atMost_rel w.atMost m.key hi.1, Ty.atMost_rel w.atMost m.state hi.2]) h.1
    simp only [Written.instances, forall2_length h.1, Written.instances_rel w ms h.2, ha]

/-- A renaming keeps a state within the written bounds or past them: explore keeps related states alike. -/
theorem Written.state_ren (w : Written) {v : ServiceV} {R : Renaming} {s s' : State v} (h : Step.StateRen R s s') :
    w.state s = w.state s' := by
  simp only [Written.state, Written.records_rel w _ h.1, Written.instances_rel w _ h.2.1]

end Written

section Moves
variable {T : List TypeDecl} {v : ServiceV} {R : Renaming}

theorem altIndex_rel {P : ValRen} : (vs : List (List Ty)) → {x y : (Ty.semAltsWith Dsl.base vs).1} →
    Ty.relAltsWith Dsl.base (Dsl.rel0 P) P vs x y → altIndex vs x = altIndex vs y
  | [], x, _, _ => nomatch x
  | _ :: _, .inl _, .inl _, _ => rfl
  | _ :: vs, .inr _, .inr _, h => by simp only [altIndex, altIndex_rel vs h]
  | _ :: _, .inl _, .inr _, h | _ :: _, .inr _, .inl _, h => h.elim

theorem variantOf_rel {P : ValRen} : {t : Ty} → {x y : t.den0} → Ty.rel0 P t x y → variantOf T t x = variantOf T t y
  | .adt _ _ vs, _, _, h => by simp only [variantOf, altIndex_rel vs h]
  | .int, _, _, _ | .str, _, _, _ | .list _, _, _, _ | .tuple _, _, _, _ | .fn .., _, _, _ | .param _, _, _, _
  | .bag _, _, _, _ | .table .., _, _, _ | .point _, _, _, _ | .span, _, _, _ | .id, _, _, _ | .dsl .., _, _, _ => rfl
  | .bool, _, _, h => by obtain rfl : _ = _ := h; rfl

theorem _root_.Tazuna.Ir.RequestV.Rel.name_eq {P : ValRen} {e : Ty} {r r' : RequestV e} (h : RequestV.Rel P r r') : r.name = r'.name := by
  cases h; rfl

/-- Related inputs from related states are of one kind: the kind reads names, constructors and the pending request an
answer names, which a renaming keeps. -/
theorem inputKind_rel {s s' : State v} (hs : StateRen R s s') {x x' : Input v} (hx : Input.Renaming R x x') :
    inputKind T v s x = inputKind T v s' x' := by
  cases hx with
  | command i _ hx => simp only [inputKind, kindVariant, variantOf_rel hx]
  | query i _ hx => simp only [inputKind, kindVariant, variantOf_rel hx]
  | event i hx => simp only [inputKind, kindVariant, variantOf_rel hx]
  | clock _ htm => cases htm <;> rfl
  | @answer to to' w w' hto hw =>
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

theorem classes_rel {x x' : Input v} (hx : Input.Renaming R x x') {r r' : Result v} (hr : ResultRen R r r') :
    classes T v x r = classes T v x' r' := by
  obtain ⟨-, ho, hev, hout⟩ := hr
  unfold classes
  rw [forall2_map_eq _ (fun ev => BehaviorTarget.event (variantOf T v.event ev)) (fun _ _ h => by rw [variantOf_rel h]) hev,
    forall2_map_eq (fun o => BehaviorTarget.request o.external o.name) (fun o => BehaviorTarget.request o.external o.name)
      (fun _ _ h => by rw [h.2.1, h.2.2.1]) hout]
  congr 1
  revert ho
  rcases r.outcome with _ | (_ | _ | _ | _ | _) <;>
    rcases r'.outcome with _ | (_ | _ | _ | _ | _) <;> intro ho <;> cases ho <;> cases hx <;> try rfl
  all_goals first
    | (simp only [answerClasses]; done)
    | (cases ‹Inadmissible› <;> rfl)
    | (rename_i h _ _ _ _ _ _ _; simp only [answerClasses, variantOf_rel h])

/-- Waiting triggers related by `R`. -/
abbrev TrigRel (R : ValRen) (a b : v.event.den0 × Int) : Prop := Ty.rel0 R v.event a.1 b.1 ∧ R.point .ms a.2 b.2

theorem watchStep_rel (ho : Ordered T v) {resp : ResponseV v.records v.event} (hresp : resp ∈ v.responses)
    {m m' : Moment v.event} (ht : R.ctr.point .ms m.time m'.time) (hev : Forall2 (Ty.rel0 R.ctr v.event) m.events m'.events)
    {trs trs' : List (v.event.den0 × Int)} (htrs : Forall2 (TrigRel R.ctr) trs trs') :
    (watchStep resp m trs).1 = (watchStep resp m' trs').1 ∧
      Forall2 (TrigRel R.ctr) (watchStep resp m trs).2 (watchStep resp m' trs').2 := by
  have hself := (ho.equi.self R.ctr).responses resp hresp
  have hans : ∀ a a', Ty.rel0 R.ctr v.event a a' → resp.answers a m = resp.answers a' m' := fun a a' ha =>
    forall2_any (fun e e' he => toBool_rel (hself.then_.fn (a, e, ()) (a', e', ()) ⟨ha, he, trivial⟩)) hev
  have hop : ∀ a a', Ty.rel0 R.ctr v.event a a' → resp.opens a = resp.opens a' := fun a a' ha =>
    toBool_rel (hself.after.fn (a, ()) (a', ()) ⟨ha, trivial⟩)
  have hlate : ∀ a b : v.event.den0 × Int, TrigRel R.ctr a b → decide (m.time > a.2 + (resp.withinNat : Int)) =
      decide (m'.time > b.2 + (resp.withinNat : Int)) := fun a b hab => by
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

theorem watchNext_rel (ho : Ordered T v) {a b : Node v} (h : NodeRen R a b) {r r' : Result v}
    (hr : ResultRen R r r') :
    (watchNext a r).1 = (watchNext b r').1 ∧ WatchRel R.ctr (watchNext a r).2 (watchNext b r').2 := by
  unfold watchNext
  have hsteps : Forall2 (fun p q => p.1 = q.1 ∧ Forall2 (TrigRel R.ctr) p.2 q.2)
      ((v.responses.zip a.watch).map fun (resp, trs) => watchStep resp r.moment trs)
      ((v.responses.zip b.watch).map fun (resp, trs) => watchStep resp r'.moment trs) :=
    forall2_map_mem (fun p hp q hpq => by
      obtain ⟨resp, trs⟩ := p; obtain ⟨resp', trs'⟩ := q
      obtain ⟨hr1, hr2⟩ := hpq
      simp only at hr1 hr2 ⊢
      subst hr1
      exact watchStep_rel ho (List.of_mem_zip hp).1 hr.1.2.2.2.1 hr.2.2.1 hr2)
      (forall2_zip_same v.responses h.watch)
  exact ⟨zipIdx_filter_eq (fun _ _ h => h.1) 0 hsteps, forall2_map2 (fun _ _ h => h.2) hsteps⟩

theorem shownIds_rel {r r' : Result v} (hr : ResultRen R r r') :
    Multi (IdV.Rel R.ctr) (r.shownIds T) (r'.shownIds T) := by
  obtain ⟨-, ho, hev, hout⟩ := hr
  unfold Result.shownIds
  refine Multi.append (Multi.append ?_ (Multi.flatMap (fun _ _ h => idsOf_rel T h) (Multi.of_forall2 hev)))
    (Multi.flatMap (fun o o' h => ?_) (Multi.of_forall2 hout))
  · revert ho
    rcases r.outcome with _ | (_ | _ | _ | _ | _) <;>
      rcases r'.outcome with _ | (_ | _ | _ | _ | _) <;> intro ho <;> cases ho <;> first | exact Multi.nil | skip
    all_goals (rename_i hw; exact idsOf_rel T hw)
  · obtain ⟨-, -, -, hw⟩ := h
    revert hw
    generalize o.input = w
    generalize o'.input = w'
    intro hw
    cases hw with | mk h => exact idsOf_rel T h

theorem shownNext_rel (hmo : R.ctr.Mono) {a b : Node v} (h : NodeRen R a b) {r r' : Result v}
    (hr : ResultRen R r r') : Forall2 (IdV.Rel R.ctr) (shownNext T a r) (shownNext T b r') :=
  sortIds_rel hmo (Multi.filter (fun _ _ hxy => contains_rel (stateIds_rel hr.1) hxy)
    ((Multi.of_forall2 h.shown).append (Multi.filter (fun x y hxy => by
      rcases hxy with ⟨s, rfl, rfl⟩ | ⟨c, c', i, -, rfl, rfl⟩ <;> rfl) (shownIds_rel hr))))

/-- Related nodes on related inputs show the same classes, the same fault and the same broken responses, reach
related nodes, break the same commute targets in their cascades, and take place alike. -/
theorem move_rel (w : Written) (ho : Ordered T v) (hmo : R.ctr.Mono) {a b : Node v} (h : NodeRen R a b) {x x' : Input v}
    (hx : Input.Renaming R x x') :
    classes T v x (move T w a x).result = classes T v x' (move T w b x').result ∧
      (∀ f, (move T w a x).result.outcome = .halted (.fault f) ↔ (move T w b x').result.outcome = .halted (.fault f)) ∧
      (move T w a x).broken = (move T w b x').broken ∧ Option.Rel (NodeRen R) (move T w a x).next (move T w b x').next ∧
      ((move T w a x).result.outcome = .accepted ↔ (move T w b x').result.outcome = .accepted) ∧
      inputKind T v a.state x = inputKind T v b.state x' ∧
      (∀ k1 k2, (commuteBreak T a.state x k1 k2).isSome = (commuteBreak T b.state x' k1 k2).isSome) ∧
      (move T w a x).result.outcome.taken = (move T w b x').result.outcome.taken := by
  have hr := step_ren ho hmo h.state hx
  have hw := watchNext_rel ho h hr
  have hro := hr.2.1
  refine ⟨classes_rel hx hr, fun f => ?_, hw.1, ?_, ?_, inputKind_rel h.state hx,
    commuteBreak_ren ho hmo h.state hx, ?_⟩
  · show (step T v a.state x).outcome = .halted (.fault f) ↔ (step T v b.state x').outcome = .halted (.fault f)
    revert hro
    rcases (step T v a.state x).outcome with _ | (_ | _ | _ | _ | _) <;>
      rcases (step T v b.state x').outcome with _ | (_ | _ | _ | _ | _) <;> intro hro <;> cases hro <;>
      simp
  · unfold move moveOf
    simp only
    revert hro hr hw
    generalize step T v a.state x = ra
    generalize step T v b.state x' = rb
    intro hr hw hro
    obtain ⟨st, oc, evs, out⟩ := ra
    obtain ⟨st', oc', evs', out'⟩ := rb
    dsimp only at hro ⊢
    rcases oc with _ | (_ | _ | _ | _ | _) <;>
      rcases oc' with _ | (_ | _ | _ | _ | _) <;>
      first | exact .none | (simp [Outcome.Renaming, Halt.Renaming] at hro; done) |
      (dsimp only; rw [Written.state_ren w hr.1]; cases w.state st' <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        first | exact .none | exact .some ⟨hr.1, shownNext_rel hmo h hr, hw.2⟩)
  · show (step T v a.state x).outcome = .accepted ↔ (step T v b.state x').outcome = .accepted
    revert hro
    rcases (step T v a.state x).outcome with _ | (_ | _ | _ | _ | _) <;>
      rcases (step T v b.state x').outcome with _ | (_ | _ | _ | _ | _) <;> intro hro <;> cases hro <;>
      simp
  · show (step T v a.state x).outcome.taken = (step T v b.state x').outcome.taken
    revert hro
    rcases (step T v a.state x).outcome with _ | (_ | _ | _ | _ | _) <;>
      rcases (step T v b.state x').outcome with _ | (_ | _ | _ | _ | _) <;> intro hro <;> cases hro <;>
      rfl

theorem option_rel_mono {α β : Type} {r s : α → β → Prop} (h : ∀ a b, r a b → s a b) :
    {x : Option α} → {y : Option β} → Option.Rel r x y → Option.Rel s x y
  | _, _, .none => .none
  | _, _, .some hab => .some (h _ _ hab)

/-- From linked nodes, each input explore tries from the first has one it tries from the second whose transition shows
the same classes, fault and broken responses, reaches a linked node, is accepted where the first is, is of the
first's kind, breaks the same commute targets, and takes place where the first does. -/
theorem link_move {P : List AnySite} (chk : Ir.Checked P T v) (ho : Ordered T v) (w : Written)
    (sc : Tries) {a b : Node v} (hl : Link a b) (ha : PendingInv P a.state) {x : Input v} (hx : x ∈ inputsOf sc a) :
    ∃ x' ∈ inputsOf sc b, classes T v x (move T w a x).result = classes T v x' (move T w b x').result ∧
      (∀ f, (move T w a x).result.outcome = .halted (.fault f) ↔ (move T w b x').result.outcome = .halted (.fault f)) ∧
      (move T w a x).broken = (move T w b x').broken ∧ Option.Rel Link (move T w a x).next (move T w b x').next ∧
      ((move T w a x).result.outcome = .accepted ↔ (move T w b x').result.outcome = .accepted) ∧
      inputKind T v a.state x = inputKind T v b.state x' ∧
      (∀ k1 k2, (commuteBreak T a.state x k1 k2).isSome = (commuteBreak T b.state x' k1 k2).isSome) ∧
      (move T w a x).result.outcome.taken = (move T w b x').result.outcome.taken := by
  obtain ⟨R, hmo, h⟩ := hl
  obtain ⟨x', hx', hxx⟩ := forall2_mem_left (inputsOf_rel chk ho hmo sc ha h) x hx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := move_rel w ho hmo h hxx
  exact ⟨x', hx', h1, h2, h3, option_rel_mono (fun _ _ hn => ⟨R, hmo, hn⟩) h4, h5, h6, h7, h8⟩

end Moves

end Tazuna.Explore
