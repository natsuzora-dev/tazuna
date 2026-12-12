import Tazuna.Explore.Sound

/-! Linked nodes share their key: the converse of `key_link`. Explore keys a node by its state with each step counter
and wire id replaced by its rank and each instant moved by the node's time, so a renaming that keeps both orders and
moves all instants alike leaves the key as it was. -/

namespace Tazuna.Explore

open Tazuna.Ir Tazuna.Ir.Step

variable {v : ServiceV}

theorem multi_map_perm {α β γ : Type} {r : α → β → Prop} {f : α → γ} {g : β → γ} (h : ∀ a b, r a b → f a = g b)
    {xs : List α} {ys : List β} (hm : Multi r xs ys) : (xs.map f).Perm (ys.map g) := by
  obtain ⟨zs, hz, hp⟩ := hm
  rw [forall2_map_eq f g h hz]
  exact hp.map g

section Write
variable {σ σ' : Nat → Nat} {δ δ' : Int} {R : ValRen}

attribute [local instance] lexOrd in
mutual
theorem keyBy_write (hR : ∀ c c', R.rel c c' → σ c = σ' c') (hsh : R.shift = δ - δ') :
    (t : Ty) → (x y : t.den0) → Ty.rel0 R t x y → Ty.canonBy σ δ t x = Ty.canonBy σ' δ' t y
  | .int, x, y, h | .span, x, y, h => by obtain rfl : x = y := h; rfl
  | .bool, x, y, h => by obtain rfl : x = y := h; cases x <;> rfl
  | .str, x, y, h => by obtain rfl : x = y := h; rfl
  | .point .ms, x, y, h => by
    have h : (show Int from y) = (show Int from x) + R.shift := h
    show ErlangTerm.int ((show Int from x) + δ) = ErlangTerm.int ((show Int from y) + δ')
    generalize (show Int from x) = a at h ⊢
    generalize (show Int from y) = b at h ⊢
    rw [h, hsh]
    congr 1
    omega
  | .point .day, x, y, h => by obtain rfl : x = y := h; rfl
  | .id, x, y, h => by
    rcases h with ⟨s, rfl, rfl⟩ | ⟨c, c', i, hc, rfl, rfl⟩
    · rfl
    · simp only [Ty.canonBy, hR c c' hc]
  | .list t, xs, ys, h => by
    simp only [Ty.canonBy]
    rw [forall2_map_eq _ _ (fun a b h => keyBy_write hR hsh t a b h) h]
  | .bag t, xs, ys, h => by
    simp only [Ty.canonBy]
    rw [(ErlangTerm.sort_eq_iff _ _).2 (multi_map_perm (fun a b h => keyBy_write hR hsh t a b h) h)]
  | .table k w, x, y, h => by
    simp only [Ty.canonBy]
    rw [(ErlangTerm.sort_eq_iff _ _).2 (multi_map_perm (fun a b h => by
      rw [keyBy_write hR hsh k _ _ h.1, keyBy_write hR hsh w _ _ h.2]) h)]
  | .tuple ts, x, y, h => by
    simp only [Ty.canonBy]
    rw [keysBy_write hR hsh ts x y h]
  | .adt _ _ vs, x, y, h => keyAltsBy_write hR hsh 0 vs x y h
  | .param _, _, _, _ => rfl
  | .fn .., _, _, _ => rfl
  | .dsl k _, x, y, h => by
    cases k
    case fresh =>
      have h : R.rel x y := h
      simp only [Ty.canonBy, hR _ _ h]
    all_goals rfl
theorem keysBy_write (hR : ∀ c c', R.rel c c' → σ c = σ' c') (hsh : R.shift = δ - δ') :
    (ts : List Ty) → (x y : (Ty.semsWith Dsl.base ts).1) → Ty.relsWith Dsl.base (Dsl.rel0 R) R ts x y →
    Ty.canonsBy σ δ ts x = Ty.canonsBy σ' δ' ts y
  | [], (), (), _ => rfl
  | t :: ts, (x, xs), (y, ys), h => by
    simp only [Ty.canonsBy, keyBy_write hR hsh t x y h.1, keysBy_write hR hsh ts xs ys h.2]
theorem keyAltsBy_write (hR : ∀ c c', R.rel c c' → σ c = σ' c') (hsh : R.shift = δ - δ') (k : Nat) :
    (vs : List (Alt Ty)) → (x y : (Ty.semAltsWith Dsl.base vs).1) → Ty.relAltsWith Dsl.base (Dsl.rel0 R) R vs x y →
    Ty.canonAltsBy σ δ k vs x = Ty.canonAltsBy σ' δ' k vs y
  | [], x, _, _ => nomatch x
  | ⟨_, fs⟩ :: _, .inl x, .inl y, h => by
    simp only [Ty.canonAltsBy, keyFieldsBy_write hR hsh fs x y h]
  | _ :: vs, .inr x, .inr y, h => keyAltsBy_write hR hsh (k + 1) vs x y h
  | _ :: _, .inl _, .inr _, h | _ :: _, .inr _, .inl _, h => h.elim
theorem keyFieldsBy_write (hR : ∀ c c', R.rel c c' → σ c = σ' c') (hsh : R.shift = δ - δ') :
    (ts : List (Field Ty)) → (x y : (Ty.semFieldsWith Dsl.base ts).1) →
    Ty.relFieldsWith Dsl.base (Dsl.rel0 R) R ts x y → Ty.canonFieldsBy σ δ ts x = Ty.canonFieldsBy σ' δ' ts y
  | [], (), (), _ => rfl
  | ⟨_, t⟩ :: ts, (x, xs), (y, ys), h => by
    simp only [Ty.canonFieldsBy, keyBy_write hR hsh t x y h.1, keyFieldsBy_write hR hsh ts xs ys h.2]
end

end Write

section Leaves
variable {R : ValRen}

mutual
/-- Related values hold related step counters, as multisets. -/
theorem leaves_multi : (t : Ty) → (x y : t.den0) → Ty.rel0 R t x y →
    Multi R.rel (leavesIn ctrLeaf t x) (leavesIn ctrLeaf t y)
  | .int, _, _, _ | .span, _, _, _ | .bool, _, _, _ | .str, _, _, _ | .point _, _, _, _ | .param _, _, _, _
  | .fn .., _, _, _ => by simp only [leavesIn, ctrLeaf]; exact Multi.nil
  | .id, x, y, h => by
    rcases h with ⟨s, rfl, rfl⟩ | ⟨c, c', i, hc, rfl, rfl⟩
    · simp only [leavesIn, ctrLeaf]; exact Multi.nil
    · simp only [leavesIn, ctrLeaf]; exact Multi.cons hc Multi.nil
  | .list t, xs, ys, h => Multi.flatMap (fun a b h => leaves_multi t a b h) (Multi.of_forall2 h)
  | .bag t, xs, ys, h => Multi.flatMap (fun a b h => leaves_multi t a b h) h
  | .table k w, x, y, h =>
    Multi.flatMap (fun a b h => (leaves_multi k _ _ h.1).append (leaves_multi w _ _ h.2)) h
  | .tuple ts, x, y, h => leavess_multi ts x y h
  | .adt _ _ vs, x, y, h => leavesAlts_multi vs x y h
  | .dsl k _, x, y, h => by
    cases k
    case fresh =>
      have h : R.rel x y := h
      simp only [leavesIn, ctrLeaf]; exact Multi.cons h Multi.nil
    all_goals simp only [leavesIn, ctrLeaf]; exact Multi.nil
theorem leavess_multi : (ts : List Ty) → (x y : (Ty.semsWith Dsl.base ts).1) →
    Ty.relsWith Dsl.base (Dsl.rel0 R) R ts x y → Multi R.rel (leavessIn ctrLeaf ts x) (leavessIn ctrLeaf ts y)
  | [], (), (), _ => Multi.nil
  | t :: ts, (x, xs), (y, ys), h => (leaves_multi t x y h.1).append (leavess_multi ts xs ys h.2)
theorem leavesAlts_multi : (vs : List (Alt Ty)) → (x y : (Ty.semAltsWith Dsl.base vs).1) →
    Ty.relAltsWith Dsl.base (Dsl.rel0 R) R vs x y → Multi R.rel (leavesAltsIn ctrLeaf vs x) (leavesAltsIn ctrLeaf vs y)
  | [], x, _, _ => nomatch x
  | ⟨_, fs⟩ :: _, .inl x, .inl y, h => leaveFields_multi fs x y h
  | _ :: vs, .inr x, .inr y, h => leavesAlts_multi vs x y h
  | _ :: _, .inl _, .inr _, h | _ :: _, .inr _, .inl _, h => h.elim
theorem leaveFields_multi : (ts : List (Field Ty)) → (x y : (Ty.semFieldsWith Dsl.base ts).1) →
    Ty.relFieldsWith Dsl.base (Dsl.rel0 R) R ts x y → Multi R.rel (leaveFieldsIn ctrLeaf ts x) (leaveFieldsIn ctrLeaf ts y)
  | [], (), (), _ => Multi.nil
  | ⟨_, t⟩ :: ts, (x, xs), (y, ys), h => (leaves_multi t x y h.1).append (leaveFields_multi ts xs ys h.2)
end

theorem funLeaves_multi {t : Ty} {f g : Fun t} (h : Fun.Rel R f g) :
    Multi R.rel (funLeaves ctrLeaf f) (funLeaves ctrLeaf g) := by
  obtain ⟨env', rfl, h⟩ := h
  exact leaves_multi _ _ _ h

theorem requesterLeaves_multi {a b : Requester} (h : Requester.Rel R a b) :
    Multi R.rel (requesterLeaves ctrLeaf a) (requesterLeaves ctrLeaf b) := by
  cases h with
  | machine n hk => cases hk with | mk h => exact leaves_multi _ _ _ h
  | reaction n => exact Multi.nil

theorem pendingLeaves_multi {R : Renaming} {e : Ty} {p q : Pending e} (h : Pending.Rel R p q) :
    Multi R.ctr.rel (pendingLeaves ctrLeaf p) (pendingLeaves ctrLeaf q) := by
  obtain ⟨id, snd, ext, xr⟩ := p
  obtain ⟨id', snd', ext', xr'⟩ := q
  obtain ⟨-, hsnd, -, hreq⟩ := h
  cases hreq with
  | mk name payload result rej hval hens hon =>
    refine (((requesterLeaves_multi hsnd).append (leaves_multi _ _ _ hval)).append ?_).append (funLeaves_multi hon)
    cases hens with
    | command => exact Multi.nil
    | query hf => simpa [Ensures.get?] using funLeaves_multi hf

theorem machineLeaves_multi {r e : Ty} : {ms : List (MachineV r e)} → {l l' : Machines ms} → Machines.Renaming R l l' →
    Multi R.rel (machineLeaves ctrLeaf l) (machineLeaves ctrLeaf l')
  | [], .nil, .nil, _ => Multi.nil
  | _ :: _, .cons a rest, .cons a' rest', hh => by
    obtain ⟨h, hrest⟩ := hh
    simp only [machineLeaves, PerMachine.toSigma_cons, List.flatMap_cons] at hrest ⊢
    exact (Multi.flatMap (fun i j hij => (leaves_multi _ _ _ hij.1).append (leaves_multi _ _ _ hij.2))
      (Multi.of_forall2 h)).append (machineLeaves_multi hrest)

end Leaves

section Rank

theorem rankIn_count {cs : Array Nat} (hs : ∀ i j (hi : i < cs.size) (hj : j < cs.size), i ≤ j → cs[i] ≤ cs[j])
    (x : Nat) : rankIn cs x = (cs.toList.filter (· < x)).length := by
  obtain ⟨hle, hlt, hge⟩ := rankIn_spec (x := x) hs
  rw [← List.take_append_drop (rankIn cs x) cs.toList, List.filter_append, List.length_append,
    List.filter_eq_self.2, List.filter_eq_nil_iff.2]
  · simp only [List.length_take, Array.length_toList, List.length_nil, Nat.add_zero]
    omega
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simp only [List.getElem_drop, Array.getElem_toList, decide_eq_true_eq, Nat.not_lt]
    simp only [List.length_drop, Array.length_toList] at hi
    exact hge _ (by omega) (by omega)
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simp only [List.getElem_take, Array.getElem_toList, decide_eq_true_eq]
    simp only [List.length_take, Array.length_toList] at hi
    exact hlt _ (by omega) (by omega)

variable {R : PartialBijection}

theorem lt_iff_of_mono (hmo : R.Mono) {a b a' b' : Nat} (h : R.rel a b) (h' : R.rel a' b') : (a < a') = (b < b') := by
  have := hmo h h'
  apply propext
  rw [← Nat.compare_eq_lt, ← Nat.compare_eq_lt, this]

theorem belowOf_toList (xs : List Nat) (base : Nat) : (belowOf xs base).toList.Perm (xs.filter (· < base)) := by
  simp only [belowOf]
  exact List.mergeSort_perm _ _

theorem belowOf_size_rel (hmo : R.Mono) {xs ys : List Nat} {fa fb : Nat} (hm : Multi R.rel xs ys)
    (hf : R.rel fa fb) : (belowOf xs fa).size = (belowOf ys fb).size := by
  rw [← Array.length_toList, ← Array.length_toList, (belowOf_toList xs fa).length_eq, (belowOf_toList ys fb).length_eq]
  exact (hm.filter fun a b h => by simp only [lt_iff_of_mono hmo h hf]).length_eq

/-- A renaming that keeps the order of what it renames, and renames every id from `fa` on to the same distance from
`fb`, renames an id to one of the same rank. -/
theorem renameBelow_rel (hmo : R.Mono) {xs ys : List Nat} {fa fb : Nat} (hm : Multi R.rel xs ys)
    (hf : ∀ k, R.rel (fa + k) (fb + k)) {c c' : Nat} (h : R.rel c c') :
    renameBelow (belowOf xs fa) fa c = renameBelow (belowOf ys fb) fb c' := by
  have h0 : R.rel fa fb := hf 0
  have hlt := lt_iff_of_mono hmo h h0
  unfold renameBelow
  by_cases hc : c < fa
  · have hc' : c' < fb := hlt ▸ hc
    simp only [hc, hc', ↓reduceIte]
    rw [rankIn_count (belowOf_sorted xs fa), rankIn_count (belowOf_sorted ys fb),
      ((belowOf_toList xs fa).filter _).length_eq, ((belowOf_toList ys fb).filter _).length_eq]
    exact ((hm.filter fun a b h' => by simp only [lt_iff_of_mono hmo h' h0]).filter
      fun a b h' => by simp only [lt_iff_of_mono hmo h' h]).length_eq
  · have hc' : ¬ c' < fb := hlt ▸ hc
    simp only [hc, hc', ↓reduceIte]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hc)
    obtain rfl := R.func h (hf k)
    rw [belowOf_size_rel hmo hm h0]
    omega

end Rank

section Node
variable {R : Renaming}

theorem ctrs_multi {a b : Node v} (h : NodeRen R a b) : Multi R.ctr.rel a.ctrs b.ctrs := by
  obtain ⟨⟨hdata, hms, hpend, -⟩, hshown, hwatch⟩ := h
  unfold Node.ctrs stateLeaves
  refine (((leaves_multi _ _ _ hdata).append (machineLeaves_multi hms)).append
    (Multi.flatMap (fun p q h => pendingLeaves_multi h) (Multi.of_forall2 hpend))).append ?_ |>.append ?_
  · exact Multi.flatMap (fun trs trs' h => Multi.flatMap (fun x y h => leaves_multi _ _ _ h.1) (Multi.of_forall2 h))
      (Multi.of_forall2 hwatch)
  · exact Multi.flatMap (fun x y h => leaves_multi .id x y h) (Multi.of_forall2 hshown)

theorem funKey_write {σ σ' : Nat → Nat} {δ δ' : Int} (hR : ∀ c c', R.ctr.rel c c' → σ c = σ' c')
    (hsh : R.ctr.shift = δ - δ') {t : Ty} {f g : Fun t} (h : Fun.Rel R.ctr f g) : funKey σ δ f = funKey σ' δ' g := by
  obtain ⟨env', rfl, h⟩ := h
  simp only [funKey, keyBy_write hR hsh _ _ _ h]

theorem pendingKey_write {σ σ' ω ω' : Nat → Nat} {δ δ' : Int} (hR : ∀ c c', R.ctr.rel c c' → σ c = σ' c')
    (hW : ∀ w w', R.wire.rel w w' → ω w = ω' w') (hsh : R.ctr.shift = δ - δ') {e : Ty} {p q : Pending e}
    (h : Pending.Rel R p q) : pendingKey σ ω δ p = pendingKey σ' ω' δ' q := by
  obtain ⟨id, snd, ext, xr⟩ := p
  obtain ⟨id', snd', ext', xr'⟩ := q
  obtain ⟨hid, hsnd, rfl, hreq⟩ := h
  cases hreq with
  | mk name payload result rej hval hens hon =>
    have hs : requesterKey σ δ snd = requesterKey σ' δ' snd' := by
      cases hsnd with
      | machine n hk => cases hk with | mk h => simp only [requesterKey, keyBy_write hR hsh _ _ _ h]
      | reaction n => rfl
    have he : ∀ {j : Option Ty} {a b : Ensures Fun payload result j}, Ensures.Rel R.ctr a b →
        ensuresKey σ δ a = ensuresKey σ' δ' b := by
      intro j a b h
      cases h with
      | command => rfl
      | query hf => exact funKey_write hR hsh hf
    simp only [pendingKey, hW _ _ hid, hs, keyBy_write hR hsh _ _ _ hval, he hens, funKey_write hR hsh hon]

theorem machines_write {σ σ' : Nat → Nat} {δ δ' : Int} {r e : Ty} (hR : ∀ c c', R.ctr.rel c c' → σ c = σ' c')
    (hsh : R.ctr.shift = δ - δ') : {ms : List (MachineV r e)} → {xs ys : Machines ms} → Machines.Renaming R.ctr xs ys →
    (xs.toSigma.map fun ⟨m, insts⟩ =>
      ErlangTerm.list (insts.1.map fun (i : Instance m) => .tuple [Ty.canonBy σ δ m.key i.key, Ty.canonBy σ δ m.state i.state])) =
      (ys.toSigma.map fun ⟨m, insts⟩ =>
        ErlangTerm.list (insts.1.map fun (i : Instance m) => .tuple [Ty.canonBy σ' δ' m.key i.key, Ty.canonBy σ' δ' m.state i.state]))
  | [], .nil, .nil, _ => rfl
  | _ :: _, .cons l rest, .cons l' rest', hh => by
    obtain ⟨h, hrest⟩ := hh
    simp only [PerMachine.toSigma_cons, List.map_cons, machines_write hR hsh hrest, List.cons.injEq, and_true,
      ErlangTerm.list.injEq]
    exact forall2_map_eq _ _ (fun i j hij => by
      simp only [keyBy_write hR hsh _ _ _ hij.1, keyBy_write hR hsh _ _ _ hij.2]) h

/-- Linked nodes have equal keys: a renaming that keeps the order of step counters and of wire ids, and moves every
instant alike, changes no part of the key. -/
theorem link_key {a b : Node v} (h : Link a b) : a.key = b.key := by
  obtain ⟨R, hmo, hwo, hr⟩ := h
  have hctrs := ctrs_multi hr
  obtain ⟨⟨hdata, hms, hpend, hnow, hfresh, hnext⟩, hshown, hwatch⟩ := hr
  have hsh : R.ctr.shift = -a.state.now - -b.state.now := by
    have : b.state.now = a.state.now + R.ctr.shift := hnow
    omega
  have hwires : Multi R.wire.rel (a.state.pending.map (·.id)) (b.state.pending.map (·.id)) :=
    Multi.of_forall2 (forall2_map2 (fun _ _ h => h.1) hpend)
  have hR : ∀ c c', R.ctr.rel c c' → a.counterRen c = b.counterRen c' := fun _ _ h =>
    renameBelow_rel hmo hctrs hfresh h
  have hW : ∀ w w', R.wire.rel w w' → a.wireRen w = b.wireRen w' := fun _ _ h =>
    renameBelow_rel hwo hwires hnext h
  have hf0 : R.ctr.rel a.state.fresh b.state.fresh := by simpa using hfresh 0
  have hn0 : R.wire.rel a.state.nextId b.state.nextId := by simpa using hnext 0
  unfold Node.key
  dsimp only
  rw [belowOf_size_rel hmo hctrs hf0, belowOf_size_rel hwo hwires hn0, keyBy_write hR hsh _ _ _ hdata,
    machines_write hR hsh hms]
  congr 1
  simp only [List.cons.injEq, ErlangTerm.list.injEq, true_and]
  refine ⟨forall2_map_eq _ _ (fun p q h => pendingKey_write hR hW hsh h) hpend,
    forall2_map_eq _ _ (fun x y h => keyBy_write hR hsh .id x y h) hshown,
    forall2_map_eq _ _ (fun trs trs' h => ?_) hwatch, trivial⟩
  congr 1
  refine forall2_map_eq _ _ (fun x y h => ?_) h
  have ht : y.2 = x.2 + R.ctr.shift := h.2
  rw [keyBy_write hR hsh _ _ _ h.1, ht, hsh]
  simp only [ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.int.injEq, true_and, and_true]
  omega

end Node

/-- Nodes that renamings chain together have equal keys, so a node of another key is no renaming of it. -/
theorem Sim.key {P : List AnySite} {a b : Node v} (h : Sim P a b) : a.key = b.key := by
  induction h with
  | refl => rfl
  | tail _ hl ih => exact ih.trans (link_key hl.1)

end Tazuna.Explore
