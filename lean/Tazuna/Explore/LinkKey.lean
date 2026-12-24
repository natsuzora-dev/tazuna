import Tazuna.Explore.Sound

namespace Tazuna.Explore

variable {T : Ir.Program}

open Tazuna.Ir Tazuna.Ir.Step

variable {v : ServiceV T}

theorem multi_map_perm {α β γ : Type} {r : α → β → Prop} {f : α → γ} {g : β → γ} (h : ∀ a b, r a b → f a = g b)
    {xs : List α} {ys : List β} (hm : Multi r xs ys) : (xs.map f).Perm (ys.map g) := by
  obtain ⟨zs, hz, hp⟩ := hm
  rw [forall2_map_eq f g h hz]
  exact hp.map g

section Write
variable {σ σ' : Nat → Nat} {δ δ' : Int} {R : ValRen}

attribute [local instance] lexOrd in
/-- Values the same up to `R` have equal keys under renamings that `R` maps one to the other. -/
theorem keyBy_write (hR : ∀ c c', R.rel c c' → σ c = σ' c') (hsh : R.shift = δ - δ') :
    (t : Ty) → (x y : t.den0 T) → Ty.rel0 R t x y → Ty.canonBy σ δ t x = Ty.canonBy σ' δ' t y
  | .int, x, y, h => by obtain rfl : x = y := Ty.relWith_int.1 h; simp only [Ty.canonBy]
  | .span, x, y, h => by obtain rfl : x = y := Ty.relWith_span.1 h; simp only [Ty.canonBy]
  | .bool, x, y, h => by obtain rfl : x = y := Ty.relWith_bool.1 h; cases x <;> simp only [Ty.canonBy]
  | .str, x, y, h => by obtain rfl : x = y := Ty.relWith_str.1 h; simp only [Ty.canonBy]
  | .point .ms, x, y, h => by
    have h' := Ty.relWith_point.1 h
    unfold ValRen.point at h'
    rw [hsh] at h'
    simp only [Ty.canonBy]
    exact congrArg ErlangTerm.int ((by omega : ∀ a b : Int, b = a + (δ - δ') → a + δ = b + δ') _ _ h')
  | .point .day, x, y, h => by obtain rfl : x = y := Ty.relWith_point.1 h; simp only [Ty.canonBy]
  | .id, x, y, h => by
    rcases Ty.relWith_id.1 h with ⟨s, rfl, rfl⟩ | ⟨c, c', i, hc, rfl, rfl⟩
    · simp only [Ty.canonBy]
    · simp only [Ty.canonBy, hR c c' hc]
  | .list t, xs, ys, h => by
    simp only [Ty.canonBy]
    rw [forall2_map_eq _ _ (fun a b h => keyBy_write hR hsh t a b h) (Ty.relWith_list.1 h)]
  | .bag t, xs, ys, h => by
    simp only [Ty.canonBy]
    rw [(ErlangTerm.sort_eq_iff _ _).2 (multi_map_perm (fun a b h => keyBy_write hR hsh t a b h) (Ty.relWith_bag.1 h))]
  | .table k w, x, y, h => by
    simp only [Ty.canonBy]
    rw [(ErlangTerm.sort_eq_iff _ _).2 (multi_map_perm (fun a b h => by
      rw [keyBy_write hR hsh k _ _ h.1, keyBy_write hR hsh w _ _ h.2]) (Ty.relWith_table.1 h))]
  | .tuple ts, x, y, h => by
    simp only [Ty.canonBy]
    rw [Dens.mapMem_rel2 (fun t _ a b hab => keyBy_write hR hsh t a b hab) (Ty.relWith_tuple.1 h)]
  | .adt i a, x, y, h => by
    simp only [Ty.canonBy]
    exact Alts.rel2_view (S := Eq)
      (F := fun v z => ErlangTerm.tuple (.int (v.val : Nat) :: Dens.mapMem _ z fun t _ w => Ty.canonBy σ δ t w))
      (G := fun v z => ErlangTerm.tuple (.int (v.val : Nat) :: Dens.mapMem _ z fun t _ w => Ty.canonBy σ' δ' t w))
      (fun v a b hab => by rw [Dens.mapMem_rel2 (fun t _ a b hab => keyBy_write hR hsh t a b hab) hab])
      _ _ (Ty.relWith_adt.1 h)
  | .param _, _, _, _ => by simp only [Ty.canonBy]
  | .fn .., _, _, _ => by simp only [Ty.canonBy]
  | .dsl k _, x, y, h => by
    cases k
    case fresh =>
      have h : R.rel x y := Ty.relWith_dsl.1 h
      simp only [Ty.canonBy, hR _ _ h]
    all_goals simp only [Ty.canonBy]
termination_by t => t.size T

end Write

section Leaves
variable {R : ValRen}

theorem ctrLeaf_rel : ∀ t (x y : t.den0 T), Ty.rel0 R t x y → Multi R.rel (ctrLeaf t x) (ctrLeaf t y)
  | .id, x, y, h => by
    rcases Ty.relWith_id.1 h with ⟨s, rfl, rfl⟩ | ⟨c, c', i, hc, rfl, rfl⟩
    · exact Multi.nil
    · exact Multi.cons hc Multi.nil
  | .dsl k _, x, y, h => by
    cases k
    case fresh => exact Multi.cons (Ty.relWith_dsl.1 h) Multi.nil
    all_goals exact Multi.nil
  | .int, _, _, _ | .span, _, _, _ | .bool, _, _, _ | .str, _, _, _ | .point _, _, _, _ | .param _, _, _, _
  | .fn .., _, _, _ | .list _, _, _, _ | .bag _, _, _, _ | .table .., _, _, _ | .tuple _, _, _, _
  | .adt .., _, _, _ => Multi.nil

theorem leaves_multi (t : Ty) (x y : t.den0 T) (h : Ty.rel0 R t x y) :
    Multi R.rel (leavesIn ctrLeaf t x) (leavesIn ctrLeaf t y) :=
  leavesIn_rel ctrLeaf_rel t x y h

theorem funLeaves_multi {t : Ty} {f g : Fun T t} (h : Fun.Rel R f g) :
    Multi R.rel (funLeaves ctrLeaf f) (funLeaves ctrLeaf g) := by
  obtain ⟨env', rfl, he⟩ := Fun.rel_iff.1 h
  exact leaves_multi _ _ _ he

theorem requesterLeaves_multi {a b : Requester T} (h : Requester.Rel R a b) :
    Multi R.rel (requesterLeaves ctrLeaf a) (requesterLeaves ctrLeaf b) := by
  cases h with
  | machine n hk => cases hk with | mk h => exact leaves_multi _ _ _ h
  | reaction n => exact Multi.nil

theorem pendingLeaves_multi {R : Renaming} {e : Ty} {p q : Pending T e} (h : Pending.Rel R p q) :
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

theorem machineLeaves_multi {d e : Ty} : {ms : List (MachineV T d e)} → {l l' : Machines ms} → Machines.Renaming R l l' →
    Multi R.rel (machineLeaves ctrLeaf l) (machineLeaves ctrLeaf l')
  | [], .nil, .nil, _ => Multi.nil
  | _ :: _, .cons a rest, .cons a' rest', hh => by
    obtain ⟨h, hrest⟩ := Machines.renaming_cons.1 hh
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
  obtain ⟨hst, hshown, hwatch⟩ := h
  have hpend := hst.pending
  obtain ⟨hdata, hms, -⟩ := hst
  unfold Node.ctrs stateLeaves
  refine (((leaves_multi _ _ _ hdata).append (machineLeaves_multi hms)).append
    (Multi.flatMap (fun p q h => pendingLeaves_multi h) (Multi.of_forall2 hpend))).append ?_ |>.append ?_
  · exact Multi.flatMap (fun trs trs' h => Multi.flatMap (fun x y h => leaves_multi _ _ _ h.1) (Multi.of_forall2 h))
      (Multi.of_forall2 hwatch)
  · exact Multi.flatMap (fun x y h => leaves_multi .id x y (Ty.relWith_id.2 h)) (Multi.of_forall2 hshown)

theorem funKey_write {σ σ' : Nat → Nat} {δ δ' : Int} (hR : ∀ c c', R.ctr.rel c c' → σ c = σ' c')
    (hsh : R.ctr.shift = δ - δ') {t : Ty} {f g : Fun T t} (h : Fun.Rel R.ctr f g) : funKey σ δ f = funKey σ' δ' g := by
  obtain ⟨env', rfl, he⟩ := Fun.rel_iff.1 h
  simp only [funKey, keyBy_write hR hsh _ _ _ he]

theorem pendingKey_write {σ σ' ω ω' : Nat → Nat} {δ δ' : Int} (hR : ∀ c c', R.ctr.rel c c' → σ c = σ' c')
    (hW : ∀ w w', R.wire.rel w w' → ω w = ω' w') (hsh : R.ctr.shift = δ - δ') {e : Ty} {p q : Pending T e}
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
    have he : ∀ {j : Option Ty} {a b : Ensures (Fun T) payload result j}, Ensures.Rel R.ctr a b →
        ensuresKey σ δ a = ensuresKey σ' δ' b := by
      intro j a b h
      cases h with
      | command => rfl
      | query hf => exact funKey_write hR hsh hf
    simp only [pendingKey, hW _ _ hid, hs, keyBy_write hR hsh _ _ _ hval, he hens, funKey_write hR hsh hon]

theorem machines_write {σ σ' : Nat → Nat} {δ δ' : Int} {d e : Ty} (hR : ∀ c c', R.ctr.rel c c' → σ c = σ' c')
    (hsh : R.ctr.shift = δ - δ') : {ms : List (MachineV T d e)} → {xs ys : Machines ms} → Machines.Renaming R.ctr xs ys →
    (xs.toSigma.map fun ⟨m, insts⟩ =>
      ErlangTerm.list (insts.1.map fun (i : Instance m) => .tuple [Ty.canonBy σ δ m.key i.key, Ty.canonBy σ δ m.state i.state])) =
      (ys.toSigma.map fun ⟨m, insts⟩ =>
        ErlangTerm.list (insts.1.map fun (i : Instance m) => .tuple [Ty.canonBy σ' δ' m.key i.key, Ty.canonBy σ' δ' m.state i.state]))
  | [], .nil, .nil, _ => rfl
  | _ :: _, .cons l rest, .cons l' rest', hh => by
    obtain ⟨h, hrest⟩ := Machines.renaming_cons.1 hh
    simp only [PerMachine.toSigma_cons, List.map_cons, machines_write hR hsh hrest, List.cons.injEq, and_true,
      ErlangTerm.list.injEq]
    exact forall2_map_eq _ _ (fun i j hij => by
      simp only [keyBy_write hR hsh _ _ _ hij.1, keyBy_write hR hsh _ _ _ hij.2]) h

theorem link_key {a b : Node v} (h : Link a b) : a.key = b.key := by
  obtain ⟨R, hmo, hwo, hr⟩ := h
  have hctrs := ctrs_multi hr
  obtain ⟨hst, hshown, hwatch⟩ := hr
  have hpend := hst.pending
  obtain ⟨hdata, hms, -, hnow, hfresh, hnext⟩ := hst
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
  rw [Node.key_eq, Node.key_eq]
  dsimp only
  rw [belowOf_size_rel hmo hctrs hf0, belowOf_size_rel hwo hwires hn0, keyBy_write hR hsh _ _ _ hdata,
    machines_write hR hsh hms]
  congr 1
  simp only [List.cons.injEq, ErlangTerm.list.injEq, true_and]
  refine ⟨forall2_map_eq _ _ (fun p q h => pendingKey_write hR hW hsh h) hpend,
    forall2_map_eq _ _ (fun x y h => keyBy_write hR hsh .id x y (Ty.relWith_id.2 h)) hshown,
    forall2_map_eq _ _ (fun trs trs' h => ?_) hwatch, trivial⟩
  congr 1
  refine forall2_map_eq _ _ (fun x y h => ?_) h
  have ht : y.2 = x.2 + R.ctr.shift := h.2
  rw [keyBy_write hR hsh _ _ _ h.1, ht, hsh]
  simp only [ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.int.injEq, true_and, and_true]
  omega

end Node

theorem Sim.key {a b : Node v} (h : Sim a b) : a.key = b.key := by
  induction h with
  | refl => rfl
  | tail _ hl ih => exact ih.trans (link_key hl.1)

end Tazuna.Explore
