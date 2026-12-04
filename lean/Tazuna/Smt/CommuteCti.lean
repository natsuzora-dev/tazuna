import Tazuna.Smt.CommuteLine
import Tazuna.Smt.DecodeTotal
import Tazuna.Semantics.CommuteOrdersRen

/-! The converse of `commute_sound`: a model of a commute target question is two own effects whose orders Lean finds
not commuting (`commute_cti`). -/

namespace Tazuna.Smt

open Tazuna.Ir

attribute [local instance] lexOrd

section
variable {M : Model}

/-- Where `indexHit` holds, the index names an occupied slot. -/
theorem indexHit_inv {j : TTerm .int} {s : SmtSort} : (i : Nat) → (S : List (Slot [s])) → Holds M (indexHit j i S) →
    ∃ (n : Nat) (sl : Slot [s]), i ≤ n ∧ S[n - i]? = some sl ∧ Holds M sl.1 ∧ j.raw.denote M = .int n
  | _, [], h => by simp [indexHit, Holds, Term.denote, Val.toBool] at h
  | i, sl :: S, h => by
    rcases (holds_or _ _).1 h with h | h
    · obtain ⟨hf, he⟩ := (holds_and _ _).1 h
      refine ⟨i, sl, Nat.le_refl _, by simp, hf, ?_⟩
      have he' : Val.beq (j.raw.denote M) (.int i) = true := he
      cases hj : j.raw.denote M <;> rw [hj] at he' <;> simp [Val.beq] at he'
      rw [he']
    · obtain ⟨n, sl', hn, hs, hf, hj⟩ := indexHit_inv (i + 1) S h
      exact ⟨n, sl', by omega, by rw [show n - i = (n - (i + 1)) + 1 by omega]; simpa using hs, hf, hj⟩

/-- A multiset comparison whose items occur as often in one run as in the other, by `same`, holds at every index. -/
theorem witT_of_counts (j : TTerm .int) {b : CmpBag} (hI : ItemsEq M b.eq b.same (codesOf M (b.left ++ b.right)))
    (hc : ∀ y ∈ codesOf M b.left ++ codesOf M b.right,
      countBy b.same y (codesOf M b.left) = countBy b.same y (codesOf M b.right)) :
    Holds M (witT j b) := by
  have hsub : ∀ {S}, S = b.left ∨ S = b.right → ∀ y ∈ codesOf M S, y ∈ codesOf M (b.left ++ b.right) := by
    rintro S (rfl | rfl) y hy <;> rw [codesOf_append] <;> simp [hy]
  unfold witT
  split
  · exact holds_tt
  · rename_i s0 S he
    by_cases hh : Holds M (indexHit j 0 (s0 :: S))
    · obtain ⟨n, sl, -, hs, hf, hj⟩ := indexHit_inv 0 (s0 :: S) hh
      obtain ⟨-, hp⟩ := indexHit_of hj 0 (s0 :: S) sl (Nat.zero_le _) hs hf
      have hmem : sl.2.1.raw.denote M ∈ codesOf M (b.left ++ b.right) :=
        item_mem_codesOf (he ▸ List.mem_of_getElem? (by simpa using hs)) hf
      have hx : (indexItem j s0.2.1 0 (s0 :: S)).share.raw.denote M ∈ codesOf M (b.left ++ b.right) := by
        rw [TTerm.share, Term.denote_share, hp]; exact hmem
      refine (holds_or _ _).2 (.inr ?_)
      have hcnt := hc _ (by rw [← codesOf_append]; exact hmem)
      show Val.beq _ _ = true
      rw [countEqT_same hI hx _ (hsub (.inl rfl)), countEqT_same hI hx _ (hsub (.inr rfl)), TTerm.share,
        Term.denote_share, hp, hcnt]
      exact Val.beq_refl _
    · exact (holds_or _ _).2 (.inl ((holds_not _).2 hh))

/-- How often a code occurs among codes, by a key on codes, is how often its item's key occurs among the items'
keys, where the two keys tell the same items apart. -/
theorem countBy_items {α β γ : Type} [DecidableEq β] [DecidableEq γ] {R : α → Val → Prop} (g : Val → β) (h : α → γ)
    {x0 : α} {y : Val} : {xs : List α} → {zs : List Val} → Forall2 R xs zs →
      (∀ x ∈ xs, ∀ z, R x z → (g y = g z ↔ h x0 = h x)) →
      countBy (fun p q => decide (g p = g q)) y zs = (xs.map h).count (h x0)
  | [], [], _, _ => rfl
  | x :: xs, z :: zs, ⟨hxz, hs⟩, hiff => by
    rw [countBy_cons, countBy_items g h hs fun x' hx' => hiff x' (List.mem_cons_of_mem _ hx'), List.map_cons,
      List.count_cons]
    have hi := hiff x (List.mem_cons_self ..) z hxz
    by_cases e : h x0 = h x
    · simp [hi.2 e, e]; omega
    · have e' : ¬ g y = g z := fun e' => e (hi.1 e')
      simp [e', Ne.symm e]
  | [], _ :: _, hf, _ | _ :: _, [], hf, _ => hf.elim

/-- Codes of items whose keys are the same multiset occur alike, by a key on codes that tells the items apart as the
items' key does. -/
theorem counts_of_perm {α β γ : Type} [DecidableEq β] {R : α → Val → Prop} (g : Val → β) (h : α → γ)
    {xs xs' : List α} {zs zs' : List Val} (hx : Forall2 R xs zs) (hx' : Forall2 R xs' zs')
    (hiff : ∀ x ∈ xs ++ xs', ∀ z, ∀ x' ∈ xs ++ xs', ∀ z', R x z → R x' z' → (g z = g z' ↔ h x = h x'))
    (hp : (xs.map h).Perm (xs'.map h)) :
    ∀ y ∈ zs ++ zs', countBy (fun p q => decide (g p = g q)) y zs = countBy (fun p q => decide (g p = g q)) y zs' := by
  classical
  intro y hy
  obtain ⟨x0, hm0, hx0⟩ : ∃ x0 ∈ xs ++ xs', R x0 y := by
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨x, hm, hr⟩ := forall2_mem_right hx y hy; exact ⟨x, List.mem_append_left _ hm, hr⟩
    · obtain ⟨x, hm, hr⟩ := forall2_mem_right hx' y hy; exact ⟨x, List.mem_append_right _ hm, hr⟩
  rw [countBy_items g h hx fun x hm z hr => hiff x0 hm0 y x (List.mem_append_left _ hm) z hx0 hr,
    countBy_items g h hx' fun x hm z hr => hiff x0 hm0 y x (List.mem_append_right _ hm) z hx0 hr, hp.count_eq]

end

section
variable {M : Model} {L : Layout} {T : List TypeDecl} {v : ServiceV}

/-- Gleam's `==` holds between codes of values of one canonical term. -/
theorem eqFn_holds {t : Ty} (hd : t.isData = true) (hc : t.comparable = true) {x y : t.den0} {a b : TTerm (L.sort t)}
    (hx : RelV L t (Ty.up t hd x) (a.raw.denote M)) (hy : RelV L t (Ty.up t hd y) (b.raw.denote M))
    {f : EqT (L.sort t)} (hf : eqFn L t = .ok f) (h : Ty.canon t x = Ty.canon t y) : Holds M (f a b) := by
  have he := eqFn_ok t hf _ _ a b hx hy
  simp only [Holds, he, Val.toBool]
  rw [show Ty.deq t (Ty.up t hd x) (Ty.up t hd y) = Ty.deq0 t x y from Ty.deq_up t hd x y]
  exact (Ty.canon_iff t hc x y).2 h

/-- The pair a two-item tuple holds. -/
def unpair : ErlangTerm → ErlangTerm × ErlangTerm
  | .tuple [a, b] => (a, b)
  | _ => (.atom "", .atom "")

/-- Instance tables whose instances read as one sorted list of terms have one canonical term. -/
theorem table_canon {r e : Ty} {m : MachineV r e} {t t' : m.table.den0}
    (h : ErlangTerm.sort ((instancesOf T m t).map (instTerm _root_.id)) =
      ErlangTerm.sort ((instancesOf T m t').map (instTerm _root_.id))) : Ty.canon m.table t = Ty.canon m.table t' := by
  have hp := ((ErlangTerm.sort_eq_iff _ _).1 h).map unpair
  have hi : ∀ (u : m.table.den0), (((instancesOf T m u).map (instTerm _root_.id)).map unpair).Perm
      (u.1.map fun e => (Ty.canon m.key e.1, Ty.canon m.state e.2)) := fun u => by
    rw [List.map_map]
    refine ((List.mergeSort_perm _ _).map _).trans ?_
    rw [List.map_map]
    rfl
  have hq := ((hi t).symm.trans hp).trans (hi t')
  show ErlangTerm.map _ _ = ErlangTerm.map _ _
  rw [(ErlangTerm.sort_eq_iff _ _).2 hq]

/-- Instance tables whose instances read alike are equal by `==`. -/
theorem tables_holds : (ms : List (MachineV v.records v.event)) →
    (∀ m ∈ ms, m.key.comparable = true ∧ m.state.comparable = true) →
    {xs ys : PerMachine (fun m => TTerm (L.sort m.table)) ms} → {sa sb : Step.Machines ms} → MachinesRel M L T ms xs sa →
    MachinesRel M L T ms ys sb → {c : TTerm .bool} → tablesEqT L ms xs ys = .ok c →
    machinesTerm _root_.id sa = machinesTerm _root_.id sb → Holds M c
  | [], _, .nil, .nil, .nil, .nil, _, _, _, h, _ => by cases pure_ok.1 h; exact holds_tt
  | m :: ms, hc, .cons x xs, .cons y ys, .cons ia sa, .cons ib sb, ⟨⟨ta, hta, hia⟩, ha⟩, ⟨⟨tb, htb, hib⟩, hb⟩, c, h,
      ht => by
    subst hia hib
    obtain ⟨f, hf, h⟩ := bind_ok.1 h
    obtain ⟨c', hc', h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    simp only [machinesTerm, List.cons.injEq, ErlangTerm.list.injEq] at ht
    have hm := hc m (List.mem_cons_self ..)
    have htc : m.table.comparable = true := by
      simp only [MachineV.table, Ty.comparable, Bool.and_eq_true]
      exact ⟨hm.1, hm.2⟩
    exact (holds_and _ _).2 ⟨eqFn_holds (a := ⟨_⟩) (b := ⟨_⟩) m.table_data htc hta htb hf (table_canon ht.1),
      tables_holds ms (fun m' hm' => hc m' (List.mem_cons_of_mem _ hm')) ha hb hc' ht.2⟩

end

section
variable {M : Model} {L : Layout} {T : List TypeDecl} {v : ServiceV}

/-- Event slots of two runs whose events read as one multiset of canonical terms hold each code as often, by `==`. -/
theorem events_counts (hc : v.event.comparable = true) {S S' : List (Slot [L.sort v.event])} {evs evs' : List v.event.den0}
    (h : EventsRel M L S evs) (h' : EventsRel M L S' evs')
    (hp : (evs.map (Ty.canon v.event)).Perm (evs'.map (Ty.canon v.event))) :
    ∀ y ∈ codesOf M (shareSlots S) ++ codesOf M (shareSlots S'),
      countBy (sameData L v.event) y (codesOf M (shareSlots S)) =
        countBy (sameData L v.event) y (codesOf M (shareSlots S')) := by
  obtain ⟨sv, hS, hh⟩ := h
  obtain ⟨sv', hS', hh'⟩ := h'
  obtain ⟨zs, hz, hzo⟩ := forall2_ones hh
  obtain ⟨zs', hz', hzo'⟩ := forall2_ones hh'
  rw [codesOf_eq (slotsDen_share hS) hzo, codesOf_eq (slotsDen_share hS') hzo']
  have hd := v.event_data
  refine counts_of_perm (dataKey L v.event) (fun X => Ty.canon v.event (Ty.down _ hd X)) hz hz'
    (fun X _ z X' _ z' hX hX' => by rw [dataKey_of hc hX, dataKey_of hc hX', Option.some.injEq]) ?_
  simpa [List.map_map, Function.comp_def, Ty.down_up] using hp


end

section
variable {L : Layout}

theorem ownsOf_event {e : Ty} {key : OwnKey} (h : key ∈ L.ownsOf e) : key.event = e := by
  obtain ⟨-, hs⟩ := List.mem_filter.1 h
  obtain ⟨⟨p⟩, -⟩ := Option.isSome_iff_exists.1 hs
  exact p

theorem siteKey_eq {a a' : SiteKey} {s s' : SiteId} {Γ Γ' : List Ty} (hs : s = a.site) (hs' : s' = a'.site)
    (hΓ : Γ = a.Γ) (hΓ' : Γ' = a'.Γ) (h1 : siteTerm s = siteTerm s') (h2 : Γ = Γ') : a = a' := by
  obtain ⟨_, _⟩ := a
  obtain ⟨_, _⟩ := a'
  simp only at hs hs' hΓ hΓ'
  rw [← hs, ← hs', siteTerm_inj h1, ← hΓ, ← hΓ', h2]

/-- The canonical term of captured values a code holds is the code's key. -/
theorem dataKey_cap {t : Ty} {f : Fun t} {z : Val} (hc : (Ty.tuple f.Γ).comparable = true) (h : CapRel L f z) :
    dataKey L (.tuple f.Γ) z = some (Ty.canon (.tuple f.Γ) f.env) := by
  have hd := Ty.isData_of_comparable _ hc
  rw [dataKey_of hc (relD_up _ hd _ _ h), Ty.down_up]

/-- Codes of captured values of one canonical term read alike. -/
theorem capKey_eq {t t' : Ty} {f : Fun t} {f' : Fun t'} {Γ : List Ty} {z z' : Val} (hc : (Ty.tuple Γ).comparable = true)
    (hΓ : f.Γ = Γ) (hΓ' : f'.Γ = Γ) (ha : CapRel L f z) (ha' : CapRel L f' z')
    (h : Ty.canonBy _root_.id 0 (.tuple f.Γ) f.env = Ty.canonBy _root_.id 0 (.tuple f'.Γ) f'.env) :
    dataKey L (.tuple Γ) z = dataKey L (.tuple Γ) z' := by
  subst hΓ
  rw [dataKey_cap hc ha]
  conv => rhs; rw [← hΓ']
  rw [dataKey_cap (hΓ' ▸ hc) ha']
  exact congrArg some h

theorem dataKey_relD {t : Ty} {x : t.den0} {z : Val} (hc : t.comparable = true) (h : RelD L t x z) :
    dataKey L t z = some (Ty.canon t x) := by
  have hd := Ty.isData_of_comparable _ hc
  rw [dataKey_of hc (relD_up _ hd _ _ h), Ty.down_up]

/-- Codes of own effects of one term read alike, where no own kind is listed twice. -/
theorem ownKey_of_terms {e : Ty} (hnd : (L.ownsOf e).Nodup)
    (hc : ∀ key ∈ L.ownsOf e, ∀ t ∈ key.fields, t.comparable = true) {x y : OwnEffectV e} {zx zy : Val}
    (hx : RelV L (.dsl .effect [e]) (EffectV.own x) zx) (hy : RelV L (.dsl .effect [e]) (EffectV.own y) zy)
    (h : ownTerm _root_.id (funTerm _root_.id) x = ownTerm _root_.id (funTerm _root_.id) y) :
    ownKey L e zx = ownKey L e zy := by
  obtain ⟨d, n, hd, k, key, vals, hk, rfl, hh⟩ := (hx : EffRel L (EffectV.own x) zx)
  obtain ⟨d', n', hd', k', key', vals', hk', rfl, hh'⟩ := (hy : EffRel L (EffectV.own y) zy)
  rw [hd] at hd'
  cases hd'
  have hka : ownKey L e (.ctor d ((L.effectsOf e).length + k) vals) =
      some ((L.effectsOf e).length + k, List.zipWith (dataKey L) key.fields vals) := by simp [ownKey, hk]
  have hkc : ownKey L e (.ctor d ((L.effectsOf e).length + k') vals') =
      some ((L.effectsOf e).length + k', List.zipWith (dataKey L) key'.fields vals') := by simp [ownKey, hk']
  rw [hka, hkc]
  have hm := List.mem_of_getElem? hk
  have hm' := List.mem_of_getElem? hk'
  have he := ownsOf_event hm
  have he' := ownsOf_event hm'
  have hcf := hc key hm
  have same : key = key' → k = k' := fun e => by
    subst e
    obtain ⟨hl, hg⟩ := List.getElem?_eq_some_iff.1 hk
    obtain ⟨hl', hg'⟩ := List.getElem?_eq_some_iff.1 hk'
    exact hnd.eq_of_getElem_eq hl hl' (hg.trans hg'.symm)
  cases key <;> cases x <;> (try exact hh.elim) <;> cases key' <;> cases y <;> (try exact hh'.elim) <;>
    (try (simp [ownTerm] at h; done)) <;>
  · obtain ⟨rfl, rfl, rfl, rfl, hs, hΓ, vi, va, rfl, hv, ha⟩ := hh
    obtain ⟨rfl, rfl, rfl, rfl, hs', hΓ', vi', va', rfl, hv', ha'⟩ := hh'
    simp only [ownTerm, funTerm, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.bin.injEq, and_true] at h
    obtain ⟨-, rfl, hC, hI, hJ, hval, hsite, hG, henv⟩ := h
    cases Ty.term_inj _ hC
    cases Ty.term_inj _ hI
    cases Ty.term_inj _ hJ
    simp only [OwnKey.event] at he he'
    subst he he'
    have hG' := Ty.term_inj _ hG
    simp only [Ty.tuple.injEq] at hG'
    obtain rfl := siteKey_eq hs hs' hΓ hΓ' hsite hG'
    obtain rfl := same rfl
    simp only [OwnKey.fields, List.zipWith_cons_cons, List.zipWith_nil_right,
      dataKey_relD (hcf _ (List.mem_cons_self ..)) hv, dataKey_relD (hcf _ (List.mem_cons_self ..)) hv', hval,
      capKey_eq (hcf _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) hΓ hΓ' ha ha' henv]

end

section
variable {M : Model} {L : Layout}

theorem ownTerm_of_rel {e : Ty} {x y : OwnEffectV e} (h : OwnEffectV.Rel ValRen.refl x y) :
    ownTerm _root_.id (funTerm _root_.id) x = ownTerm _root_.id (funTerm _root_.id) y := by
  have hσ : ∀ {c c'}, ValRen.refl.rel c c' → _root_.id c = _root_.id c' := fun h => h
  cases h with
  | command n c i j hv hf => simp only [ownTerm, Ty.canonBy_rel hσ _ _ _ hv, funTerm_rel hσ hf]
  | query n c i o hv hf => simp only [ownTerm, Ty.canonBy_rel hσ _ _ _ hv, funTerm_rel hσ hf]

/-- The term of an own effect; none for a request. -/
def effTerm {e : Ty} : EffectV e → ErlangTerm
  | .own x => ownTerm _root_.id (funTerm _root_.id) x
  | .request _ => .atom ""

/-- Own slots of two runs whose own effects of the unique sites `P` read as one multiset of terms hold each code as
often, by `==`, where no own kind is listed twice. -/
theorem owns_counts {P : List AnySite} (hP : SitesUnique P) {e : Ty} (hnd : (L.ownsOf e).Nodup)
    (hc : ∀ key ∈ L.ownsOf e, ∀ t ∈ key.fields, t.comparable = true) {A C : List (OwnSlot L e)}
    {osA osC : List (OwnEffectV e)} {qA qC : Nat} (hA : OwnRel M L A osA qA) (hC : OwnRel M L C osC qC)
    (hrA : ∀ x ∈ osA, x.Reach P) (hrC : ∀ x ∈ osC, x.Reach P)
    (hp : (osA.map (ownTerm _root_.id (funTerm _root_.id))).Perm (osC.map (ownTerm _root_.id (funTerm _root_.id)))) :
    ∀ y ∈ codesOf M (shareSlots (seconds (A.map OwnSlot.slot))) ++ codesOf M (shareSlots (seconds (C.map OwnSlot.slot))),
      countBy (sameOwn L e) y (codesOf M (shareSlots (seconds (A.map OwnSlot.slot)))) =
        countBy (sameOwn L e) y (codesOf M (shareSlots (seconds (C.map OwnSlot.slot)))) := by
  obtain ⟨svA, zsA, hSA, -, hhA, hpA⟩ := hA
  obtain ⟨svC, zsC, hSC, -, hhC, hpC⟩ := hC
  obtain ⟨svA', hSA', h2A⟩ := seconds_den hSA
  obtain ⟨svC', hSC', h2C⟩ := seconds_den hSC
  obtain ⟨csA, hzA, hcA⟩ := own_entries hhA h2A
  obtain ⟨csC, hzC, hcC⟩ := own_entries hhC h2C
  rw [codesOf_eq (slotsDen_share hSA') hcA, codesOf_eq (slotsDen_share hSC') hcC]
  have hmem {os : List (OwnEffectV e)} {q : Nat} {zs : List (EffectV e × Nat)}
      (hp : zs.Perm ((os.map EffectV.own).zipIdx q)) : ∀ z ∈ zs, ∃ x ∈ os, z.1 = .own x := fun z hz => by
    have := List.mem_map_of_mem (f := Prod.fst) (hp.mem_iff.1 hz)
    rw [List.zipIdx_map_fst] at this
    obtain ⟨x, hx, e⟩ := List.mem_map.1 this
    exact ⟨x, hx, e.symm⟩
  have hkeys {os : List (OwnEffectV e)} {q : Nat} {zs : List (EffectV e × Nat)}
      (hp : zs.Perm ((os.map EffectV.own).zipIdx q)) :
      (zs.map fun z => effTerm z.1).Perm (os.map (ownTerm _root_.id (funTerm _root_.id))) := by
    have h := hp.map fun z => effTerm z.1
    rwa [show ((os.map EffectV.own).zipIdx q).map (fun z => effTerm z.1) =
        os.map (ownTerm _root_.id (funTerm _root_.id)) by
      rw [show (fun z : EffectV e × Nat => effTerm z.1) = effTerm ∘ Prod.fst from rfl, ← List.map_map,
        List.zipIdx_map_fst, List.map_map]; rfl] at h
  have hreach : ∀ z ∈ zsA ++ zsC, ∃ x, z.1 = .own x ∧ x.Reach P := fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨x, hx, e⟩ := hmem hpA z hz; exact ⟨x, e, hrA x hx⟩
    · obtain ⟨x, hx, e⟩ := hmem hpC z hz; exact ⟨x, e, hrC x hx⟩
  refine counts_of_perm (ownKey L e) (fun z => effTerm z.1) hzA hzC (fun z hz cz z' hz' cz' h1 h2 => ?_)
    (((hkeys hpA).trans hp).trans (hkeys hpC).symm)
  obtain ⟨x, ex, hx⟩ := hreach z hz
  obtain ⟨x', ex', hx'⟩ := hreach z' hz'
  rw [ex] at h1 ⊢
  rw [ex'] at h2 ⊢
  refine ⟨fun hk => ownTerm_of_rel (OwnEffectV.rel_iff.2 (eff_key hP hc h1 h2 hk hx hx' rfl)),
    fun ht => ownKey_of_terms hnd hc h1 h2 ht⟩

end

section
variable {e : Ty}

/-- A pending request's term with its wire id left out. -/
def restTerm (p : Step.Pending e) : ErlangTerm :=
  .tuple [requesterTerm _root_.id p.requester, .bin p.external, requestTerm _root_.id (funTerm _root_.id) p.request]

theorem restTerm_alike {p q : Step.Pending e} (h : PendingAlike ValRen.refl p q) : restTerm p = restTerm q := by
  have hσ : ∀ {c c'}, ValRen.refl.rel c c' → _root_.id c = _root_.id c' := fun h => h
  obtain ⟨_, ps, _, pr⟩ := p
  obtain ⟨_, qs, _, qr⟩ := q
  obtain ⟨hs, hx, hr⟩ := h
  have hs' : requesterTerm _root_.id ps = requesterTerm _root_.id qs := by
    cases hs with
    | machine n hk => simp only [requesterTerm, wireTerm_rel hσ hk]
    | reaction n => rfl
  have hr' : requestTerm _root_.id (funTerm _root_.id) pr = requestTerm _root_.id (funTerm _root_.id) qr := by
    cases hr with
    | mk n i o j hv he ha =>
      cases he with
      | command => simp only [requestTerm, Ty.canonBy_rel hσ _ _ _ hv, Ensures.get?, Option.toList, List.map,
          funTerm_rel hσ ha]
      | query he => simp only [requestTerm, Ty.canonBy_rel hσ _ _ _ hv, Ensures.get?, Option.toList, List.map,
          funTerm_rel hσ ha, funTerm_rel hσ he]
  dsimp only at hx
  simp only [restTerm, hs', hx, hr']

/-- Every entry is a shape's variant with its fields. -/
theorem pendingInj_of : (shs : List (PendingShape e)) → (y : Ty.alts (shs.map PendingShape.fields)) →
    ∃ (j : Nat) (sh : PendingShape e) (h : shs[j]? = some sh) (fx : Ty.dens sh.fields), y = pendingInj shs j h fx
  | sh :: _, .inl fx => ⟨0, sh, rfl, fx, rfl⟩
  | _ :: shs, .inr y => by
    obtain ⟨j, sh, h, fx, rfl⟩ := pendingInj_of shs y
    exact ⟨j + 1, sh, h, fx, rfl⟩

theorem relAltsWith_pendingInj {R : ValRen} : (shs : List (PendingShape e)) → (j : Nat) → {sh : PendingShape e} →
    (h : shs[j]? = some sh) → {fx fx' : Ty.dens sh.fields} → Ty.relsWith Dsl.val (Dsl.relV R) R sh.fields fx fx' →
    Ty.relAltsWith Dsl.val (Dsl.relV R) R (shs.map PendingShape.fields) (pendingInj shs j h fx) (pendingInj shs j h fx')
  | s :: _, 0, sh, h, fx, fx', hr => by
    obtain rfl : s = sh := Option.some.inj h
    exact hr
  | _ :: shs, j + 1, _, h, _, _, hr => relAltsWith_pendingInj shs j h hr

/-- Shapes listed once by key at two places with one key are at one place. -/
theorem index_of_key {shs : List (PendingShape e)} (hnd : shs.Pairwise fun a b => decide (b.key = a.key) = false)
    {j j' : Nat} {sh sh' : PendingShape e} (h : shs[j]? = some sh) (h' : shs[j']? = some sh') (hk : sh.key = sh'.key) :
    j = j' := by
  obtain ⟨hl, hg⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨hl', hg'⟩ := List.getElem?_eq_some_iff.1 h'
  rcases Nat.lt_trichotomy j j' with hj | hj | hj
  · have := List.pairwise_iff_getElem.1 hnd j j' hl hl' hj
    rw [hg, hg', hk] at this; simp at this
  · exact hj
  · have := List.pairwise_iff_getElem.1 hnd j' j hl' hl hj
    rw [hg, hg', hk] at this; simp at this

theorem comparable_of_mem {shs : List (PendingShape e)} (hc : (pendingEntry shs).comparable = true) {fs : List Ty}
    (hm : fs ∈ shs.map PendingShape.fields) : (Ty.tuple fs).comparable = true := by
  simp only [pendingEntry, Ty.comparable] at hc
  induction shs with
  | nil => simp at hm
  | cons s shs ih =>
    simp only [List.map_cons, Ty.comparabless, Bool.and_eq_true, List.mem_cons] at hc hm
    rcases hm with hm | hm
    · rw [hm]; exact hc.1
    · first | exact ih hc.2 hm | exact ih hm hc.2

theorem rel0_of_canon {t : Ty} (hc : t.comparable = true) {a b : t.den0} (h : Ty.canon t a = Ty.canon t b) :
    Ty.rel0 ValRen.refl t a b :=
  Ty.rel0_deq_right hc (Ty.rel0_refl t hc a) ((Ty.canon_iff t hc a b).2 h)

theorem rejection_term_inj {j j' : Option Ty} (h : ErlangTerm.list (j.toList.map Ty.term) = .list (j'.toList.map Ty.term)) :
    j = j' := by
  cases j <;> cases j' <;> simp only [Option.toList, List.map, ErlangTerm.list.injEq, List.cons.injEq, and_true,
    List.nil_eq, List.cons_ne_nil] at h ⊢
  exact congrArg some (Ty.term_inj _ h)

/-- Requesters of one term are of one requester shape, with keys of one canonical term. -/
theorem requester_of_terms : {ks ks' : List Ty} → (rq : RequesterShape ks) → (rq' : RequesterShape ks') →
    {yk : (Ty.tuple ks).den0} → {yk' : (Ty.tuple ks').den0} →
    requesterTerm _root_.id (rq.requester yk) = requesterTerm _root_.id (rq'.requester yk') →
    ∃ h : ks = ks', HEq rq rq' ∧ Ty.canon (.tuple ks) yk = Ty.canon (.tuple ks) (h ▸ yk')
  | _, _, .machine n k, .machine n' k', (y, ()), (y', ()), h => by
    simp only [RequesterShape.requester, requesterTerm, wireTerm, ErlangTerm.tuple.injEq, List.cons.injEq,
      ErlangTerm.bin.injEq, and_true] at h
    obtain ⟨rfl, hT, hk⟩ := h
    obtain rfl := Ty.term_inj _ hT
    exact ⟨rfl, HEq.rfl, by simp only [Ty.canon, Ty.canonBy, Ty.canonsBy, hk]⟩
  | _, _, .reaction n, .reaction n', (), (), h => by
    simp only [RequesterShape.requester, requesterTerm, ErlangTerm.tuple.injEq, List.cons.injEq,
      ErlangTerm.bin.injEq, and_true] at h
    subst h
    exact ⟨rfl, HEq.rfl, rfl⟩
  | _, _, .machine .., .reaction .., (_, ()), (), h => by
    simp [RequesterShape.requester, requesterTerm] at h
  | _, _, .reaction .., .machine .., (), (_, ()), h => by
    simp [RequesterShape.requester, requesterTerm] at h

/-- Requests of shapes listed once by key whose terms are one are of one shape, with fields alike. -/
theorem entries_of_terms {shs : List (PendingShape e)} (hnd : shs.Pairwise fun a b => decide (b.key = a.key) = false)
    (hc : (pendingEntry shs).comparable = true) {y y' : Ty.alts (shs.map PendingShape.fields)} {n n' : Nat}
    (h : restTerm (pendingOf shs n y) = restTerm (pendingOf shs n' y')) :
    Ty.relAltsWith Dsl.val (Dsl.relV ValRen.refl) ValRen.refl (shs.map PendingShape.fields) y y' := by
  obtain ⟨j, sh, hj, fx, rfl⟩ := pendingInj_of shs y
  obtain ⟨j', sh', hj', fx', rfl⟩ := pendingInj_of shs y'
  rw [pendingOf_inj, pendingOf_inj] at h
  have hcs : (Ty.tuple sh.fields).comparable = true :=
    comparable_of_mem hc (List.mem_map_of_mem (f := PendingShape.fields) (List.mem_of_getElem? hj))
  have hd := sh.hdata
  have hd' := sh'.hdata
  simp only [restTerm, PendingShape.pending, ErlangTerm.tuple.injEq, List.cons.injEq, and_true] at h
  obtain ⟨hreq, hext, hrq⟩ := h
  generalize hy : Ty.down (.tuple sh.fields) hd fx = y at hreq hrq
  generalize hy' : Ty.down (.tuple sh'.fields) hd' fx' = y' at hreq hrq
  revert hy hy'
  obtain ⟨⟨x, nm, i, o, rj, ens, aΓ, ans, hf⟩, ks, rq, hks⟩ := sh
  obtain ⟨⟨x', nm', i', o', rj', ens', aΓ', ans', hf'⟩, ks', rq', hks'⟩ := sh'
  obtain ⟨yk, yi, ye, ya, ⟨⟩⟩ := y
  obtain ⟨yk', yi', ye', ya', ⟨⟩⟩ := y'
  intro hy hy'
  simp only [requestTerm, funTerm, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.bin.injEq, and_true] at hrq
  obtain ⟨rfl, hI, hO, hJ, hval, hens, hsite, hG, henv⟩ := hrq
  cases Ty.term_inj _ hI
  cases Ty.term_inj _ hO
  cases rejection_term_inj hJ
  obtain rfl := ErlangTerm.bin.inj hext
  have hG' := Ty.term_inj _ hG
  simp only [Ty.tuple.injEq] at hG'
  subst hG'
  have hs := siteTerm_inj hsite
  obtain ⟨hks1, hrq1, hcanon⟩ := requester_of_terms rq rq' hreq
  subst hks1
  cases eq_of_heq hrq1
  -- The ensures sites, and the captured values they hold.
  have hek : ens.get?.map (fun s => (s.2.site, s.1)) = ens'.get?.map (fun s => (s.2.site, s.1)) ∧
      ∀ hE : ens = ens', Ty.canon (.tuple ens.capturedΓ) ye = Ty.canon (.tuple ens.capturedΓ) (hE ▸ ye') := by
    cases ens with
    | command =>
      cases ens'
      exact ⟨rfl, fun _ => rfl⟩
    | query s =>
      cases ens' with
      | query s' =>
        obtain ⟨Γ, s⟩ := s
        obtain ⟨Γ', s'⟩ := s'
        simp only [Ensures.fn, Ensures.get?, Option.toList, List.map, DataSite.fn, ErlangTerm.list.injEq,
          List.cons.injEq, ErlangTerm.tuple.injEq, and_true] at hens
        obtain ⟨hs1, hG1, hv1⟩ := hens
        have hG1' := Ty.term_inj _ hG1
        simp only [Ty.tuple.injEq] at hG1'
        subst hG1'
        refine ⟨by simp only [Ensures.get?, Option.map_some, siteTerm_inj hs1], fun hE => ?_⟩
        cases hE
        exact hv1
  obtain ⟨hek, hecanon⟩ := hek
  have hkey : PendingShape.key ⟨⟨x, nm, i, o, rj, ens, aΓ, ans, hf⟩, ks, rq, hks⟩ =
      PendingShape.key ⟨⟨x, nm, i, o, rj, ens', aΓ, ans', hf'⟩, ks, rq, hks'⟩ := by
    simp only [PendingShape.key, hek, ShapeKey.mk.injEq, Prod.mk.injEq, true_and, and_true]
    exact hs
  obtain rfl := index_of_key hnd hj hj' hkey
  obtain ⟨⟩ := Option.some.inj (hj.symm.trans hj')
  refine relAltsWith_pendingInj shs j hj ?_
  have hcs' : Ty.comparables [Ty.tuple ks, i, Ty.tuple ens.capturedΓ, Ty.tuple aΓ] = true := hcs
  simp only [Ty.comparables, Bool.and_eq_true] at hcs'
  obtain ⟨hck, hci, hce, hca, -⟩ := hcs'
  have h0 : Ty.rel0 ValRen.refl (.tuple (PendingShape.fields ⟨⟨x, nm, i, o, rj, ens, aΓ, ans, hf⟩, ks, rq, hks⟩))
      (yk, yi, ye, ya, ()) (yk', yi', ye', ya', ()) :=
    ⟨rel0_of_canon hck hcanon, rel0_of_canon hci hval, rel0_of_canon hce (hecanon rfl), rel0_of_canon hca henv,
      trivial⟩
  exact relV_of_down hd hy hy' h0

end

section
variable {M : Model} {L : Layout} {e : Ty}

/-- Values that relate with every name kept have codes of one key. -/
theorem key_of_relV {t : Ty} (hc : t.comparable = true) {X Y : t.den} {za zb : Val} (hX : RelV L t X za)
    (hY : RelV L t Y zb) (h : Ty.relV ValRen.refl t X Y) : dataKey L t za = dataKey L t zb := by
  rw [dataKey_of hc hX, dataKey_of hc hY]
  exact congrArg some (Ty.canonBy_rel (fun h => h) t _ _ (Ty.rel0_down _ h))

/-- News slots of two runs whose requests, read without their wire ids, are one multiset of terms hold each code as
often, by `==`, where each shape is listed once by its key. -/
theorem news_counts {shs : List (PendingShape e)} (hnd : shs.Pairwise fun a b => decide (b.key = a.key) = false)
    (hc : (pendingEntry shs).comparable = true) {ds : List (String × ExternalDeclaredV)} {A C : List (PendingSlot L shs)}
    {effsA effsC : List (Requester × EffectV e)} {nA nC : Nat} (hA : NewsRel M L shs ds A effsA nA)
    (hC : NewsRel M L shs ds C effsC nC) {psA psC : List (Step.Pending e)}
    (hwA : Forall2 (Step.Writes ds) (effsA.zipIdx nA) psA) (hwC : Forall2 (Step.Writes ds) (effsC.zipIdx nC) psC)
    (hp : (psA.map restTerm).Perm (psC.map restTerm)) :
    ∀ y ∈ codesOf M (shareSlots (seconds (A.map PendingSlot.slot))) ++ codesOf M (shareSlots (seconds (C.map PendingSlot.slot))),
      countBy (sameData L (pendingEntry shs)) y (codesOf M (shareSlots (seconds (A.map PendingSlot.slot)))) =
        countBy (sameData L (pendingEntry shs)) y (codesOf M (shareSlots (seconds (C.map PendingSlot.slot)))) := by
  obtain ⟨svA, zsA, hSA, -, hhA, xsA, hpA, hqA⟩ := hA
  obtain ⟨svC, zsC, hSC, -, hhC, xsC, hpC, hqC⟩ := hC
  obtain ⟨svA', hSA', h2A⟩ := seconds_den hSA
  obtain ⟨svC', hSC', h2C⟩ := seconds_den hSC
  obtain ⟨esA, hzA, heA⟩ := news_entries hhA h2A
  obtain ⟨esC, hzC, heC⟩ := news_entries hhC h2C
  rw [codesOf_eq (slotsDen_share hSA') heA, codesOf_eq (slotsDen_share hSC') heC]
  let pend (y : (Ty.dsl .fresh []).den × (pendingEntry shs).den) : Step.Pending e := pendingOf shs y.1 y.2
  obtain ⟨psA', hpsA, hwA'⟩ := forall2_perm_left hpA (Tazuna.Ir.forall2_map_right pend (fun _ _ h => h.2) hqA)
  obtain ⟨psC', hpsC, hwC'⟩ := forall2_perm_left hpC (Tazuna.Ir.forall2_map_right pend (fun _ _ h => h.2) hqC)
  obtain rfl := writes_unique hwA' hwA
  obtain rfl := writes_unique hwC' hwC
  refine counts_of_perm (dataKey L (pendingEntry shs)) (fun z => restTerm (pend z)) hzA hzC
    (fun x _ z x' _ z' h1 h2 => ⟨fun hk => restTerm_alike (pendingOf_alike shs _ _ (relV_of_key hc h1 h2 hk)),
      fun ht => key_of_relV hc h1 h2 (entries_of_terms hnd hc ht)⟩) ?_
  have := ((hpsA.map restTerm).trans hp).trans (hpsC.map restTerm).symm
  simpa [List.map_map, Function.comp_def] using this

end

/-- A service's layout lists each own kind once. -/
theorem ownsOf_nodup (v : ServiceV) (bnd : BoundsV v.records) (e : Ty) : ((Layout.ofService v bnd).ownsOf e).Nodup := by
  have hW : (Layout.ofService v bnd).owns = (Layout.kindsOf v).owns := (allSorted_ofService (bnd := bnd) v).2.2
  unfold Layout.ownsOf
  refine List.filter_sublist.nodup ?_
  rw [hW]
  simp only [Layout.kindsOf, byName]
  refine (List.mergeSort_perm _ _).nodup_iff.2 ?_
  exact (dedupBy_pairwise _ _).imp fun {a _} hab e => by subst e; rw [OwnKey.same_self] at hab; cases hab

section
variable {M : Model} {L : Layout} {T : List TypeDecl} {v : ServiceV}

/-- Two runs from `a0` that end as one term once the wire ids they sent are erased, whatever their counters, are found
the same by `sameT` at every index, where no own kind is listed twice. -/
theorem sameT_holds {P : List AnySite} (chk : Checked P T v) {a0 A X : Step.Acc v} {oA oX : EventsOut L v (shapes v)} {fA fX : TTerm .int}
    (hA : AccRel M L T (shapes v) a0 oA fA 0 (.ok A)) (hX : AccRel M L T (shapes v) a0 oX fX 0 (.ok X))
    {w : Nat} {eqE : EqT (L.sort v.event)} {eqN : EqT (L.sort (pendingEntry (shapes v)))}
    {eqO : EqT (L.sort (.dsl .effect [v.event]))} (heqE : eqFn L v.event = .ok eqE)
    (heqN : eqFn L (pendingEntry (shapes v)) = .ok eqN) (heqO : ownEqT L v.event = .ok eqO) {c : TTerm .bool}
    (hc : sameT L v w eqE eqN eqO oA oX = .ok c)
    {k : Nat} (ht : orderTerm _root_.id a0.state.nextId A = orderTerm _root_.id a0.state.nextId (X.withFresh k))
    (hnd : (L.ownsOf v.event).Nodup) (hqA : Step.QueueOk P A) (hqX : Step.QueueOk P X) :
    Holds M c := by
  obtain ⟨recEq, hrecEq, hc⟩ := bind_ok.1 hc
  obtain ⟨tabEq, htabEq, hc⟩ := bind_ok.1 hc
  cases pure_ok.1 hc
  obtain ⟨recsA, msA, frA, evsA, effsA, osA, hWA, hrA, hmA, -, -, hNA, -, hOA, hevA⟩ := hA
  obtain ⟨recsX, msX, frX, evsX, effsX, osX, hWX, hrX, hmX, -, -, hNX, -, hOX, hevX⟩ := hX
  obtain ⟨psA, hpsA⟩ := newsRel_writes hNA
  obtain ⟨psX, hpsX⟩ := newsRel_writes hNX
  cases Except.ok.inj (hWA psA hpsA)
  cases Except.ok.inj (hWX psX hpsX)
  simp only [orderTerm, accTerm, Step.Acc.withFresh, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.list.injEq] at ht
  obtain ⟨hrec, htab, hpend, -, -, -, hev, -, hown⟩ := ht
  have hpendp : (psA.map restTerm).Perm (psX.map restTerm) := by
    have := (ErlangTerm.sort_eq_iff _ _).1 hpend
    simp only [List.map_append] at this
    have := (List.perm_append_left_iff _ |>.1 this).map fun
      | .tuple (_ :: r) => ErlangTerm.tuple r
      | t => t
    simp only [List.map_map, Function.comp_def] at this
    exact this
  have hcE : v.event.comparable = true :=
    comparable_of_embeddable _ (stateTysOk_iff.1 chk.stateTysOk).2.2.2.2.1.1
  have hcN : (pendingEntry (shapes v)).comparable = true :=
    comparable_of_embeddable _ (stateTysOk_iff.1 chk.stateTysOk).2.2.1
  have hevp : (evsA.map (Ty.canon v.event)).Perm (evsX.map (Ty.canon v.event)) := by
    have := (ErlangTerm.sort_eq_iff _ _).1 hev
    simp only [List.map_append] at this
    exact List.perm_append_left_iff _ |>.1 this
  have hownp : (osA.map (ownTerm _root_.id (funTerm _root_.id))).Perm (osX.map (ownTerm _root_.id (funTerm _root_.id))) := by
    have := (ErlangTerm.sort_eq_iff _ _).1 hown.1
    simp only [List.map_append] at this
    exact List.perm_append_left_iff _ |>.1 this
  have hb : ∀ i b, (oA.bags L eqE eqN eqO oX)[i]? = some b → Holds M (witT (.var (w + i)) b) := by
    intro i b hb
    match i, hb with
    | 0, hb =>
      cases Option.some.inj hb
      exact witT_of_counts _ (itemsEq_data hcE (eqFn_ok _ heqE) (events_codes hevA hevX))
        (events_counts hcE hevA hevX hevp)
    | 1, hb =>
      cases Option.some.inj hb
      exact witT_of_counts _ (itemsEq_data hcN (eqFn_ok _ heqN) (news_codes hNA hNX))
        (news_counts (dedupBy_pairwise _ _) hcN hNA hNX hpsA hpsX hpendp)
    | 2, hb =>
      cases Option.some.inj hb
      exact witT_of_counts _ (itemsEq_own heqO (owns_codes hOA hOX))
        (owns_counts chk.sites hnd (ownEqT_fields heqO) hOA hOX (fun x hx => hqA x (List.mem_append_right _ hx))
          (fun x hx => hqX x (List.mem_append_right _ hx)) hownp)
    | _ + 3, hb => simp [EventsOut.bags] at hb
  refine (holds_allT _).2 fun t ht => ?_
  simp only [List.cons_append, List.mem_cons, List.nil_append] at ht
  rcases ht with rfl | rfl | ht
  · exact eqFn_holds v.records_data chk.recordsComparable hrA hrX hrecEq hrec
  · exact tables_holds v.machines chk.machinesComparable hmA hmX htabEq htab
  · obtain ⟨⟨b, i⟩, hm, rfl⟩ := List.mem_map.1 ht
    exact hb i b (List.mem_zipIdx_iff_getElem?.1 hm)

end

section
variable {M : Model} {L : Layout} {T : List TypeDecl} {v : ServiceV}

/-- The data a model's value reads as is the data it codes. -/
theorem readData_rel {t : Ty} {z : Val} {x : t.den0} (h : readData L t z = some x) : RelD L t x z := by
  unfold readData at h
  split at h
  · rename_i hd
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    exact relV_up t hd _ z (by rw [Ty.up_down]; exact decode_rel t z y hy)
  · cases h

/-- The own effect a model's value of an own kind's variant decodes to is the effect it codes, with its `on_answer`
written at a site of `P` and its input comparable, as every own kind's of a sorted layout is. -/
theorem decodeOwn_rel {P : List AnySite} (hL : SortedLayout L) {d n : Nat} (hE : L.find? (.dsl .effect [v.event]) = some (d, n))
    {k : OwnPlace L v.event} {vals : List Val} {x : OwnEffectV v.event}
    (h : decodeOwn L P v k (.ctor d (L.ownCtor v.event k) vals) = some x) :
    RelV L (.dsl .effect [v.event]) (EffectV.own x) (.ctor d (L.ownCtor v.event k) vals) ∧ x.Reach P := by
  have hk0 : (L.ownsOf v.event)[k.val]? = some (L.ownsOf v.event)[k] := List.getElem?_eq_getElem k.isLt
  have hcmp := hL.ownsComparable (List.getElem_mem k.isLt)
  unfold decodeOwn at h
  simp only [ne_eq, not_true_eq_false, ite_false] at h
  generalize (L.ownsOf v.event)[k] = key at h hk0 hcmp
  cases key with
  | command e name c j rj a =>
    match vals, h with
    | [vi, va], h =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨⟨Γ, site⟩, hs, xi, hxi, xa, hxa, rfl⟩ := h
      obtain ⟨hP, hsite, hΓ⟩ := siteFor_spec hs
      subst hΓ
      exact ⟨⟨d, n, hE, k.val, _, [vi, va], hk0, rfl, rfl, rfl, rfl, rfl, hsite, rfl, vi, va, rfl, readData_rel hxi,
        readData_rel hxa⟩, hP, hcmp _ List.mem_cons_self⟩
  | query e name c j o a =>
    match vals, h with
    | [vi, va], h =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨⟨Γ, site⟩, hs, xi, hxi, xa, hxa, rfl⟩ := h
      obtain ⟨hP, hsite, hΓ⟩ := siteFor_spec hs
      subst hΓ
      exact ⟨⟨d, n, hE, k.val, _, [vi, va], hk0, rfl, rfl, rfl, rfl, rfl, hsite, rfl, vi, va, rfl, readData_rel hxi,
        readData_rel hxa⟩, hP, hcmp _ List.mem_cons_self⟩

/-- A model's value of an own kind's variant whose names term (`ownNames`) holds codes an effect whose names are
below `N`: the converse of `ownNames_holds`. -/
theorem ownNames_below (hL : SortedLayout L) {d n : Nat} (hd : L.find? (.dsl .effect [v.event]) = some (d, n))
    {k : OwnPlace L v.event} {x : OwnEffectV v.event} {i : Nat} (hx : RelV L (.dsl .effect [v.event]) (EffectV.own x) (M.vars i))
    (ht : HoldsRaw M (.is d (L.ownCtor v.event k) (.var i))) {N : Nat} {nt : TTerm .int} (hN : nt.raw.denote M = .int (N : Int))
    {c : TTerm .bool} (hw : ownNames L v.event d k nt (.var i) = some c) (hc : Holds M c) :
    Below (fun P x => OwnEffectV.Rel P x x) N x := by
  obtain ⟨d', n', hd', hr⟩ := hx
  rw [hd] at hd'
  cases hd'
  obtain ⟨k0, key, vals, hk0, hz, hh⟩ := hr
  have hk : k0 = k.val := by
    simp [HoldsRaw, Term.denote, hz, Val.toBool, Layout.ownCtor] at ht
    omega
  subst hk
  have hkey : (L.ownsOf v.event)[k] = key := by
    rw [List.getElem?_eq_getElem k.isLt] at hk0; exact Option.some.inj hk0
  have hcmp := hL.ownsComparable (hkey ▸ List.getElem_mem k.isLt)
  unfold ownNames at hw
  rw [hkey] at hw
  obtain ⟨cs, hcs, rfl⟩ := map_some.1 hw
  rw [holds_allT] at hc
  have hf : ∀ (j : Nat) (t : Ty), key.fields[j]? = some t → ∀ (y : t.den0) (z : Val), vals[j]? = some z → RelD L t y z →
      Ty.rel0 (PartialBijection.below N) t y y := by
    intro j t hj y z hzj hy
    obtain ⟨cj, hcj, hwj⟩ := forall2_getElem? (mapM_forall2 hcs) (i := j) (a := (t, j))
      (by simp [List.getElem?_zipIdx]; simpa using hj)
    have htc : t.comparable = true := hcmp t (List.mem_of_getElem? hj)
    have hden : (TTerm.sel (s := L.sort t) d (L.ownCtor v.event k) j (.var i)).raw.denote M = z := by
      simp [Term.denote, hz, hzj, Layout.ownCtor]
    exact (names_rel0 hN htc hwj (by rw [hden]; exact relD_up t (Ty.isData_of_comparable t htc) y z hy)).1
      (hc cj (List.mem_of_getElem? hcj))
  intro Q hQ
  cases key with
  | command e' name c' i' j' a =>
    cases x with
    | query => exact hh.elim
    | command name' c'' i'' j'' value onAnswer =>
      obtain ⟨⟨Γ0, src, env⟩, hft⟩ := onAnswer
      obtain ⟨-, rfl, rfl, -, -, hΓ, vi, va, rfl, hi, hcap⟩ := hh
      dsimp only at hΓ
      subst hΓ
      have h1 := hf 0 _ rfl value vi rfl hi
      have h2 := hf 1 (.tuple a.Γ) rfl env va rfl hcap
      exact .command _ _ _ _ (Ty.self_of_below hQ _ (hcmp _ (by simp [OwnKey.fields])) h1)
        ⟨env, rfl, Ty.self_of_below hQ _ (hcmp _ (by simp [OwnKey.fields])) h2⟩
  | query e' name c' i' o' a =>
    cases x with
    | command => exact hh.elim
    | query name' c'' i'' o'' value onAnswer =>
      obtain ⟨⟨Γ0, src, env⟩, hft⟩ := onAnswer
      obtain ⟨-, rfl, rfl, -, -, hΓ, vi, va, rfl, hi, hcap⟩ := hh
      dsimp only at hΓ
      subst hΓ
      have h1 := hf 0 _ rfl value vi rfl hi
      have h2 := hf 1 (.tuple a.Γ) rfl env va rfl hcap
      exact .query _ _ _ _ (Ty.self_of_below hQ _ (hcmp _ (by simp [OwnKey.fields])) h1)
        ⟨env, rfl, Ty.self_of_below hQ _ (hcmp _ (by simp [OwnKey.fields])) h2⟩

variable {n : TTerm .int} {N : Nat} (hn : n.raw.denote M = .int (N : Int))
include hn

/-- Instance tables whose names term holds hold instances related to themselves under every renaming that keeps the
counters below `N`: the converse of `machines_names`. -/
theorem machines_below : (ms : List (MachineV v.records v.event)) →
    (∀ m ∈ ms, m.key.comparable = true ∧ m.state.comparable = true) →
    (xs : PerMachine (fun m => TTerm (L.sort m.table)) ms) → (sms : Step.Machines ms) → MachinesRel M L T ms xs sms →
    {c : TTerm .bool} → namesMachinesT L n ms xs = some c → Holds M c →
    ∀ {Q : PartialBijection}, Q.Fixes N → Step.Machines.Rel Q sms sms
  | [], _, .nil, .nil, _, _, _, _, _, _ => trivial
  | m :: ms, hc, .cons x xs, .cons insts sms, ⟨⟨tbl, ht, hi⟩, hr⟩, c, h, hh, Q, hQ => by
    obtain ⟨c1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c2, h2, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [holds_and] at hh
    have hm := hc m (List.mem_cons_self ..)
    have htc : m.table.comparable = true := by
      simp only [MachineV.table, Ty.comparable, Bool.and_eq_true]
      exact ⟨hm.1, hm.2⟩
    subst hi
    exact ⟨insts_of_table (T := T) (Ty.self_of_below hQ _ htc ((names_rel0 hn htc h1 ht).1 hh.1)),
      machines_below ms (fun m' hm' => hc m' (List.mem_cons_of_mem _ hm')) xs sms hr h2 hh.2 hQ⟩

end

theorem ctor_of_is {M : Model} {d k : Nat} {t : Term} (h : HoldsRaw M (.is d k t)) : ∃ vals, t.denote M = .ctor d k vals := by
  simp only [HoldsRaw, Term.denote] at h
  split at h
  · rename_i d' k' vs he
    simp only [Val.toBool, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨vs, he⟩
  · simp [Val.toBool] at h

/-- A commute line's counterexample is honest: wherever a model satisfies a commute target's target question and its
values decode to a state and two own effects, the two effects' orders, as Lean runs them, show a disabling, a fault in
one order only, or different ends under both renamings of the two effects' counters (`commuteOrders`), so prove's
engine-bug branch is unreachable. The question asserts the state's names, its pending requests' included, and the
effects' below the counter, so the actual other order it compares stands for the canonical one with the two counters
swapped (`swap_meets`), and its comparisons find two runs the same wherever Lean does (`sameT_holds`). -/
theorem commute_cti {c : CheckedSpec} {v : ServiceV} (hv : v ∈ c.spec.services) {bnd : BoundsV v.records}
    (senv : ServiceEnv (Layout.ofService v bnd) v (shapes v)) {coded : StateCoded (Layout.ofService v bnd) v}
    {k1 k2 : OwnPlace (Layout.ofService v bnd) v.event}
    {bq tq : TypedScript} (hq : commuteQuestions (Layout.ofService v bnd) c.T c.P v senv coded k1 k2 = .ok (bq, tq))
    {M : Model} (hM : ∀ a ∈ tq.script.asserts, HoldsRaw M a) {s : State v}
    (hS : (SymState.vars (L := Layout.ofService v bnd) (v := v) (shs := shapes v) 0).decode M (Layout.ofService v bnd) c.T = some s)
    {x1 x2 : OwnEffectV v.event}
    (hd1 : decodeOwn (Layout.ofService v bnd) c.P v k1 (M.vars (commuteVar v)) = some x1)
    (hd2 : decodeOwn (Layout.ofService v bnd) c.P v k2 (M.vars (commuteVar v + 1)) = some x2) :
    (commuteOrders c.T ({ state := s } : Step.Acc v) x1 x2).violated = true := by
  have chk := c.checked v hv
  have hev := c.equivariant v hv
  have hnd := ownsOf_nodup v bnd v.event
  have hL := sorted_ofService v (bnd := bnd)
  generalize Layout.ofService v bnd = L at *
  obtain ⟨o, ho, hq⟩ := bind_ok.1 hq
  obtain ⟨w1, -, hq⟩ := bind_ok.1 hq
  obtain ⟨w2, -, hq⟩ := bind_ok.1 hq
  obtain ⟨n1, hn1, hq⟩ := bind_ok.1 hq
  obtain ⟨n2, hn2, hq⟩ := bind_ok.1 hq
  obtain ⟨np, hnp, hq⟩ := bind_ok.1 hq
  obtain ⟨vars, -, hq⟩ := bind_ok.1 hq
  obtain ⟨dts, -, hq⟩ := bind_ok.1 hq
  cases pure_ok.1 hq
  have hH : ∀ a, a ∈ [(stateContext coded).below.raw, (stateContext coded).names.raw, Term.is senv.dE (L.ownCtor v.event k1) (.var (commuteVar v)),
      .is senv.dE (L.ownCtor v.event k2) (.var (commuteVar v + 1)), n1.raw, n2.raw, np.raw, o.codes.raw, o.cond.raw, o.viol.raw] → HoldsRaw M a :=
    fun a ha => hM a (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [TypedScript.script])
  have hH' : ∀ a : TTerm .bool, a.raw ∈ [(stateContext coded).below.raw, (stateContext coded).names.raw,
      Term.is senv.dE (L.ownCtor v.event k1) (.var (commuteVar v)), .is senv.dE (L.ownCtor v.event k2) (.var (commuteVar v + 1)),
      n1.raw, n2.raw, np.raw, o.codes.raw, o.cond.raw, o.viol.raw] → Holds M a := fun a ha => hH a.raw ha
  have hR := decode_state hS
  obtain ⟨-, hbT, hnT⟩ := stateContext_ok coded
  have hinv := decode_inv chk.reach hS
  let a0 : Step.Acc v := { state := s }
  have hqk : Step.QueueOk c.P a0 := nofun
  -- The two effects, and the names the question asserts below the counter.
  have ht1 : HoldsRaw M (.is senv.dE (L.ownCtor v.event k1) (.var (commuteVar v))) := hH _ (by simp)
  have ht2 : HoldsRaw M (.is senv.dE (L.ownCtor v.event k2) (.var (commuteVar v + 1))) := hH _ (by simp)
  obtain ⟨vs1, hz1⟩ := ctor_of_is ht1
  obtain ⟨vs2, hz2⟩ := ctor_of_is ht2
  simp only [Term.denote] at hz1 hz2
  obtain ⟨hx1, hreach1⟩ := decodeOwn_rel hL senv.hE (hz1 ▸ hd1)
  obtain ⟨hx2, hreach2⟩ := decodeOwn_rel hL senv.hE (hz2 ▸ hd2)
  rw [← hz1] at hx1
  rw [← hz2] at hx2
  have hb1 := ownNames_below hL senv.hE hx1 ht1 hR.fresh (need_ok.1 hn1) (hH n1.raw (by simp))
  have hb2' := ownNames_below hL senv.hE hx2 ht2 hR.fresh (need_ok.1 hn2) (hH n2.raw (by simp))
  have hsa : Below Step.Acc.Self a0.state.fresh a0 := by
    obtain ⟨cr, hcr, h⟩ := Option.bind_eq_some_iff.1 hnT
    obtain ⟨cm, hcm, hce⟩ := Option.map_eq_some_iff.1 h
    have hn : Holds M (stateContext coded).names := hH (stateContext coded).names.raw (by simp)
    rw [← hce, holds_and] at hn
    intro Q hQ
    exact Step.State.Self.acc ⟨Ty.self_of_below hQ _ chk.recordsComparable
      ((names_rel0 hR.fresh chk.recordsComparable hcr hR.records).1 hn.1),
      machines_below hR.fresh v.machines chk.machinesComparable _ _ hR.machines hcm hn.2 hQ,
      (namesPending_supp chk hR (need_ok.1 hnp)).1 (hH np.raw (by simp)) Q hQ⟩
  -- The six internal steps, exact where their conditions hold.
  obtain ⟨r, hr, henc⟩ := bind_ok.1 ho
  obtain ⟨apply, ca, y1, y2, happ, h1, h2, h3, h4, h5, h6, hq1, hq2, hrc⟩ := commuteSteps_ok hr
  obtain ⟨⟨⟨ko1, a1⟩, c1⟩, ⟨⟨ko2, a2⟩, c2⟩, ⟨⟨ko3, b1⟩, c3⟩, ⟨⟨ko4, b2⟩, c4⟩, ⟨⟨ko5, d1⟩, c5⟩, ⟨⟨ko6, d2⟩, c6⟩, codes⟩ := r
  dsimp only at h1 h2 h3 h4 h5 h6 hrc henc
  subst hrc
  obtain ⟨eqE, heqE, henc⟩ := bind_ok.1 henc
  obtain ⟨eqN, heqN, henc⟩ := bind_ok.1 henc
  obtain ⟨eqO, heqO, henc⟩ := bind_ok.1 henc
  obtain ⟨sameC, hsameC, henc⟩ := bind_ok.1 henc
  obtain ⟨sameD, hsameD, henc⟩ := bind_ok.1 henc
  obtain rfl := pure_ok.1 henc
  have hcodes := hH' (allT [ca, y1, y2]) (by simp)
  have hcond := hH' _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_self ..)))))))))
  have hviol := hH' _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))
  simp only [holds_allT, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hcodes hcond
  obtain ⟨hca, hy1, hy2⟩ := hcodes
  replace hy1 := (ownCodesT_exact hq1).1 hy1
  replace hy2 := (ownCodesT_exact hq2).1 hy2
  obtain ⟨hc1, hc3, hc2, hc4, hc5, hc6⟩ := hcond
  have hshs : ∀ sh ∈ shapes v, sh.InSites c.P := fun _ => shapes_inSites chk.reach
  obtain ⟨vals1, he1, hk1⟩ := own_key hx1 ht1 rfl
  obtain ⟨vals2, he2, hk2⟩ := own_key hx2 ht2 rfl
  have hq0 : (Term.int 0).denote M = .int ((0 : Nat) : Int) := rfl
  have hnowOf : ∀ {b : Step.Acc v}, b.state.now = a0.state.now → (SymState.vars (L := L) (v := v) (shs := shapes v) 0).now.raw.denote M = .int b.state.now :=
    fun h => by rw [h]; exact hR.now
  have eA1 := ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) a0 happ hca senv hR.records hR.now hR.fresh
    hR.nextId hq0 hR.machines (eff := .var (commuteVar v)) x1 hreach1 he1 hk1 h1 hy1
  have hfr1 : (Term.add (SymState.vars (L := L) (v := v) (shs := shapes v) 0).fresh.raw (.int 1)).denote M =
      .int (Int.ofNat (a0.withFresh (a0.state.fresh + 1)).state.fresh) := by
    simp only [Term.denote, hR.fresh, Val.toInt, Step.Acc.withFresh]; push_cast; rfl
  have eC1 := ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) (a0.withFresh (a0.state.fresh + 1)) happ hca
    senv hR.records hR.now hfr1 hR.nextId hq0 hR.machines (eff := .var (commuteVar v + 1)) x2 hreach2 he2 hk2 h3 hy2
  have eD1 := ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) a0 happ hca senv hR.records hR.now hR.fresh
    hR.nextId hq0 hR.machines (eff := .var (commuteVar v + 1)) x2 hreach2 he2 hk2 h5 hy2
  simp only [holds_and, holds_not, holds_or] at hviol
  obtain ⟨hfa1, hrest⟩ := hviol
  have hA1 := acc_of_encode eA1.2 hc1 hfa1
  obtain ⟨b, hb⟩ := hA1.ok
  have hA1b : AccRel M L c.T (shapes v) a0 a1.done a1.fresh 0 (.ok b) := hb ▸ hA1
  obtain ⟨hbr, hbm, hbf, hbn, hbnow, osb, hbown, hbq, -⟩ := hA1b.ends
  have hc2' : Holds M c2 := by
    rw [holds_ite] at hc2
    simpa [Holds, Holds, show (a1.fault.raw.denote M).toBool = false by simpa [Holds, Holds] using hfa1] using hc2
  have eA2 := ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) b happ hca senv hbr (hnowOf hbnow) hbf hbn hbq
    hbm (eff := .var (commuteVar v + 1)) x2 hreach2 he2 hk2 h2 hy2
  have hqb := Step.runOwn_queue c.T chk.sites chk.reach a0 hinv hqk x1 hb
  have hinvb := Step.runOwn_inv c.T chk.sites chk.reach a0 hinv x1 hb
  have hfb := Step.runOwn_fresh c.T hb
  show (commuteOrders c.T a0 x1 x2).violated = true
  unfold commuteOrders
  rw [hb]
  dsimp only
  rcases hrest with ⟨hfb1, hna2⟩ | ⟨hnb1, hnagree⟩
  · -- The second faults alone but not after the first: a disabling.
    obtain ⟨g, hg⟩ := (fault_iff_of_encode eC1.2 hc3).1 hfb1
    obtain ⟨A, hA⟩ := (acc_of_encode eA2.2 hc2' hna2).ok
    rw [hg, hA]
    rfl
  have hC1 := acc_of_encode eC1.2 hc3 hnb1
  obtain ⟨c', hc'⟩ := hC1.ok
  have hC1c : AccRel M L c.T (shapes v) (a0.withFresh (a0.state.fresh + 1)) b1.done b1.fresh 0 (.ok c') := hc' ▸ hC1
  obtain ⟨hcr, hcm, -, hcn, hcnow, osc, hcown, hcq, -⟩ := hC1c.ends
  have hff : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).fresh.raw.denote M = .int (Int.ofNat (c'.withFresh a0.state.fresh).state.fresh) := by
    simp only [Step.Acc.withFresh]; rw [hR.fresh]
  have eC2 := ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) (c'.withFresh a0.state.fresh) happ hca senv hcr
    (hnowOf (b := c'.withFresh a0.state.fresh) (by simpa [Step.Acc.withFresh] using hcnow)) hff hcn hcq hcm
    (eff := .var (commuteVar v)) x1 hreach1 he1 hk1 h4 hy1
  have hc4' : Holds M c4 := by
    rw [holds_ite] at hc4
    simpa [Holds, Holds, show (b1.fault.raw.denote M).toBool = false by simpa [Holds, Holds] using hnb1] using hc4
  simp only [holds_not, holds_allT, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, not_or, not_and] at hnagree
  obtain ⟨hnboth, hnrest⟩ := hnagree
  have hcanon : ¬ Holds M b2.fault → ∃ Cr, Step.runOwn c.T (c'.withFresh a0.state.fresh) x1 = .ok Cr ∧
      AccRel M L c.T (shapes v) a0 (b1.done.join b2.done) b2.fresh 0 (.ok Cr) := fun hb2 => by
    have hC2 := acc_of_encode eC2.2 hc4' hb2
    obtain ⟨Cr, hCr⟩ := hC2.ok
    have hj := AccRel.bind (g := fun c'' => Step.runOwn c.T (c''.withFresh a0.state.fresh) x1) hC1
      fun c'' os hr hown hrec hms hfr hn hq hO => by
        rw [hc'] at hr; cases hr
        obtain rfl : os = osc := List.append_cancel_left (hown.symm.trans hcown)
        exact AccRel.of_fresh hC2
    rw [hc'] at hj
    exact ⟨Cr, hCr, AccRel.of_fresh (k := a0.state.fresh + 1)
      (show AccRel M L c.T (shapes v) (a0.withFresh (a0.state.fresh + 1)) (b1.done.join b2.done) b2.fresh 0 (.ok Cr) by
        unfold EventsOut.join; simpa [bind, Except.bind, hCr] using hj)⟩
  have hCan : ∀ Cr, Step.runOwn c.T (c'.withFresh a0.state.fresh) x1 = .ok Cr → Step.canonOther c.T a0 x1 x2 =
      .ok ((Cr.withFresh (a0.state.fresh + 2)).mapWire (wireSwap a0.state.nextId c'.state.nextId Cr.state.nextId)
        wireSwap_inj fun _ => wireSwap_lt) :=
    fun Cr hCr => by
      unfold Step.canonOther
      rw [hc']
      simp only [bind, Except.bind]
      rw [hCr]
      rfl
  by_cases ha2 : Holds M a2.fault
  · have hb2 : ¬ Holds M b2.fault := hnboth ha2
    -- The first order faults at its second step and the canonical other order does not.
    obtain ⟨g2, hg2⟩ := (fault_iff_of_encode eA2.2 hc2').1 ha2
    obtain ⟨Cr, hCr, -⟩ := hcanon hb2
    rw [hc', hg2, hCan Cr hCr]
    rfl
  have hA2 := acc_of_encode eA2.2 hc2' ha2
  obtain ⟨A, hA⟩ := hA2.ok
  by_cases hb2 : Holds M b2.fault
  · -- The canonical other order faults at its second step and the first order does not.
    obtain ⟨g4, hg4⟩ := (fault_iff_of_encode eC2.2 hc4').1 hb2
    have hCe : Step.canonOther c.T a0 x1 x2 = .error g4 := by
      unfold Step.canonOther
      rw [hc']
      simp only [bind, Except.bind]
      rw [hg4]
    rw [hc', hA, hCe]
    rfl
  -- Both orders end: they differ under both counter renamings, and A differs from the actual other order.
  obtain ⟨Cr, hCr, hCacc⟩ := hcanon hb2
  obtain ⟨hsC, hsD⟩ := hnrest ha2
  have hAacc : AccRel M L c.T (shapes v) a0 (a1.done.join a2.done) a2.fresh 0 (.ok A) := by
    have hj := AccRel.bind (g := fun b' => Step.runOwn c.T b' x2) hA1 fun b' os hr hown hrec hms hfr hn hq hO => by
      rw [hb] at hr; cases hr
      obtain rfl : os = osb := List.append_cancel_left (hown.symm.trans hbown)
      exact acc_of_encode eA2.2 hc2' ha2
    rw [hb] at hj
    unfold EventsOut.join; simpa [bind, Except.bind, hA] using hj
  have hqA := Step.runOwn_queue c.T chk.sites chk.reach b hinvb hqb x2 hA
  have hqc := Step.runOwn_queue c.T chk.sites chk.reach (a0.withFresh (a0.state.fresh + 1)) (hinv.congr rfl) hqk x2 hc'
  have hinvc : Step.PendingInv c.P (c'.withFresh a0.state.fresh).state :=
    (Step.runOwn_inv c.T chk.sites chk.reach (a0.withFresh (a0.state.fresh + 1)) (hinv.congr rfl) x2 hc').congr rfl
  have hqCr := Step.runOwn_queue c.T chk.sites chk.reach (c'.withFresh a0.state.fresh) hinvc hqc x1 hCr
  have hnoD : ∀ d D, Step.runOwn c.T a0 x2 = .ok d → Step.runOwn c.T d x1 = .ok D →
      orderTerm _root_.id a0.state.nextId D ≠ orderTerm _root_.id a0.state.nextId A := by
    intro d D hd hD heq
    have hfd1 : ¬ Holds M d1.fault := fun h => by
      obtain ⟨g, hg⟩ := (fault_iff_of_encode eD1.2 hc5).1 h
      rw [hd] at hg; cases hg
    have hD1d : AccRel M L c.T (shapes v) a0 d1.done d1.fresh 0 (.ok d) := hd ▸ acc_of_encode eD1.2 hc5 hfd1
    obtain ⟨hdr, hdm, hdf, hdn, hdnow, osd, hdown, hdq, -⟩ := hD1d.ends
    have eD2 := ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) d happ hca senv hdr (hnowOf hdnow) hdf hdn
      hdq hdm (eff := .var (commuteVar v)) x1 hreach1 he1 hk1 h6 hy1
    have hc6' : Holds M c6 := by
      rw [holds_ite] at hc6
      simpa [Holds, Holds, show (d1.fault.raw.denote M).toBool = false by simpa [Holds, Holds] using hfd1] using hc6
    have hfd2 : ¬ Holds M d2.fault := fun h => by
      obtain ⟨g, hg⟩ := (fault_iff_of_encode eD2.2 hc6').1 h
      rw [hD] at hg; cases hg
    have hj := AccRel.bind (g := fun d' => Step.runOwn c.T d' x1) (acc_of_encode eD1.2 hc5 hfd1)
      fun d' os hr hown hrec hms hfr hn hq hO => by
        rw [hd] at hr; cases hr
        obtain rfl : os = osd := List.append_cancel_left (hown.symm.trans hdown)
        exact acc_of_encode eD2.2 hc6' hfd2
    rw [hd] at hj
    have hDacc : AccRel M L c.T (shapes v) a0 (d1.done.join d2.done) d2.fresh 0 (.ok D) := by
      unfold EventsOut.join; simpa [bind, Except.bind, hD] using hj
    have hqd := Step.runOwn_queue c.T chk.sites chk.reach a0 hinv hqk x2 hd
    have hinvd := Step.runOwn_inv c.T chk.sites chk.reach a0 hinv x2 hd
    have hqD := Step.runOwn_queue c.T chk.sites chk.reach d hinvd hqd x1 hD
    exact hsD hc5 hc6' hfd1 hfd2 (sameT_holds chk hAacc hDacc heqE heqN heqO hsameD (k := D.state.fresh) heq.symm hnd hqA hqD)
  rw [hc', hA, hCan Cr hCr]
  have hsC' : orderTerm _root_.id a0.state.nextId
      ((Cr.withFresh (a0.state.fresh + 2)).mapWire (wireSwap a0.state.nextId c'.state.nextId Cr.state.nextId)
        wireSwap_inj fun _ => wireSwap_lt) ≠
      orderTerm _root_.id a0.state.nextId A := fun heq => by
    rw [orderTerm_mapWire (σ := wireSwap a0.state.nextId c'.state.nextId Cr.state.nextId) (eraseNew_wireSwap _ _ _)
      (Cr.withFresh (a0.state.fresh + 2)) wireSwap_inj (fun _ => wireSwap_lt)] at heq
    exact hsC hb2 (sameT_holds chk hAacc hCacc heqE heqN heqO hsameC heq.symm hnd hqA hqCr)
  have hsw : orderTerm (swapFn a0.state.fresh) a0.state.nextId
      ((Cr.withFresh (a0.state.fresh + 2)).mapWire (wireSwap a0.state.nextId c'.state.nextId Cr.state.nextId)
        wireSwap_inj fun _ => wireSwap_lt) ≠
      orderTerm _root_.id a0.state.nextId A := fun heq => by
    obtain ⟨hl, hag⟩ := Step.actual_canon c.T hev hsa hb1 hb2'
    rcases hl with ⟨-, hf⟩ | ⟨d, -, -, hd, -⟩
    · rw [hc'] at hf; exact hf.elim
    rcases hag d hd with h | ⟨-, hf⟩
    · cases hD : Step.runOwn c.T d x1 with
      | error => rw [hD, hCan Cr hCr] at h; exact h.elim
      | ok D => exact hnoD d D hd hD ((swap_meets c.T hev hsa hb1 hb2' hd hD (hCan Cr hCr)).trans heq)
    · rw [hCan Cr hCr] at hf; exact hf.elim
  simp only [sameUpToSwap, List.any_cons, List.any_nil, Bool.or_false, beq_eq_false_iff_ne.2 hsC',
    beq_eq_false_iff_ne.2 hsw, Bool.false_or]
  cases hd : Step.runOwn c.T a0 x2 with
  | error => rfl
  | ok d =>
    cases hD : Step.runOwn c.T d x1 with
    | error => simp only [bind, Except.bind, hD]; rfl
    | ok D => simp only [bind, Except.bind, hD, beq_eq_false_iff_ne.2 (hnoD d D hd hD)]; rfl

end Tazuna.Smt
