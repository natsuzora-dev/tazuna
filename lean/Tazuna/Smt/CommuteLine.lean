import Tazuna.Smt.Commute
import Tazuna.Smt.Cover
import Tazuna.Smt.LayoutCovers

/-! What a commute line's answers say of a state: the two effects of its kinds commute from every step in progress whose
state fits the slots and whose two effects some value codes (`commutes_at`). The state's values and the two effects'
make a model of the question's variables (`coverModel`), as for the step questions, so the per-model theorem
(`commute_sound`) applies. An unsat target question says so where the bound question is unsat too, or where the codes
of the two kinds and of `apply` fit (`CommuteCodesFit`) and every internal step the two orders run fits
(`CommuteFits`). Either way the line reads `Prove.withinBounds` (`CommuteVerdict`). -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {L : Layout} {T : List TypeDecl} {v : ServiceV}

theorem sortedAlts_ge {d : Nat} : (k : Nat) → (vs : List (List Ty)) → {w : Val} → SortedAlts L d k vs w →
    ∃ k' vals, w = .ctor d k' vals ∧ k ≤ k'
  | k, [], _, ⟨_, h⟩ => ⟨0, [], h, by omega⟩
  | k, _ :: vs, _, ⟨k', vals, h, hc⟩ => by
    rcases hc with ⟨rfl, -⟩ | ⟨hne, hr⟩
    · exact ⟨k', vals, h, Nat.le_refl _⟩
    · obtain ⟨k'', vals', h', hle⟩ := sortedAlts_ge (k + 1) vs hr
      exact ⟨k'', vals', h', by omega⟩

theorem occupied_mem {sv : List (Bool × List Val)} {p : Bool × List Val} (hp : p ∈ sv) (h : p.1 = true) :
    p.2 ∈ occupied sv := by
  simp only [occupied, List.mem_filterMap]
  exact ⟨p, hp, by simp [h]⟩

mutual
/-- A value that codes data has its type's sort. -/
theorem sorted_of_relData : (t : Ty) → (x : t.den0) → (z : Val) → RelData L t x z → Sorted L t z
  | .int, x, _, h | .point _, x, _, h | .span, x, _, h | .bool, x, _, h => ⟨x, h⟩
  | .str, x, _, h => ⟨(x : Str), h⟩
  | .dsl .fresh _, x, _, h => ⟨_, h⟩
  | .id, x, _, ⟨d, n, hf, h⟩ => by
    subst h
    cases x with
    | fresh s i => exact ⟨d, n, hf, .inl ⟨s, i, rfl⟩⟩
    | named s => exact ⟨d, n, hf, .inr ⟨s, rfl⟩⟩
  | .adt i a vs, x, z, ⟨d, n, hf, h⟩ => ⟨d, n, hf, sortedAlts_of_relData d 0 vs x z h⟩
  | .tuple ts, x, z, ⟨d, n, vals, hf, hz, h⟩ => ⟨d, n, vals, hf, hz, sortedVs_of_relDatas ts x vals h⟩
  | .bag t, _, _, ⟨d, n, dt, sv, h1, h3, h4, h5, _, _, hh⟩ => by
    subst h3 h4
    refine ⟨d, sv.length, dt, sv, h1, collView_slots sv h5, fun p hp hb z hz => ?_⟩
    obtain ⟨y, -, z', hz', hr⟩ := forall2_mem_right hh p.2 (occupied_mem hp hb)
    rw [hz] at hz'
    cases hz'
    exact sorted_of_relData t y _ hr
  | .list t, _, _, ⟨d, n, dt, sv, h1, h3, h4, h5, hh⟩ => by
    subst h3 h4
    refine ⟨d, sv.length, dt, sv, h1, collView_slots sv h5, fun p hp hb z hz => ?_⟩
    obtain ⟨y, -, z', hz', hr⟩ := forall2_mem_right hh p.2 (occupied_mem hp hb)
    rw [hz] at hz'
    cases hz'
    exact sorted_of_relData t y _ hr
  | .table k w, _, _, ⟨d, n, dt, sv, h1, h3, h4, h5, _, _, hh⟩ => by
    subst h3 h4
    refine ⟨d, sv.length, dt, sv, h1, collView_slots sv h5, fun p hp hb zk zv hz => ?_⟩
    obtain ⟨y, -, zk', zv', hz', hk, hw⟩ := forall2_mem_right hh p.2 (occupied_mem hp hb)
    rw [hz] at hz'
    cases hz'
    exact ⟨sorted_of_relData k y.1 _ hk, sorted_of_relData w y.2 _ hw⟩
theorem sortedVs_of_relDatas : (ts : List Ty) → (x : (Ty.semsWith Dsl.base ts).1) → (zs : List Val) → RelDatas L ts x zs →
    SortedVs L ts zs
  | [], _, _, h => by subst h; trivial
  | t :: ts, (x, xs), _, ⟨z, zs, h, hz, hzs⟩ => by
    subst h
    exact ⟨sorted_of_relData t x z hz, sortedVs_of_relDatas ts xs zs hzs⟩
theorem sortedAlts_of_relData (d : Nat) : (k : Nat) → (vs : List (List Ty)) → (x : (Ty.semAltsWith Dsl.base vs).1) →
    (z : Val) → RelDataAlts L d k vs x z → SortedAlts L d k vs z
  | k, fs :: _, .inl x, _, ⟨vals, h, hr⟩ => ⟨k, vals, h, .inl ⟨rfl, sortedVs_of_relDatas fs x vals hr⟩⟩
  | k, _ :: vs, .inr y, z, h => by
    have hs := sortedAlts_of_relData d (k + 1) vs y z h
    obtain ⟨k', vals, hz, hle⟩ := sortedAlts_ge (k + 1) vs hs
    exact ⟨k', vals, hz, .inr ⟨by omega, hs⟩⟩
end

theorem sorted_capRel {t : Ty} {f : Fun t} {z : Val} (h : CapRel L f z) : Sorted L (.tuple f.Γ) z := by
  obtain ⟨d, n, vals, hf, hz, hr⟩ := h
  exact ⟨d, n, vals, hf, hz, sortedVs_of_relDatas f.Γ f.env vals hr⟩

/-- A value that codes an own effect has the effect datatype's sort. -/
theorem effectSorted_of_rel {e : Ty} {x : OwnEffectV e} {z : Val}
    (h : RelV L (.dsl .effect [e]) (EffectV.own x) z) : EffectSorted L e z := by
  obtain ⟨d, n, hf, hr⟩ := h
  obtain ⟨k, key, vals, hk, hz, hh⟩ := hr
  refine ⟨d, n, _, vals, hf, hz, .inl ⟨key.fields, ?_, ?_⟩⟩
  · rw [Layout.effectFields, List.getElem?_append_right (by simp)]
    simp [hk]
  · cases key with
    | command e' name c i j a =>
      cases x with
      | query => exact hh.elim
      | command name' c' i' j' value onAnswer =>
        obtain ⟨-, rfl, rfl, -, -, hΓ, vi, va, rfl, hi, hcap⟩ := hh
        exact ⟨sorted_of_relData _ _ _ hi, hΓ ▸ sorted_capRel hcap, trivial⟩
    | query e' name c i o a =>
      cases x with
      | command => exact hh.elim
      | query name' c' i' o' value onAnswer =>
        obtain ⟨-, rfl, rfl, -, -, hΓ, vi, va, rfl, hi, hcap⟩ := hh
        exact ⟨sorted_of_relData _ _ _ hi, hΓ ▸ sorted_capRel hcap, trivial⟩

/-- An own effect some value codes is coded by one of its effect datatype's sort: its fields fixed (`fixV`), which
keeps them related. -/
theorem effFix (hL : SortedLayout L) {e : Ty} {x : OwnEffectV e} {z : Val} (h : RelV L (.dsl .effect [e]) (EffectV.own x) z) :
    ∃ z', RelV L (.dsl .effect [e]) (EffectV.own x) z' ∧
      ∀ dts σ, L.datatypes? = some dts → L.sort? (.dsl .effect [e]) = some σ → Val.InSort dts σ z' := by
  obtain ⟨d, n, hf, hr⟩ := h
  obtain ⟨k, key, vals, hk, -, hh⟩ := hr
  have hfs : (L.effectFields e)[(L.effectsOf e).length + k]? = some key.fields := by
    rw [Layout.effectFields, List.getElem?_append_right (by simp)]
    simp [hk]
  refine ⟨.ctor d ((L.effectsOf e).length + k) (fixVs L key.fields vals), ⟨d, n, hf, k, key, _, hk, rfl, ?_⟩,
    fun dts σ hd hs => ?_⟩
  · cases key with
    | command e' name c i j a =>
      cases x with
      | query => exact hh.elim
      | command name' c' i' j' value onAnswer =>
        obtain ⟨h1, h2, rfl, h4, h5, h6, vi, va, rfl, hi, dg, ng, valsg, hfg, rfl, hrs⟩ := hh
        refine ⟨h1, h2, rfl, h4, h5, h6, _, _, rfl, fixV_relData _ _ _ hi, dg, ng, _, hfg, ?_, fixVs_relDatas _ _ _ hrs⟩
        simp [fixV, ← h6, hfg, Val.args]
    | query e' name c i o a =>
      cases x with
      | command => exact hh.elim
      | query name' c' i' o' value onAnswer =>
        obtain ⟨h1, h2, rfl, h4, h5, h6, vi, va, rfl, hi, dg, ng, valsg, hfg, rfl, hrs⟩ := hh
        refine ⟨h1, h2, rfl, h4, h5, h6, _, _, rfl, fixV_relData _ _ _ hi, dg, ng, _, hfg, ?_, fixVs_relDatas _ _ _ hrs⟩
        simp [fixV, ← h6, hfg, Val.args]
  · obtain ⟨d', n', hf', rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [hf] at hf'
    cases hf'
    obtain ⟨D, hD1, hD2⟩ := find_datatype hd hf
    have hdata : Ty.isDatas key.fields = true := by
      simpa [Ty.isData] using (effectFields_sorted hL (List.mem_of_getElem? hfs)).2
    simp only [Layout.datatype?] at hD1
    split at hD1
    · rename_i hnil; rw [hnil] at hfs; simp at hfs
    · simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hD1
      obtain ⟨fss, hfss, rfl⟩ := hD1
      have hss := mapM_getElem? hfss ((L.effectsOf e).length + k)
      rw [hfs, Option.bind_some] at hss
      have hsome : (key.fields.mapM L.sort?).isSome := by
        have := mapM_isSome (fun x => x.mapM L.sort?) (L.effectFields e)
        rw [hfss] at this
        exact List.all_eq_true.1 this.symm _ (List.mem_of_getElem? hfs)
      obtain ⟨ss, hss''⟩ := Option.isSome_iff_exists.1 hsome
      have hss' : fss[(L.effectsOf e).length + k]? = some ss := hss.trans hss''
      exact inSort_ctor hD2 hss' (fixVs_inSorts hd key.fields hdata vals ss hss'')

/-- The values of a commute question's index variables. -/
def witVals (ws : Nat → Nat) : List Val := (List.range 6).map fun i => .int (ws i)

theorem coverModel_prefix {base : List Val} (rest : List Val) {n : Nat} (h : n < base.length) :
    (coverModel L (base ++ rest)).vars n = (coverModel L base).vars n := by
  rw [coverModel_vars (L := L) (w := base[n]) (by rw [List.getElem?_append_left h, List.getElem?_eq_getElem h]),
    coverModel_vars (List.getElem?_eq_getElem h)]

/-- Models of a commute question's variables whose index variables start at `w`: the state's values, then the two
effects', then 0 up to `w`, then any index values; each agrees with `M0` on the state's and effects' variables. -/
theorem commute_model (hL : SortedLayout L) {s : State v} (hkeys : Step.KeysOk T s) (hW : Within L (shapes v) s)
    {x1 x2 : OwnEffectV v.event}
    (he1 : ∃ z, RelV L (.dsl .effect [v.event]) (EffectV.own x1) z) (he2 : ∃ z, RelV L (.dsl .effect [v.event]) (EffectV.own x2) z) :
    ∃ (M0 : Model) (Mw : Nat → (Nat → Nat) → Model), (∀ w, commuteVar v + 2 ≤ w → WitFamily w (Mw w)) ∧
      (∀ w ws n, n < commuteVar v + 2 → (Mw w ws).vars n = M0.vars n) ∧
      (∀ w ws n (h : n < (commuteQTys v w).length), VarSorted L (commuteQTys v w)[n] ((Mw w ws).vars n)) ∧
      (∀ w ws, LayoutSorted L (commuteQTys v w) (Mw w ws)) ∧
      (∀ w ws, (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode (Mw w ws) L T = some s) ∧
      RelV L (.dsl .effect [v.event]) (EffectV.own x1) (M0.vars (commuteVar v)) ∧
      RelV L (.dsl .effect [v.event]) (EffectV.own x2) (M0.vars (commuteVar v + 1)) := by
  obtain ⟨⟨pv, hpv, hsome⟩, -⟩ := hW
  obtain ⟨vals, hvals⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨z1, hz1, hi1⟩ := effFix hL he1.choose_spec
  obtain ⟨z2, hz2, hi2⟩ := effFix hL he2.choose_spec
  have hs1 := effectSorted_of_rel hz1
  have hs2 := effectSorted_of_rel hz2
  have hsorted := embedState_sorted hvals
  have hsrt := embedState_inTypeSort hvals
  have hlen : vals.length = (stateTys v (shapes v)).length := (forall2_length hsorted).symm
  let base := vals ++ [z1, z2]
  have hbl : base.length = commuteVar v + 2 := by simp [base, commuteVar, stateWidth, hlen]
  let pad (w : Nat) : List Val := List.replicate (w - (commuteVar v + 2)) (.int 0)
  let Mw (w : Nat) (ws : Nat → Nat) := coverModel L ((base ++ pad w) ++ witVals ws)
  have hv1 : (coverModel L base).vars (commuteVar v) = z1 :=
    coverModel_vars (by rw [commuteVar, stateWidth, ← hlen, List.getElem?_append_right (Nat.le_refl _)]; simp)
  have hv2 : (coverModel L base).vars (commuteVar v + 1) = z2 :=
    coverModel_vars (by rw [commuteVar, stateWidth, ← hlen, List.getElem?_append_right (by omega)]; simp)
  have hbase : ∀ w ws n, n < base.length → (Mw w ws).vars n = (coverModel L base).vars n := fun w ws n h => by
    rw [coverModel_prefix _ (by simp; omega), coverModel_prefix _ h]
  have hints : ∀ w ws n, commuteVar v + 2 ≤ n → n < (commuteQTys v w).length → ∃ i : Int, (Mw w ws).vars n = .int i := by
    intro w ws n hn hl
    have hql : (commuteQTys v w).length = commuteVar v + 2 + (w + 6 - (commuteVar v + 2)) := by
      simp [commuteQTys, commuteTys, commuteVar, stateWidth]; omega
    have hlt : n - base.length < (pad w ++ witVals ws).length := by simp [pad, witVals]; omega
    have hget : ((base ++ pad w) ++ witVals ws)[n]? = some (pad w ++ witVals ws)[n - base.length] := by
      rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_eq_getElem hlt]
    have hall : ∀ x ∈ pad w ++ witVals ws, ∃ i : Int, x = .int i := by
      intro x hx
      simp only [pad, witVals, List.mem_append, List.mem_replicate, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨-, rfl⟩ | ⟨i, -, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨i, hi⟩ := hall _ (List.getElem_mem hlt)
    exact ⟨i, by rw [coverModel_vars hget, hi]⟩
  have hfam : ∀ w, commuteVar v + 2 ≤ w → WitFamily w (Mw w) := fun w hw => by
    have hpl : (base ++ pad w).length = w := by simp [pad]; omega
    refine ⟨fun _ => rfl, fun ws n h => ?_, fun ws i hi => ?_⟩
    · rw [coverModel_prefix _ (lt_of_lt_of_eq h hpl.symm), coverModel_prefix _ (lt_of_lt_of_eq h hpl.symm)]
    · exact coverModel_vars (by rw [List.getElem?_append_right (by rw [hpl]; omega), hpl]; simp [witVals, hi])
  have hpl : (commuteTys v).length = (stateTys v (shapes v)).length + 2 := by simp [commuteTys]
  have hint : ∀ w n (h : n < (commuteQTys v w).length), commuteVar v + 2 ≤ n → (commuteQTys v w)[n] = .int :=
      fun w n h hn => by
    simp only [commuteQTys]
    rw [List.getElem_append_right (by simp [hpl, commuteVar, stateWidth] at hn ⊢; omega)]
    exact List.getElem_replicate ..
  have hpair : ∀ w n (h : n < (commuteQTys v w).length) (h' : n < (commuteTys v).length),
      (commuteQTys v w)[n] = (commuteTys v)[n] := fun _ n _ h' => List.getElem_append_left h'
  have hvar : ∀ n t, (commuteTys v)[n]? = some t → ∀ dts σ, L.datatypes? = some dts → L.sort? t = some σ →
      Val.InSort dts σ ((coverModel L base).vars n) := fun n t ht dts σ hD hs => by
    by_cases hlt : n < (stateTys v (shapes v)).length
    · have hget : (stateTys v (shapes v))[n]? = some t := by
        rw [← ht]; simp only [commuteTys]; rw [List.getElem?_append_left hlt]
      obtain ⟨w, hw, hsw⟩ := forall2_getElem? hsrt hget
      rw [coverModel_vars (by rw [List.getElem?_append_left (hlen ▸ hlt), hw])]
      exact hsw (stateTys_data v t (List.mem_of_getElem? hget)) dts σ hD hs
    · have hn : n < (commuteTys v).length := (List.getElem?_eq_some_iff.1 ht).1
      have ht' : t = .dsl .effect [v.event] := by
        simp only [commuteTys] at ht
        rw [List.getElem?_append_right (by omega)] at ht
        have : n - (stateTys v (shapes v)).length < 2 := by omega
        rcases Nat.lt_succ_iff_lt_or_eq.1 this with h | h
        · simpa [show n - (stateTys v (shapes v)).length = 0 by omega] using ht.symm
        · simpa [h] using ht.symm
      subst ht'
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show n < (stateTys v (shapes v)).length + 2 by omega) with h | h
      · have hn : n = commuteVar v := by unfold commuteVar stateWidth; omega
        rw [hn, hv1]; exact hi1 dts σ hD hs
      · have hn : n = commuteVar v + 1 := by unfold commuteVar stateWidth; omega
        rw [hn, hv2]; exact hi2 dts σ hD hs
  have hsortedVar : ∀ n (h : n < (commuteTys v).length), VarSorted L (commuteTys v)[n] ((coverModel L base).vars n) :=
    fun n hn => by
      by_cases hlt : n < (stateTys v (shapes v)).length
      · have hget : (commuteTys v)[n] = (stateTys v (shapes v))[n] := List.getElem_append_left hlt
        obtain ⟨w, hw, hsw⟩ := forall2_getElem? hsorted (List.getElem?_eq_getElem hlt)
        rw [hget, coverModel_vars (by rw [List.getElem?_append_left (hlen ▸ hlt), hw])]
        exact varSorted_of_sorted hsw
      · have hget : (commuteTys v)[n] = .dsl .effect [v.event] := by
          simp only [commuteTys]
          rw [List.getElem_append_right (by omega)]
          have : n - (stateTys v (shapes v)).length < 2 := by omega
          rcases Nat.lt_succ_iff_lt_or_eq.1 this with h | h
          · simp [show n - (stateTys v (shapes v)).length = 0 by omega]
          · simp [h]
        rw [hget]
        simp only [VarSorted]
        rcases Nat.lt_succ_iff_lt_or_eq.1 (show n < (stateTys v (shapes v)).length + 2 by omega) with h | h
        · have hn : n = commuteVar v := by unfold commuteVar stateWidth; omega
          rw [hn, hv1]; exact hs1
        · have hn : n = commuteVar v + 1 := by unfold commuteVar stateWidth; omega
          rw [hn, hv2]; exact hs2
  have hst : ∀ w ws j (hj : j < vals.length), (Mw w ws).vars (0 + j) = vals[j] := fun w ws j hj => by
    rw [Nat.zero_add, hbase w ws j (by simp [base]; omega)]
    exact coverModel_vars (by rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj])
  refine ⟨coverModel L base, Mw, hfam, fun w ws n h => hbase w ws n (hbl ▸ h), fun w ws n hn => ?_, fun w ws => ?_,
    fun w ws => decode_embedState 0 T s pv hpv (fun sm h => (hkeys sm h).2.1) vals hvals (hst w ws),
    by rw [hv1]; exact hz1, by rw [hv2]; exact hz2⟩
  · by_cases hlt : n < commuteVar v + 2
    · have h' : n < (commuteTys v).length := by simp [hpl, commuteVar, stateWidth] at hlt ⊢; omega
      rw [hpair w n hn h', hbase w ws n (hbl ▸ hlt)]
      exact hsortedVar n h'
    · rw [hint w n hn (by omega)]
      obtain ⟨i, hi⟩ := hints w ws n (by omega) hn
      rw [hi]
      exact varSorted_of_sorted ⟨_, rfl⟩
  · refine layoutSorted_of (fun _ h => selectorSorted_coverModel L _ h) fun n t ht dts σ hD hs => ?_
    have hn : n < (commuteQTys v w).length := (List.getElem?_eq_some_iff.1 ht).1
    by_cases hlt : n < commuteVar v + 2
    · have h' : n < (commuteTys v).length := by simp [hpl, commuteVar, stateWidth] at hlt ⊢; omega
      rw [hbase w ws n (hbl ▸ hlt)]
      refine hvar n t ?_ dts σ hD hs
      rw [← ht, List.getElem?_eq_getElem h', List.getElem?_eq_getElem hn, hpair w n hn h']
    · have ht' : t = .int := by
        rw [List.getElem?_eq_getElem hn, hint w n hn (by omega)] at ht
        exact (Option.some.inj ht).symm
      subst ht'
      obtain ⟨i, hi⟩ := hints w ws n (by omega) hn
      rw [hi]
      simp only [Layout.sort?, Option.some.injEq] at hs
      subst hs
      trivial

/-- What the commute lines say of a state, whichever verdict each reads: any two waiting own effects commute from every
step in progress whose state fits the slots, whose names are below its counter, whose pending requests and waiting
effects are the program's, and whose two effects some value codes, some input kind's step can have waiting together
(`coQueued`) and have inputs their sites send (`sendPat`), where every line reading within the bounds has the two
orders fit the slots. -/
theorem commutes_at {P : List AnySite} (chk : Checked P T v) (hv : v.Equivariant)
    (hL : SortedLayout L) (senv : ServiceEnv L v (shapes v)) {coded : StateCoded L v}
    {a0 : Step.Acc v} {x1 x2 : OwnEffectV v.event}
    (hall : ∀ p ∈ L.commutePlaces v.event, CommuteOk L T P v senv coded (CommuteFits L.count T a0 x1 x2) p)
    (hkeys : Step.KeysOk T a0.state) (hW : Within L (shapes v) a0.state)
    (hsupp : Step.StateBelowCounter a0.state) (hqk : Step.QueueOk P a0)
    (hsa : Step.BelowCounter a0) (hb1 : Below (fun P x => OwnEffectV.Rel P x x) a0.state.fresh x1)
    (hb2 : Below (fun P x => OwnEffectV.Rel P x x) a0.state.fresh x2) (he1 : ∃ z, RelV L (.dsl .effect [v.event]) (EffectV.own x1) z)
    (he2 : ∃ z, RelV L (.dsl .effect [v.event]) (EffectV.own x2) z)
    (hreach1 : x1.Reach P) (hreach2 : x2.Reach P)
    (hco : coQueued P (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)) x1.site x2.site = true)
    (hp1 : x1.Fits (sendPat P (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)) x1.site))
    (hp2 : x2.Fits (sendPat P (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)) x2.site)) :
    Step.Commutes T a0 x1 x2 := by
  obtain ⟨M0, Mw, hfam, hbase, hM, hsel, hS, hx1, hx2⟩ := commute_model hL hkeys hW he1 he2
  obtain ⟨p, hp, ht1, ht2⟩ := commute_kinds senv hx1 hx2
  obtain ⟨_, -, h1⟩ := own_key hx1 ht1 rfl
  obtain ⟨_, -, h2⟩ := own_key hx2 ht2 rfl
  rcases hall p hp with hline | hnone
  · exact commute_sound chk hv hL senv hline (not_alone senv h1 h2 hco) hfam hbase hM hsel hS hsupp hW.2 hqk hsa hb1 hb2
      hx1 hx2 hreach1 hreach2 ht1 ht2 hp1 hp2
  · simp [Layout.commuteAsk, not_alone senv h1 h2 hco] at hnone

end

end Tazuna.Smt
