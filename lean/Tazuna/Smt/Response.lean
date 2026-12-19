import Tazuna.Smt.Finish

namespace Tazuna.Smt

open Tazuna.Ir

variable {T : Ir.TypeTable}

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)}

/-- The `j`th slot of a table's value. -/
theorem sel_slotsVal (d dt : Nat) {sv : List (Bool × List Val)} {j : Nat} (hj : j < sv.length) :
    M.sel d 0 j (slotsVal d dt sv) = .ctor dt 0 (.bool sv[j].1 :: sv[j].2) := by
  rw [slotsVal, SolverModel.sel_self _ (by simpa using hj)]
  simp

theorem relAlts_pending {e : Ty} {d : Nat} (id : Nat) : (shs : List (PendingShape T e)) → (k0 : Nat) →
    (x : Ty.alts T (pendingAlts k0 shs)) → (w : Val) → RelAlts L d k0 (pendingAlts k0 shs) x w →
    ∃ j sh fx vals, shs[j]? = some sh ∧ w = .ctor d (k0 + j) vals ∧ RelVs L sh.fields fx vals ∧
      pendingOf shs id x = sh.pending id fx
  | sh :: _, k0, .inl fx, _, ⟨vals, hw, h⟩ => ⟨0, sh, fx, vals, rfl, by simpa using hw, h, rfl⟩
  | _ :: shs, k0, .inr y, w, h => by
    obtain ⟨j, sh, fx, vals, hj, hw, h, hp⟩ := relAlts_pending id shs (k0 + 1) y w h
    exact ⟨j + 1, sh, fx, vals, by simpa using hj, by rw [hw]; congr 1; omega, h, hp⟩

theorem find?_perm_ids {e : Ty} {l l' : List (Step.Pending T e)} (h : l.Perm l') (hnd : (l.map (·.id)).Nodup)
    (to : Nat) : l'.find? (·.id == to) = l.find? (·.id == to) := by
  cases hf : l.find? (·.id == to) with
  | none => exact List.find?_eq_none.2 fun x hx => List.find?_eq_none.1 hf x (h.mem_iff.2 hx)
  | some a =>
    have ha := List.mem_of_find?_eq_some hf
    have hpa := List.find?_some hf
    cases hf' : l'.find? (·.id == to) with
    | none => exact absurd hpa (List.find?_eq_none.1 hf' a (h.mem_iff.1 ha))
    | some b =>
      have hb := h.mem_iff.2 (List.mem_of_find?_eq_some hf')
      have hpb := List.find?_some hf'
      simp only [beq_iff_eq] at hpa hpb
      exact congrArg some (nodup_map_inj hnd hb ha (hpb.trans hpa.symm))

theorem find_pending {v : ServiceV T} (lf : LayoutFacts v) :
    (tbl : List (Nat × (pendingEntry T).den lf.table)) →
    tbl.Pairwise (fun a b => (a.1 == b.1) = false ∧ (b.1 == a.1) = false) → (a : Nat × _) → a ∈ tbl →
    (tbl.map fun x => pendingOf lf.shapes x.1 (lf.entry x.2)).find? (·.id == a.1) = some (pendingOf lf.shapes a.1 (lf.entry a.2))
  | [], _, _, h => by simp at h
  | b :: tbl, hu, a, ha => by
    rw [List.pairwise_cons] at hu
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [pendingOf_id]
    · have hne : (b.1 == a.1) = false := (hu.1 a ha).1
      rw [List.map_cons, List.find?_cons, pendingOf_id, hne]
      exact find_pending lf tbl hu.2 a ha

theorem down_tuple (t : Ty) (ts : List Ty) (h : (Ty.tuple (t :: ts)).isStructureFree T = true) (ht : t.isStructureFree T = true)
    (hts : (Ty.tuple ts).isStructureFree T = true) (x : Ty.dens T (t :: ts)) :
    Ty.down (.tuple (t :: ts)) h x = (Ty.down t ht x.1, Ty.down (.tuple ts) hts x.2) := by
  have hu := Ty.up_tuple (T := T) t ts h ht hts (Ty.down (.tuple (t :: ts)) h x)
  erw [Ty.up_down] at hu
  have e1 : x.1 = Ty.up t ht (Ty.down (.tuple (t :: ts)) h x).1 := congrArg Prod.fst hu
  have e2 : x.2 = Ty.up (.tuple ts) hts (Ty.down (.tuple (t :: ts)) h x).2 := congrArg Prod.snd hu
  rw [e1, e2]; erw [Ty.down_up, Ty.down_up]; rfl

end

/-- Whether the slot `i` of the pending table `w` holds the request `to` names, of the shape `k` (`dP` the entries'
datatype): the case a response's step asks about. -/
def pendingHit (M : SolverModel) (d dt dP k i : Nat) (w to : Val) : Bool :=
  (pendingSlotV M d dt i w).1.toBool && ((pendingSlotV M d dt i w).2.1 == to && (pendingSlotV M d dt i w).2.2.is dP k)

section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T}

/-- A request's `ensures` at the entry's captured environment and payload and the response `vc`: whether it holds,
and the condition its run fits the bounds under. A request without one holds. -/
def ensuresTerm {e : Ty} (sh : PendingShape T e) (hi : sh.payload.termCoded = true)
    (ed : Option ((Γ : List Ty) × SiteDef T L Γ [sh.payload, responseTy sh.result sh.rejection] .bool))
    (E : Found L (.tuple sh.ensuresΓ)) (de k : Nat) (entry : Tm (.dt de))
    (vc : Code L (responseTy sh.result sh.rejection)) : B (Tm .bool × Tm .bool) :=
  match ed with
  | none => do let t ← tt; pure (t, t)
  | some ⟨Γ, d⟩ => do
    let σe ← tupleCodes E.d Γ d.hΓ d.hF (← B.sel de k 2 entry) 0
    let ic := Code.ofSorted sh.payload (← B.sel de k 1 entry) hi
    let o ← d.call σe (ic, vc, ())
    pure (o.1, ← B.andT o.2.1 o.2.2)

end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem filter_pendingList {v : ServiceV T} (lf : LayoutFacts v) (to : Nat)
    (xs : List (Nat × (pendingEntry T).den lf.table)) :
    (xs.filter fun e => !((to == e.1) || (e.1 == to))).map (fun x => pendingOf lf.shapes x.1 (lf.entry x.2)) =
      (xs.map fun x => pendingOf lf.shapes x.1 (lf.entry x.2)).filter (·.id != to) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro e _
  simp only [Function.comp, pendingOf_id, bne]
  by_cases h : e.1 = to
  · simp [h]
  · simp [h, Ne.symm h]

end

section
variable {v : ServiceV T}

def ensuresFits (S : Ty → Nat) {i a : Ty} : Option (Fun T (Ty.fn [i, a] .bool)) → i.den0 T → a.den0 T → Prop
  | none, _, _ => True
  | some f, x, y => (f.fits S).1 ∧ f.appFits S (x, y, ())

end

section
variable {L : Layout}
open TermTable

/-- A request's `ensures` at an entry holding the payload and the captured environment: the condition is exact for
the check fitting, and where it holds the term is whether the check holds. -/
theorem ensuresTerm_made {e : Ty} (sh : PendingShape T e) (hi : sh.payload.termCoded = true)
    {ed : Option ((Γ : List Ty) × SiteDef T L Γ [sh.payload, responseTy sh.result sh.rejection] .bool)}
    {X0 : TermTable} (hed : EnsuresOk X0 sh.toExternalShape ed) (E : Found L (.tuple sh.ensuresΓ)) (de k : Nat)
    {entry : Tm (.dt de)} {vc : Code L (responseTy sh.result sh.rejection)} {st : Interning} (h0 : X0.Le st.tab)
    (hent : entry.Valid st.tab) (hvc : Code.Valid st.tab _ vc) (hd1 : sh.payload.isStructureFree T = true)
    (hd2 : (Ty.tuple sh.ensuresΓ).isStructureFree T = true)
    (hans : (responseTy sh.result sh.rejection).isStructureFree T = true) :
    Made st (ensuresTerm L sh hi ed E de k entry vc st) fun X r => r.1.Valid X ∧ r.2.Valid X ∧
      ∀ M (x : sh.payload.den0 T) (env : (Ty.tuple sh.ensuresΓ).den0 T)
        (a : (responseTy sh.result sh.rejection).den0 T) (v0 v1 v2 v3 : Val),
        X.den M entry.id = .ctor de k [v0, v1, v2, v3] →
        RelV (T := T) L sh.payload (Ty.up _ hd1 x) v1 → RelV (T := T) L (.tuple sh.ensuresΓ) (Ty.up _ hd2 env) v2 →
        Smt.Rel (T := T) M L st.tab _ (Ty.up _ hans a) vc →
        (X.Holds M r.2 ↔ ensuresFits L.count (sh.ensures.fn env).get? x a) ∧
        (X.Holds M r.2 → (X.den M r.1.id).toBool = ensuresHolds (sh.ensures.fn env).get? x a) := by
  obtain ⟨⟨_, _, si, so, sj, ens, _, _, _⟩, _, _, _⟩ := sh
  cases ens with
  | command =>
    rcases hed with ⟨-, rfl⟩ | ⟨_, _, _, h, -⟩
    · simp only [ensuresTerm]
      refine Made.bind' tt_made fun t st1 h1 ht => Made.pure' fun X hX => ?_
      have htX := ht X hX
      refine ⟨htX.1, htX.1, fun M x env a _ _ _ _ _ _ _ _ => ⟨iff_of_true ?_ trivial, fun _ => ?_⟩⟩
      · simp [Holds, htX.2 M]
      · simp [htX.2 M, ensuresHolds, Ensures.fn, Ensures.get?]
    · simp [Ensures.get?] at h
  | query es =>
    rcases hed with ⟨h, -⟩ | ⟨Γ, es', dΓ, h, rfl, hd⟩
    · simp [Ensures.get?] at h
    obtain ⟨Γ', es⟩ := es
    simp only [Ensures.get?, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain rfl := eq_of_heq h
    simp only [ensuresTerm]
    refine Made.bind' (B.sel_made (s := .dt E.d) (k := k) (j := 2) hent) fun b2 st1 h1 hb2 => ?_
    refine Made.bind' (tupleCodes_made Γ' es.hΓ es.hF 0 (hb2 _ (Le.refl _)).1) fun σe st2 h2 hσ => ?_
    refine Made.bind' (B.sel_made (s := L.sort si) (k := k) (j := 1) (hent.le (by le_chain))) fun b1 st3 h3 hb1 => ?_
    have hb13 := hb1 _ (Le.refl _)
    refine Made.bind' (SiteDef.call_exact hd (by le_chain) (hσ _ h3).1 (cs := (Code.ofSorted si b1 hi, vc, ()))
      ⟨Code.Valid.ofSorted hi hb13.1, hvc.le (by le_chain), trivial⟩) fun o st4 h4 ho => ?_
    have ho4 := ho _ (Le.refl _)
    refine Made.bind' (B.andT_holds ho4.2.1 ho4.2.2.1) fun c st5 h5 hc => Made.pure' fun X hX => ?_
    have hoX := ho X (h5.trans hX)
    refine ⟨hoX.1 _ rfl, (hc X hX).1, fun M x env a v0 v1 v2 v3 hen hx henv ha => ?_⟩
    have l3X : st3.tab.Le X := by le_chain
    have hen3 : st3.tab.den M entry.id = .ctor de k [v0, v1, v2, v3] := by
      rw [← den_le l3X M (hent.le (by le_chain)).1]; exact hen
    obtain ⟨dn, nn, vals, hfe, hv2e, hrel2⟩ := (RelWith_tuple L).1 henv
    obtain rfl := find_det hfe E.h
    have hσe : Rels M L st3.tab Γ' (Ty.up _ es.hΓ env) σe := (hσ st3.tab h3).2 M [] vals _
      (by rw [(hb2 st3.tab (h2.trans h3)).2 M, hen3, SolverModel.sel_self _ (by simp)]; simpa using hv2e) rfl hrel2
    have hic : Smt.Rel (T := T) M L st3.tab si (Ty.up _ hd1 x) (Code.ofSorted si b1 hi) :=
      (rel_ofSorted _).2 ⟨hb13.1, by rw [hb13.2 M, hen3, SolverModel.sel_self _ (by simp)]; exact hx⟩
    have hte2 : (Ty.tuple [si, responseTy so none]).isStructureFree T = true := by simp [hd1, hans]
    have hargs := rels2 hd1 hans hte2 hic (ha.le (by le_chain))
    have E := hoX.2.2.2 M env hσe _ hargs
    have hcX := (hc X hX).2 M
    refine ⟨?_, fun hc3 => ?_⟩
    · rw [hcX]
      simp only [Ensures.fn, Ensures.get?, ensuresFits]
      exact ⟨fun ⟨a, b⟩ => ⟨E.1.1 a, (E.2.1 a).1 b⟩, fun ⟨a, b⟩ => ⟨E.1.2 a, (E.2.1 (E.1.2 a)).2 b⟩⟩
    · rw [hcX] at hc3
      have hrs := E.2.2 hc3.1 hc3.2
      have e0 : (es.fn env).eval = Ty.up _ (es.fn env).ht (es.fn env).fn := by unfold Fun.fn; rw [Ty.up_down]
      erw [e0, Ty.up_fn _ Ty.bool _ hte2 rfl] at hrs
      exact congrArg Val.toBool ((rel_bool _ _).1 hrs).2

end

structure ResponseOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) where
  hit : Tm .bool
  holds : Tm .bool
  finish : FinishOut L v lf

section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T}

def encodeResponseWith {v : ServiceV T} (P : List (AnySite T)) (lf : LayoutFacts v) (k : Nat) (sh : PendingShape T v.event)
    (hm : sh ∈ lf.shapes) (hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true) (rd : ResponseDefs L sh)
    (senv : ServiceEnv L P v lf) (events : EventsFn L v lf) (finish : FinishFn L v lf) (j : Fin senv.nT) (S : SymState L v)
    (to : Tm .int) (value : Tm (L.sort (responseTy sh.result sh.rejection))) : B (Encoded (ResponseOut L v lf)) := do
  let PE : Found L (pendingEntry T) := ⟨senv.dP, senv.nP, senv.hPE⟩
  let de := PE.d
  let PS ← slotsOf (L.dtOf (pendingTable T)) senv.dtT senv.nT [L.sort (.dsl .fresh []), L.sort (pendingEntry T)] S.pending
  let sl ← pendingSlotAt L T (L.dtOf (pendingTable T)) senv.dtT j S.pending
  let entry := PE.view sl.entry
  let hit ← B.and sl.flag (← B.and (← B.eq sl.id to) (← B.is de k entry))
  let σa ← tupleCodes (senv.responseΓs sh hm).d sh.responseΓ sh.onResponse.hΓ sh.onResponse.hF (← B.sel de k 3 entry) 0
  let vc := Code.ofSorted (responseTy sh.result sh.rejection) value (responseTy_termCoded hsh.2 _)
  let (evs, c1, c2) ← encodeOnResponse L senv.events rd.onResponse σa vc
  let (holds, c3) ← ensuresTerm L sh hsh.1 rd.ensures (senv.ensuresΓs sh hm) de k entry vc
  let (o, c4) ← events S.now evs S.data S.machines S.nextId (← B.int 0)
  let kept ← filterSlots PS (← keepQs (fun a b => B.eq a b) to PS)
  let ⟨fo, cf⟩ ← finish S.now S.fresh (← slotsTerm (L.dtOf (pendingTable T)) senv.dtT kept) o
  let t ← tt
  pure ⟨⟨hit, holds, fo⟩,
    ← B.ite hit (← B.andT c1 (← B.andT c2 (← B.andT c3 (← B.ite holds (← B.andT c4 cf) t)))) t⟩

def encodeResponse {v : ServiceV T} (P : List (AnySite T)) (live : Option (List SiteId)) (lf : LayoutFacts v) (k : Nat) (sh : PendingShape T v.event)
    (hm : sh ∈ lf.shapes) (hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true) (rd : ResponseDefs L sh)
    (senv : ServiceEnv L P v lf) (j : Fin senv.nT) (fin : ServiceCode L v) (S : SymState L v) (to : Tm .int)
    (value : Tm (L.sort (responseTy sh.result sh.rejection))) : B (Encoded (ResponseOut L v lf)) :=
  encodeResponseWith L P lf k sh hm hsh rd senv (encodeEvents L v lf senv fin.apply)
    (encodeFinish L P live v lf senv fin.apply fin.invariants) j S to value

end

section
variable {v : ServiceV T}

def responseFits {v : ServiceV T} [Runnable v] (S : Ty → Nat) (w : Written) (s : State v)
    (p : Step.Pending T v.event) (to : Nat) (a : (t : Ty) × t.den0 T) : Prop :=
  match Ty.same a.1 (responseTy p.request.result p.request.rejection) with
  | none => True
  | some ⟨h⟩ =>
    let evs := p.request.onResponse.fn (h ▸ a.2, ())
    (p.request.onResponse.fits S).1 ∧ p.request.onResponse.appFits S (h ▸ a.2, ()) ∧
      ensuresFits S p.request.ensures.get? p.request.value (h ▸ a.2) ∧
      (p.request.holds (h ▸ a.2) = true →
        eventsFit S (s.filterPending (·.id != to)) evs ∧
          finishFits S w (Step.applyEvents { state := s.filterPending (·.id != to) } evs))

end

def ResponseOut.Valid {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (X : TermTable) (o : ResponseOut L v lf) :
    Prop :=
  o.hit.Valid X ∧ o.holds.Valid X ∧ o.finish.Valid X

def ResponseOut.Rel (X : TermTable) (M : SolverModel) (L : Layout) {v : ServiceV T} (lf : LayoutFacts v)
    (s : State v) (to : Nat) (o : ResponseOut L v lf) (r : Stepped v) : Prop :=
  if (X.den M o.holds.id).toBool then Finished X M L lf o.finish s { state := s.filterPending (·.id != to) } r
  else r = ⟨s, .halted (.notEnabled .responseBreaks), [], []⟩

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}
open TermTable

theorem holds_guarded {X : TermTable} {M : SolverModel} {c h a : Tm .bool} {B C : Prop}
    (hc : X.Holds M c ↔ (X.Holds M h → X.Holds M a)) (H : X.Holds M h → (X.Holds M a ↔ B) ∧ (X.Holds M a → C)) :
    (X.Holds M c ↔ (X.Holds M h → B)) ∧ (X.Holds M c → X.Holds M h → C) :=
  ⟨hc.trans ⟨fun g hh => (H hh).1.1 (g hh), fun g hh => (H hh).1.2 (g hh)⟩, fun g hh => (H hh).2 (hc.1 g hh)⟩

/-- A response step: where the slot holds the request the response names, the condition is exact for the step
fitting, and where it holds the terms read off are the step's (`ResponseOut.Rel`) and an accepted response's queue is
coded. -/
theorem encodeResponse_made [Runnable v] (chk : Checked P v) {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) (hshp : ShapesHold lf.shapes v.declared) (senv : ServiceEnv L P v lf)
    {k : Nat} {sh : PendingShape T v.event} (hk : lf.shapes[k]? = some sh) {hm : sh ∈ lf.shapes}
    {hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true} {rd : ResponseDefs L sh} (hrd : rd.Ok senv.tab)
    (j : Fin senv.nT) {fin : ServiceCode L v} (hfin : fin.Ok senv.tab) {live : Option (List SiteId)}
    (J : Step.Acc v → Prop) (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b')
    (hans : (responseTy sh.result sh.rejection).isStructureFree T = true)
    {S : SymState L v} {toT : Tm .int} {valT : Tm (L.sort (responseTy sh.result sh.rejection))} {st : Interning}
    (hs0 : senv.tab.Le st.tab) (hS : S.Valid st.tab) (htov : toT.Valid st.tab) (hvv : valT.Valid st.tab) :
    Made st (encodeResponse L P live lf k sh hm hsh rd senv j fin S toT valT st) fun X e =>
      e.out.Valid X ∧ e.cond.Valid X ∧
      (∀ M, X.den M e.out.hit.id =
        .bool (pendingHit M (L.dtOf (pendingTable T)) senv.dtT senv.dP k j (X.den M S.pending.id) (X.den M toT.id))) ∧
      ∀ M, (v.apply.toClosure.fits L.count).1 → RuleV.fits L.count v.invariants → SitesFit L P v →
      ∀ (s : State v), Step.PendingInv P s → StateRel X M L lf S s → ∀ (to : Nat)
        (value : (responseTy sh.result sh.rejection).den0 T), X.den M toT.id = .int (Int.ofNat to) →
        RelV (T := T) L _ (Ty.up _ hans value) (X.den M valT.id) →
        (∀ env : (Ty.tuple sh.responseΓ).den0 T,
          J (Step.applyEvents { state := s.filterPending (·.id != to) } ((sh.onResponse.fn env).fn (value, ())))) →
        (X.Holds M e.cond ↔ (X.Holds M e.out.hit →
          ∀ p, s.pending.find? (·.id == to) = some p → responseFits L.count L.written s p to ⟨_, value⟩)) ∧
        (X.Holds M e.cond → X.Holds M e.out.hit → e.out.Rel X M L lf s to (step v s (.response to ⟨_, value⟩)) ∧
          ∀ p, s.pending.find? (·.id == to) = some p →
            ∀ h : responseTy sh.result sh.rejection = responseTy p.request.result p.request.rejection,
            p.request.holds (h ▸ value) = true →
            QueueCoded L (Step.applyEvents { state := s.filterPending (·.id != to) }
              (p.request.onResponse.fn (h ▸ value, ())))) := by
  have hev0 : v.event.isStructureFree T = true := by
    have := sh.onResponse.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.2
  have hStructureFree := sh.hfields
  simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Ty.isStructureFrees_nil, Bool.and_eq_true,
    Bool.and_true] at hStructureFree
  obtain ⟨hd1, hd2, hd3⟩ := hStructureFree
  replace hd2 : (Ty.tuple sh.ensuresΓ).isStructureFree T = true := by rw [Ty.isStructureFree_tuple]; exact hd2
  replace hd3 : (Ty.tuple sh.responseΓ).isStructureFree T = true := by rw [Ty.isStructureFree_tuple]; exact hd3
  simp only [encodeResponse, encodeResponseWith]
  have hpv := hS.2.2.2.2.1
  refine Made.bind' (slotsOf_made (ss := [L.sort (.dsl .fresh []), L.sort (pendingEntry T)])
    (d := L.dtOf (pendingTable T)) (dt := senv.dtT) (n := senv.nT) hpv) fun PS st1 h1 hPS => ?_
  have hPS1 := hPS _ (Le.refl _)
  refine Made.bind' (Made.and (pendingSlotAt_made L T (hpv.le h1) j) (pendingSlotAt_den L T (hpv.le h1) j))
    fun sl st2 h2 hslb => ?_
  have hsl := fun X h => (hslb X h).1
  have hsl2 := hsl _ (Le.refl _)
  have hev : (Found.view ⟨senv.dP, senv.nP, senv.hPE⟩ sl.entry).Valid st2.tab := found_view_valid _ hsl2.1.2.2.1
  refine Made.bind' (B.eq_made hsl2.1.2.1 (htov.le (by le_chain))) fun eqT st3 h3 heq => ?_
  refine Made.bind' (B.is_made (k := k) (hev.le h3)) fun isT st4 h4 his => ?_
  refine Made.bind' (B.and_made ((heq _ h4).1) ((his _ (Le.refl _)).1)) fun a1 st5 h5 ha1 => ?_
  refine Made.bind' (B.and_made (hsl2.1.1.le (by le_chain)) (ha1 _ (Le.refl _)).1) fun hit st6 h6 hhit => ?_
  refine Made.bind' (B.sel_made (s := .dt (senv.responseΓs sh hm).d) (k := k) (j := 3) (hev.le (by le_chain)))
    fun b3 st7 h7 hb3 => ?_
  refine Made.bind' (tupleCodes_made sh.responseΓ sh.onResponse.hΓ sh.onResponse.hF 0 (hb3 _ (Le.refl _)).1)
    fun σa st8 h8 hσa => ?_
  have hvc8 : Code.Valid st8.tab _ (Code.ofSorted (L := L) (responseTy sh.result sh.rejection) valT
      (responseTy_termCoded hsh.2 _)) := Code.Valid.ofSorted _ (hvv.le (by le_chain))
  refine Made.bind' (encodeOnResponse_made senv.events sh.onResponse hrd.1 hev0 hans (X0 := senv.tab) (by le_chain)
    (hσa _ (Le.refl _)).1 hvc8) fun oe st9 h9 hoe => ?_
  obtain ⟨evs, c1, c2⟩ := oe
  have hoe9 := hoe _ (Le.refl _)
  refine Made.bind' (ensuresTerm_made sh hsh.1 hrd.2 (senv.ensuresΓs sh hm) senv.dP k (by le_chain)
    (hev.le (by le_chain)) (hvc8.le h9) hd1 hd2 hans) fun en st10 h10 hen => ?_
  obtain ⟨holds, c3⟩ := en
  have hen10 := hen _ (Le.refl _)
  refine Made.bind' (B.int_made 0) fun q st11 h11 hq => ?_
  have hS11 := hS.le (by le_chain : st.tab.Le st11.tab)
  have hevs11 : SlotsValid st11.tab evs := hoe9.1.le (by le_chain)
  have hxs11 := hS11.2.2.2.2.2
  refine Made.bind' (Made.and (encodeEvents_made chk hshs hshp senv hfin.1 evs (by le_chain) (by le_chain) hevs11
    hS11.2.1 hS11.1 hxs11 hS11.2.2.2.1 (hq _ (Le.refl _)).1) (loop_acc chk hshs hshp senv hfin.1 evs (by le_chain)
    (by le_chain) hevs11 hS11.2.1 hS11.1 hxs11 hS11.2.2.2.1 (hq _ (Le.refl _)).1)) fun eo st12 h12 heo => ?_
  obtain ⟨o, c4⟩ := eo
  have heo12 := (heo _ (Le.refl _)).1
  have hPS12 : SlotsValid st12.tab PS := hPS1.1.le (by le_chain)
  refine Made.bind' (Made.forall_models fun M => keepQs_made (T := lf.table) (M := M) (X0 := senv.tab) (k := .dsl .fresh [])
    (w := pendingEntry T) (eqOk_eq (by simp)) (by le_chain) (htov.le (by le_chain)) hPS12) fun qs st13 h13 hqs => ?_
  have hqs13 := (hqs _ (Le.refl _) SolverModel.arbitrary).1
  refine Made.bind' (Made.forall (filterSlots_made (E := ETab (T := lf.table) L (.dsl .fresh []) (pendingEntry T))
    (P := fun _ => true) (hPS12.le h13) hqs13) fun key : (Ty.dsl .fresh []).den lf.table =>
    filterSlots_made (E := ETab (T := lf.table) L (.dsl .fresh []) (pendingEntry T))
      (P := fun e => !((Ty.dsl .fresh []).deq lf.table key e.1 || (Ty.dsl .fresh []).deq lf.table e.1 key))
      (hPS12.le h13) hqs13) fun kept st14 h14 hkept => ?_
  refine Made.bind' (slotsTerm_made (d := L.dtOf (pendingTable T)) (dt := senv.dtT) (hkept _ (Le.refl _)).1.1)
    fun pT st15 h15 hpT => ?_
  refine Made.bind' (encodeFinish_made chk hshs hshp senv hfin.1 hfin.2.1 J hJl hJr (by le_chain)
    (by le_chain) (hS.2.1.le (by le_chain)) (hS.2.2.1.le (by le_chain)) (hpT _ (Le.refl _)).1
    (heo12.2.1.le (by le_chain))) fun fr st16 h16 hfr => ?_
  obtain ⟨fo, cf⟩ := fr
  have hfr16 := hfr _ (Le.refl _)
  refine Made.bind' tt_made fun t st17 h17 ht => ?_
  have ht17 := (ht _ (Le.refl _)).1
  refine Made.bind' (B.andT_holds (heo12.2.2.1.le (by le_chain)) (hfr16.2.1.le h17)) fun a4 st18 h18 ha4 => ?_
  refine Made.bind' (B.ite_made (hen10.1.le (by le_chain)) (ha4 _ (Le.refl _)).1 (ht17.le h18))
    fun i1 st19 h19 hi1 => ?_
  refine Made.bind' (B.andT_holds (hen10.2.1.le (by le_chain)) (hi1 _ (Le.refl _)).1) fun a3 st20 h20 ha3 => ?_
  refine Made.bind' (B.andT_holds (hoe9.2.2.1.le (by le_chain)) (ha3 _ (Le.refl _)).1) fun a2 st21 h21 ha2 => ?_
  refine Made.bind' (B.andT_holds (hoe9.2.1.le (by le_chain)) (ha2 _ (Le.refl _)).1) fun a1' st22 h22 ha1' => ?_
  refine Made.bind' (B.ite_made ((hhit _ (by le_chain)).1) (ha1' _ (Le.refl _)).1 (ht17.le (by le_chain)))
    fun cond st23 h23 hcond => Made.pure' fun X hX => ?_
  have x22 : st22.tab.Le X := by le_chain
  have x21 : st21.tab.Le X := by le_chain
  have x20 : st20.tab.Le X := by le_chain
  have x19 : st19.tab.Le X := by le_chain
  have x18 : st18.tab.Le X := by le_chain
  have x17 : st17.tab.Le X := by le_chain
  have x16 : st16.tab.Le X := by le_chain
  have x15 : st15.tab.Le X := by le_chain
  have x14 : st14.tab.Le X := by le_chain
  have x13 : st13.tab.Le X := by le_chain
  have x12 : st12.tab.Le X := by le_chain
  have x11 : st11.tab.Le X := by le_chain
  have x10 : st10.tab.Le X := by le_chain
  have x9 : st9.tab.Le X := by le_chain
  have x8 : st8.tab.Le X := by le_chain
  have x7 : st7.tab.Le X := by le_chain
  have x6 : st6.tab.Le X := by le_chain
  have x5 : st5.tab.Le X := by le_chain
  have x4 : st4.tab.Le X := by le_chain
  have x3 : st3.tab.Le X := by le_chain
  have x2 : st2.tab.Le X := by le_chain
  have x1 : st1.tab.Le X := by le_chain
  have x0 : st.tab.Le X := by le_chain
  refine ⟨⟨(hhit X (by le_chain)).1, (hen X (by le_chain)).1, (hfr X (by le_chain)).1⟩, (hcond X hX).1,
    fun M => ?_, fun M hfA hfI hcfx s hsinv hR to value hto hval hJ => ?_⟩
  · have hD := (hslb X x2).2 M
    simp only [pendingSlotV, Prod.mk.injEq] at hD
    obtain ⟨hd1, hd2, hd3⟩ := hD
    rw [(hhit X x6).2 M, (ha1 X x5).2 M, (heq X x3).2 M, (his X x4).2 M]
    simp only [pendingHit, pendingSlotV, ← hd1, ← hd2, ← hd3, toBool_bool]
    rfl
  have htX : X.Holds M t := holds_of_true (ht X x17).2 M
  have hcondH : X.Holds M cond ↔ (X.Holds M hit → X.Holds M a1') := by
    rw [holds_ite ((hcond X hX).2 M)]; simp only [htX, implies_true, and_true]
  have ha1H := (ha1' X x22).2 M
  have ha2H := (ha2 X x21).2 M
  have ha3H := (ha3 X x20).2 M
  have ha4H := (ha4 X x18).2 M
  have hi1H : X.Holds M i1 ↔ (X.Holds M holds → X.Holds M a4) := by
    rw [holds_ite ((hi1 X x19).2 M)]; simp only [htX, implies_true, and_true]
  refine holds_guarded hcondH fun hhitH => ?_
  have hhb := hhitH
  simp only [Holds, (hhit X x6).2 M, (ha1 X x5).2 M, (heq X x3).2 M,
    (his X x4).2 M, toBool_bool, Bool.and_eq_true] at hhb
  obtain ⟨hhf, hheq, hhis⟩ := hhb
  obtain ⟨tbl, htbl, hlist⟩ := hR.pending
  obtain ⟨sv, ys, hv, hl, hw, hperm, hh⟩ := table_view (M := M) (X := X)
    ⟨hS.2.2.2.2.1.le x0, htbl⟩ senv.hT
  have hjl : (j : Nat) < sv.length := by rw [hl]; exact j.2
  obtain ⟨hflag, hdens⟩ := (hsl X x2).2 M (sv[(j : Nat)]'hjl).1 (sv[(j : Nat)]'hjl).2
    (by rw [hv]; exact sel_slotsVal _ _ hjl) (hw _ (List.getElem_mem hjl))
  have hmem : sv[(j : Nat)]'hjl ∈ sv := List.getElem_mem hjl
  generalize sv[(j : Nat)]'hjl = pj at hflag hdens hmem
  obtain ⟨b, vs⟩ := pj
  simp only [PendingSlot.slot] at hflag
  rw [hflag, toBool_bool] at hhf
  subst hhf
  obtain ⟨y, hy, zk, zv, hxs, hzk, hzv⟩ := forall2_mem_right hh _ (by
    simp only [occupied, List.mem_filterMap]; exact ⟨_, hmem, rfl⟩)
  subst hxs
  simp only [PendingSlot.slot, SlotItems.dens, List.cons.injEq, and_true] at hdens
  obtain ⟨htk, hte⟩ := hdens
  have hkey : (y.1 : Nat) = to := by
    have e := Val.eq_of_beq _ _ hheq
    replace hzk : zk = Val.int (Int.ofNat y.1) := (RelWith_dsl L).1 hzk
    rw [htk, hzk, hto] at e
    exact Int.ofNat.inj (Val.int.inj e)
  obtain ⟨d', n', hf', hra⟩ := (lf.relV_entry _ _).1 hzv
  obtain rfl := find_det hf' senv.hPE
  obtain ⟨j', sh', fx, vals, hj', hzv', hfx, hpo⟩ := relAlts_pending (L := L) to lf.shapes 0 (lf.entry y.2) zv hra
  have hjk : j' = k := by
    have := hhis
    erw [hte, hzv'] at this
    simp [Val.is] at this; omega
  subst hjk
  rw [hk] at hj'
  cases hj'
  have hfind : s.pending.find? (·.id == to) = some (sh.pending to fx) := by
    rw [find?_perm_ids hlist (pendingList_nodup _ tbl), ← hpo, ← hkey]
    exact find_pending lf tbl.1 tbl.2 y (hperm.mem_iff.1 hy)
  obtain ⟨f0, f1, f2, f3, ⟨⟩⟩ := fx
  obtain ⟨v0, vs0, rfl, -, v1, vs1, rfl, hv1, v2, vs2, rfl, hv2, v3, vs3, rfl, hv3, rfl⟩ := hfx
  have hentX : X.den M (Found.view ⟨senv.dP, senv.nP, senv.hPE⟩ sl.entry).id = .ctor senv.dP j' [v0, v1, v2, v3] := by
    erw [hte, hzv']; simp
  have hd0 : (Ty.tuple sh.ks).isStructureFree T = true := sh.hks
  have hdown : Ty.down (.tuple sh.fields) sh.hStructureFree (f0, f1, f2, f3, ()) =
      (Ty.down _ hd0 f0, Ty.down _ hd1 f1, Ty.down _ hd2 f2, Ty.down _ hd3 f3, ()) := by
    simp only [PendingShape.fields, ExternalShape.fields]
    have e2 : (Ty.tuple [Ty.tuple sh.ensuresΓ, Ty.tuple sh.responseΓ]).isStructureFree T = true := by
      simp [hd2, hd3]
    have e1 : (Ty.tuple [sh.payload, Ty.tuple sh.ensuresΓ, Ty.tuple sh.responseΓ]).isStructureFree T = true := by
      simp [hd1, hd2, hd3]
    have e3 : (Ty.tuple [Ty.tuple sh.responseΓ]).isStructureFree T = true := by
      simp [hd3]
    erw [down_tuple _ _ _ hd0 e1, down_tuple _ _ _ hd1 e2, down_tuple _ _ _ hd2 e3, down_tuple _ _ _ hd3 rfl]
    rfl
  have hY1 : (Ty.down (.tuple sh.fields) sh.hStructureFree (f0, f1, f2, f3, ())).2.1 = Ty.down _ hd1 f1 := by rw [hdown]
  have hY2 : (Ty.down (.tuple sh.fields) sh.hStructureFree (f0, f1, f2, f3, ())).2.2.1 = Ty.down _ hd2 f2 := by
    rw [hdown]
  have hY3 : (Ty.down (.tuple sh.fields) sh.hStructureFree (f0, f1, f2, f3, ())).2.2.2.1 = Ty.down _ hd3 f3 := by
    rw [hdown]
  obtain ⟨da', na', vals3, hfa, hv3e, hrel3⟩ := (RelWith_tuple L).1 hv3
  obtain rfl := find_det hfa (senv.responseΓs sh hm).h
  have l8X : st8.tab.Le X := x8
  have hent8 : st8.tab.den M (Found.view ⟨senv.dP, senv.nP, senv.hPE⟩ sl.entry).id =
      .ctor senv.dP j' [v0, v1, v2, v3] := by
    rw [← den_le l8X M (hev.le (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8)))))).1]; exact hentX
  have hσa8 : Rels M L st8.tab sh.responseΓ f3 σa := (hσa st8.tab (Le.refl _)).2 M [] vals3 f3
    (by rw [(hb3 st8.tab h8).2 M, hent8, SolverModel.sel_self _ (by simp)]; simpa using hv3e) rfl hrel3
  have hvcR8 : Smt.Rel M L st8.tab _ (Ty.up _ hans value)
      (Code.ofSorted (L := L) (responseTy sh.result sh.rejection) valT (responseTy_termCoded hsh.2 _)) :=
    (rel_ofSorted _).2 ⟨hvv.le (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))), by rw [← den_le l8X M (hvv.le (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8)))))))).1]; exact hval⟩
  have hOA : (sh.pending to (f0, f1, f2, f3, ())).request.onResponse = sh.onResponse.fn (Ty.down _ hd3 f3) := by
    show sh.onResponse.fn _ = _; rw [hY3]
  have hEns : (sh.pending to (f0, f1, f2, f3, ())).request.ensures = sh.ensures.fn (Ty.down _ hd2 f2) := by
    show Ensures.fn _ _ = _; rw [hY2]
  have hValR : (sh.pending to (f0, f1, f2, f3, ())).request.value = Ty.down _ hd1 f1 := hY1
  have hholds : (sh.pending to (f0, f1, f2, f3, ())).request.holds value =
      (ensuresHolds (sh.ensures.fn (Ty.down _ hd2 f2)).get? (Ty.down _ hd1 f1) value) := by
    simp only [ExternalRequestV.holds, hEns, hValR]
    exact rfl
  have OA := (hoe X x9).2.2.2 M (Ty.down _ hd3 f3) value (by rw [Ty.up_down]; exact hσa8) hvcR8
  have hens := (hen X x10).2.2 M (Ty.down _ hd1 f1) (Ty.down _ hd2 f2) value v0 v1 v2 v3 hentX
    (by rw [Ty.up_down]; exact hv1) (by rw [Ty.up_down]; exact hv2) (hvcR8.le h9)
  have EV := (heo X x12).1.2.2.2 M hfA
  have LA := (heo X x12).2 M hfA
  have FN := (hfr X x16).2.2.2 M hfA hfI hcfx s
  have hq0 : X.den M q.id = .int ((0 : Nat) : Int) := (hq X x11).2 M
  have hrem : PendingRel L lf (X.den M pT.id) (s.pending.filter (·.id != to)) := by
    have hkeyR : RelV (T := lf.table) L (.dsl .fresh []) (show (Ty.dsl .fresh []).den lf.table from to)
        (X.den M toT.id) := (RelWith_dsl L).2 hto
    have hA := (hqs X x13 M).2.2 _ sv ys hkeyR ((hPS X x1).2.2 M sv hv hl hw) hh
    obtain ⟨sv', hS', hh', hsnd⟩ := ((hkept X x14).2 _).2 M sv ys hA
    have hl' : sv'.length = senv.nT := by rw [← hl]; simpa using congrArg List.length hsnd
    have hw' : ∀ p ∈ sv', p.2.length = 2 := fun p hp' => by
      have : p.2 ∈ sv.map (·.2) := hsnd ▸ List.mem_map_of_mem hp'
      obtain ⟨q, hq, e⟩ := List.mem_map.1 this
      rw [← e]; exact hw q hq
    let Q := fun (e : (Ty.dsl .fresh []).den lf.table × (pendingEntry T).den lf.table) =>
      !((Ty.dsl .fresh []).deq lf.table (to : Nat) e.1 || (Ty.dsl .fresh []).deq lf.table e.1 (to : Nat))
    let tbl' : PendingVal lf := ⟨tbl.1.filter Q, tbl.2.filter _⟩
    have hrel := table_mk (x := tbl') senv.hT (hpT X x15).1 ((hpT X x15).2 M sv' hS') hl' hw'
      (hperm.filter _) hh'
    exact ⟨tbl', hrel.2, (List.Perm.of_eq (filter_pendingList lf to tbl.1)).trans (hlist.filter _)⟩
  let s' : State v := s.filterPending (·.id != to)
  have hinv' : Step.PendingInv P s' := hsinv.filterPending _
  have hok' := applyEvents_ok chk.sites chk.reach { state := s' } rfl hinv'
  have hb : X.Holds M c3 → (X.Holds M holds ↔
      ensuresHolds (sh.ensures.fn (Ty.down _ hd2 f2)).get? (Ty.down _ hd1 f1) value = true) := fun hc3 => by
    unfold Holds; rw [hens.2 hc3]
  refine ⟨?_, fun hc => ?_⟩
  · have hdom : (∀ p, s.pending.find? (·.id == to) = some p → responseFits L.count L.written s p to ⟨_, value⟩) ↔
        responseFits L.count L.written s (sh.pending to (f0, f1, f2, f3, ())) to ⟨_, value⟩ :=
      ⟨fun h => h _ hfind, fun h p hp => by rw [hfind] at hp; cases hp; exact h⟩
    rw [hdom]
    show _ ↔ responseFits L.count L.written s (sh.pending to (f0, f1, f2, f3, ())) to
      ⟨responseTy (sh.pending to (f0, f1, f2, f3, ())).request.result (sh.pending to (f0, f1, f2, f3, ())).request.rejection,
        value⟩
    simp only [responseFits, Ty_same_rfl]
    rw [hOA, hEns, hValR, hholds]
    have e45 : X.Holds M c1 → X.Holds M c2 → X.Holds M c3 →
        (X.Holds M i1 ↔
        (ensuresHolds (sh.ensures.fn (Ty.down _ hd2 f2)).get? (Ty.down _ hd1 f1) value = true →
          eventsFit L.count s' ((sh.onResponse.fn (Ty.down _ hd3 f3)).fn (value, ())) ∧
            finishFits L.count L.written (Step.applyEvents { state := s' }
              ((sh.onResponse.fn (Ty.down _ hd3 f3)).fn (value, ()))))) := by
      intro hc1 hc2 hc3
      obtain ⟨svl, hSl, hhl⟩ := OA.2.2 hc1 hc2
      rw [hi1H, hb hc3]
      refine imp_congr_right fun _ => ?_
      rw [ha4H]
      have e4 := (EV svl hSl _ hhl s' hR.now hR.data hR.machines).1
      have ef := fun hc4 => (FN { state := s' } _ rfl hR.now hrem (LA { state := s' } svl hSl _ hhl hR.now hR.data
        hR.machines S.fresh 0 hR.nextId hq0 hR.fresh hc4) (hok' _).1 (hok' _).2 (hJ _)).1
      constructor
      · rintro ⟨hc4, hcf⟩
        exact ⟨e4.1 hc4, (ef hc4).1 hcf⟩
      · rintro ⟨p4, pf⟩
        have hc4 := e4.2 p4
        exact ⟨hc4, (ef hc4).2 pf⟩
    rw [ha1H, ha2H, ha3H]
    constructor
    · rintro ⟨hc1, hc2, hc3, hc45⟩
      exact ⟨OA.1.1 hc1, (OA.2.1 hc1).1 hc2, hens.1.1 hc3, (e45 hc1 hc2 hc3).1 hc45⟩
    · rintro ⟨p1, p2, p3, p45⟩
      have hc1 := OA.1.2 p1
      have hc2 := (OA.2.1 hc1).2 p2
      have hc3 := hens.1.2 p3
      exact ⟨hc1, hc2, hc3, (e45 hc1 hc2 hc3).2 p45⟩
  · rw [ha1H, ha2H, ha3H] at hc
    obtain ⟨hc1, hc2, hc3, hc45⟩ := hc
    obtain ⟨svl, hSl, hhl⟩ := OA.2.2 hc1 hc2
    rw [← hOA] at hhl
    have hbroken : (X.den M holds.id).toBool = (sh.pending to (f0, f1, f2, f3, ())).request.holds value := by
      rw [hholds]; exact hens.2 hc3
    have hstep : step v s (.response to ⟨_, value⟩) = if (sh.pending to (f0, f1, f2, f3, ())).request.holds value then
          Step.finish s (Step.applyEvents { state := s.filterPending (·.id != to) }
            ((sh.pending to (f0, f1, f2, f3, ())).request.onResponse.fn (value, ())))
        else ⟨s, .halted (.notEnabled .responseBreaks), [], []⟩ := by
      have e : (responseTy sh.result sh.rejection).same
          (responseTy (sh.pending to (f0, f1, f2, f3, ())).request.result
            (sh.pending to (f0, f1, f2, f3, ())).request.rejection) = some ⟨rfl⟩ :=
        Ty_same_rfl _
      have hb : Step.begin s (.response to ⟨_, value⟩) =
          if (sh.pending to (f0, f1, f2, f3, ())).request.holds value then
            .cascade (Step.applyEvents { state := s.filterPending (·.id != to) }
              ((sh.pending to (f0, f1, f2, f3, ())).request.onResponse.fn (value, ())))
          else .done (.notEnabled .responseBreaks) := by
        simp only [Step.begin, hfind]
        rw [e]
      show Step.Begun.finish _ _ = _
      rw [hb]
      split <;> rfl
    have hnil : (sh.pending to (f0, f1, f2, f3, ())).request.holds value = true →
        X.Holds M cf ∧ AccRel X M L lf { state := s' } o S.fresh 0
          (.ok (Step.applyEvents { state := s' } ((sh.pending to (f0, f1, f2, f3, ())).request.onResponse.fn
            (value, ())))) := by
      intro hhold
      have hhH : X.Holds M holds := by unfold Holds; rw [hbroken, hhold]
      obtain ⟨hc4, hcf⟩ := ha4H.1 (hi1H.1 hc45 hhH)
      exact ⟨hcf, LA { state := s' } svl hSl _ hhl hR.now hR.data hR.machines S.fresh 0 hR.nextId hq0 hR.fresh hc4⟩
    refine ⟨?_, fun p hp h hhold => ?_⟩
    · show ResponseOut.Rel X M L lf s to ⟨hit, holds, fo⟩ _
      rw [ResponseOut.Rel, hstep]
      dsimp only
      rw [hbroken]
      cases hhb : (sh.pending to (f0, f1, f2, f3, ())).request.holds value with
      | false => rfl
      | true =>
      simp only [ite_true]
      obtain ⟨hcf, hdone⟩ := hnil hhb
      exact (FN { state := s' } _ rfl hR.now hrem hdone (hok' _).1 (hok' _).2 (hJ _)).2 hcf
    · rw [hfind] at hp
      cases hp
      exact (hnil hhold).2.queueCoded rfl _ rfl

end

end Tazuna.Smt
