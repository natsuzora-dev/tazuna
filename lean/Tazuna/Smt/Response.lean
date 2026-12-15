import Tazuna.Smt.Finish

namespace Tazuna.Smt

open Tazuna.Ir

variable {T : List Ir.TypeDecl}

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)}

theorem slot_at {ss : List SmtSort} : {S : List (Slot ss)} → {sv : List (Bool × List Val)} → SlotsDen M S sv → (j : Nat) →
    {f : Term .bool} → {xs : SlotItems ss} → S[j]? = some (f, xs) → ∃ b, (b, SlotItems.denotes M xs) ∈ sv ∧ f.denote M = .bool b
  | [], [], _, _, _, _, h => by simp at h
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hxs, hS⟩, 0, _, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨b, by simp [hxs], hf⟩
  | _ :: S, _ :: sv, ⟨_, _, hS⟩, j + 1, _, _, h => by
    obtain ⟨b, hb, hf⟩ := slot_at hS j (by simpa using h)
    exact ⟨b, by simp [hb], hf⟩
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => h.elim

theorem relAlts_pending {e : Ty} {d : Nat} (id : Nat) : (shs : List (PendingShape T e)) → (k0 : Nat) →
    (x : Ty.alts T (shs.map PendingShape.alt)) → (w : Val) → RelAlts L d k0 (shs.map PendingShape.alt) x w →
    ∃ j sh fx vals, shs[j]? = some sh ∧ w = .ctor d (k0 + j) vals ∧ RelVs L sh.fields fx vals ∧
      pendingOf shs id x = sh.pending id fx
  | sh :: _, k0, .inl fx, _, ⟨vals, e, h⟩ => ⟨0, sh, fx, vals, rfl, by simpa using e, h, rfl⟩
  | _ :: shs, k0, .inr y, w, h => by
    obtain ⟨j, sh, fx, vals, hj, e, h, hp⟩ := relAlts_pending id shs (k0 + 1) y w h
    exact ⟨j + 1, sh, fx, vals, by simpa using hj, by rw [e]; congr 1; omega, h, hp⟩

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

theorem find_pending {e : Ty} (shs : List (PendingShape T e)) :
    (tbl : List (Nat × Ty.alts T (shs.map PendingShape.alt))) →
    tbl.Pairwise (fun a b => (a.1 == b.1) = false ∧ (b.1 == a.1) = false) → (a : Nat × _) → a ∈ tbl →
    (tbl.map fun x => pendingOf shs x.1 x.2).find? (·.id == a.1) = some (pendingOf shs a.1 a.2)
  | [], _, _, h => by simp at h
  | b :: tbl, hu, a, ha => by
    rw [List.pairwise_cons] at hu
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [pendingOf_id]
    · have hne : (b.1 == a.1) = false := (hu.1 a ha).1
      rw [List.map_cons, List.find?_cons, pendingOf_id, hne]
      exact find_pending shs tbl hu.2 a ha

theorem down_tuple (t : Ty) (ts : List Ty) (h : (Ty.tuple (t :: ts)).isStructureFree = true) (ht : t.isStructureFree = true)
    (hts : (Ty.tuple ts).isStructureFree = true) (x : Ty.dens T (t :: ts)) :
    Ty.down (.tuple (t :: ts)) h x = (Ty.down t ht x.1, Ty.down (.tuple ts) hts x.2) := by
  have hu := Ty.up_tuple (T := T) t ts h ht hts (Ty.down (.tuple (t :: ts)) h x)
  erw [Ty.up_down] at hu
  have e1 : x.1 = Ty.up t ht (Ty.down (.tuple (t :: ts)) h x).1 := congrArg Prod.fst hu
  have e2 : x.2 = Ty.up (.tuple ts) hts (Ty.down (.tuple (t :: ts)) h x).2 := congrArg Prod.snd hu
  rw [e1, e2]; erw [Ty.down_up, Ty.down_up]; rfl

end

section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T}

def ensuresTerm {e : Ty} (sh : PendingShape T e) (hi : sh.payload.termCoded = true)
    (E : Found L (.tuple sh.ensuresΓ)) (de k : Nat) (entry : Term (.dt de))
    (vc : Code L (responseTy sh.result sh.rejection)) : Except EncodeGap (Term .bool × Term .bool) :=
  match sh.ensures.get? with
  | none => pure (tt, tt)
  | some ⟨Γ, es⟩ => do
    let σe := tupleCodes E.d Γ es.hΓ es.hF (.sel de k 2 entry) 0
    let ic := Code.ofSorted sh.payload (.sel de k 1 entry) hi
    let (oe, c) ← es.code L σe
    let (b, c') ← oe (ic, vc, ())
    pure (b, andT c c')

def responseUnmatchedT {shs : List (PendingShape T v.event)} (senv : StepEnv L shs) (t : Ty) (pending : Term (L.sort (pendingTable shs))) (to : Term .int) : Term .bool :=
  let typed := (List.range shs.length).filter fun k => match shs[k]? with
    | some sh => (Ty.same (responseTy sh.result sh.rejection) t).isSome
    | none => false
  allT ((pendingSlotsOf L shs (L.dtOf (pendingTable shs)) senv.dtT senv.nT pending).map fun s =>
    .not (.and s.flag (.and (.eq s.id to) (anyT (typed.map fun k => .is senv.dP k (Found.view ⟨senv.dP, senv.nP, senv.hPE⟩ s.entry))))))

end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem filter_pendingList (shs : List (PendingShape T v.event)) (to : Nat)
    (xs : List (Nat × Ty.alts T (shs.map PendingShape.alt))) :
    (xs.filter fun e => !((to == e.1) || (e.1 == to))).map (fun x => pendingOf shs x.1 x.2) =
      (xs.map fun x => pendingOf shs x.1 x.2).filter (·.id != to) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro e _
  simp only [Function.comp, pendingOf_id, bne]
  by_cases h : e.1 = to
  · simp [h]
  · simp [h, Ne.symm h]

theorem slot_mem {ss : List SmtSort} : {S : List (Slot ss)} → {sv : List (Bool × List Val)} → SlotsDen M S sv → ∀ p ∈ sv,
    ∃ q ∈ S, q.1.denote M = .bool p.1 ∧ SlotItems.denotes M q.2 = p.2
  | [], [], _, _, hp => by simp at hp
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hxs, hS⟩, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨(f, xs), by simp, hf, hxs⟩
    · obtain ⟨q, hq, h⟩ := slot_mem hS p hp; exact ⟨q, by simp [hq], h⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

theorem unmatched_types (s : State v) {shs : List (PendingShape T v.event)} (to : Nat) (t : Ty)
    {pending : Term (L.sort (pendingTable shs))} {toT : Term .int} (hpend : PendingRel L shs (pending.denote M) s.pending)
    (hto : toT.denote M = .int (Int.ofNat to)) (senv : StepEnv L shs) (hu : Holds M (responseUnmatchedT L senv t pending toT)) (p : Step.Pending T v.event) (hf : s.pending.find? (·.id == to) = some p) :
    Ty.same t (responseTy p.request.result p.request.rejection) = none := by
  match shs, pending, hpend, senv, hu with
  | [], _, ⟨tbl, _, hlist⟩, _, _ =>
    match tbl, hlist with
    | ⟨[], _⟩, hlist => simp only [pendingList, List.map_nil, List.nil_perm] at hlist; simp [hlist] at hf
    | ⟨(_, x) :: _, _⟩, _ => exact nomatch x
  | sh0 :: rest, pending, ⟨tbl, htbl, hlist⟩, senv, hu =>
  have hp := List.mem_of_find?_eq_some hf
  have hpid : p.id = to := by simpa using List.find?_some hf
  replace hp := hlist.mem_iff.2 hp
  obtain ⟨⟨y1, y2⟩, hy, rfl⟩ := List.mem_map.1 hp
  obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := table_view (M := M) htbl senv.hT
  obtain ⟨vs, hvs, zk, zv, hxs, hzk, hzv⟩ := forall2_mem_left hh (y1, y2) (hperm.mem_iff.2 hy)
  have hocc : (true, vs) ∈ sv := by
    simp only [occupied, List.mem_filterMap] at hvs
    obtain ⟨⟨b, vs'⟩, hm, he⟩ := hvs
    cases b <;> simp at he
    exact he ▸ hm
  erw [← pendingSlotsOf_slot] at hS
  obtain ⟨q, hq0, hf1, hxs2⟩ := slot_mem hS _ hocc
  obtain ⟨⟨f, tk, te⟩, hq, rfl⟩ := List.mem_map.1 hq0
  rw [hxs] at hxs2
  simp only [PendingSlot.slot, SlotItems.denotes, List.cons.injEq, and_true] at hxs2 hf1
  obtain ⟨htk, hte⟩ := hxs2
  obtain ⟨d', n', hf', hra⟩ := hzv
  have hde := find_det hf' senv.hPE
  subst d'
  obtain ⟨j', sh', fx, vals, hj', hzv', -, hpo⟩ := relAlts_pending (L := L) y1 (sh0 :: rest) 0 y2 zv hra
  have hslot := (holds_allT _).1 hu _ (List.mem_map_of_mem hq)
  have hkey : (y1 : Nat) = to := (pendingOf_id _ _ _).symm.trans hpid
  change zk = Val.int (Int.ofNat y1) at hzk
  dsimp only
  rw [hpo]
  cases hsame : Ty.same t (responseTy (sh'.pending y1 fx).request.result (sh'.pending y1 fx).request.rejection) with
  | none => rfl
  | some e =>
    exfalso
    obtain ⟨heq⟩ := e
    have hlt : j' < (sh0 :: rest).length := (List.getElem?_eq_some_iff.1 hj').1
    have htyped : j' ∈ (List.range (sh0 :: rest).length).filter fun k => match (sh0 :: rest)[k]? with
        | some sh => (Ty.same (responseTy sh.result sh.rejection) t).isSome
        | none => false := by
      subst heq
      simp only [List.mem_filter, List.mem_range, hlt, hj', true_and]
      exact Ty_same_self _
    have hX : Holds M (f.and ((tk.eq toT).and (anyT (((List.range (sh0 :: rest).length).filter fun k =>
        match (sh0 :: rest)[k]? with
        | some sh => (Ty.same (responseTy sh.result sh.rejection) t).isSome
        | none => false).map fun k => Term.is senv.dP k (Found.view ⟨senv.dP, senv.nP, senv.hPE⟩ te))))) := by
      rw [holds_and, holds_and]
      refine ⟨by simp [Holds, hf1, Val.toBool], ?_, ?_⟩
      · simp only [Holds, Term.denote, htk, hzk, hto, hkey, Val.toBool]
        show Val.beq (.int _) (.int _) = true
        simp [Val.beq]
      · simp only [Holds]; rw [anyT_denote]
        rw [Nat.zero_add] at hzv'
        refine List.any_eq_true.2 ⟨Term.is senv.dP j' (Found.view ⟨senv.dP, senv.nP, senv.hPE⟩ te), List.mem_map_of_mem htyped, ?_⟩
        simp [Term.denote, Found.view, hte, hzv', Val.toBool]
    have hX' : (Term.denote M _).toBool = true := hX
    have hs' : (Val.bool !(Term.denote M _).toBool).toBool = true := hslot
    rw [hX'] at hs'
    simp [Val.toBool] at hs'

theorem response_unmatched [Runnable v] (s : State v) {shs : List (PendingShape T v.event)} (to : Nat) (t : Ty) (value : t.den0)
    {pending : Term (L.sort (pendingTable shs))} {toT : Term .int} (hpend : PendingRel L shs (pending.denote M) s.pending)
    (hto : toT.denote M = .int (Int.ofNat to)) (senv : StepEnv L shs) (hu : Holds M (responseUnmatchedT L senv t pending toT)) :
    step v s (.response to ⟨t, value⟩) = ⟨s, .halted (.notEnabled .unmatched), [], []⟩ := by
  exact Step.step_unmatched fun p hf => unmatched_types s to t hpend hto senv hu p hf

end

section
variable {v : ServiceV T}

def ensuresFits (S : Ty → Nat) {i a : Ty} : Option (Fun T (Ty.fn [i, a] .bool)) → i.den0 → a.den0 → Prop
  | none, _, _ => True
  | some f, x, y => (f.fits S).1 ∧ f.appFits S (x, y, ())

end

structure ResponseOut (L : Layout) (v : ServiceV T) (shs : List (PendingShape T v.event)) where
  hit : Term .bool
  holds : Term .bool
  finish : FinishOut L v shs

section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T}

theorem responseTy_termCoded {o : Ty} (h : o.termCoded = true) : (j : Option Ty) → (responseTy o j).termCoded = true
  | some _ => rfl
  | none => h

def encodeResponseWith (P : List (AnySite T)) (shs : List (PendingShape T v.event)) (k : Nat) (sh : PendingShape T v.event)
    (hm : sh ∈ shs) (hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true)
    (senv : ServiceEnv L P v shs) (events : EventsFn L v shs) (finish : FinishFn L v shs) (j : Fin senv.nT) (S : SymState L v shs) (to : Term .int) (value : Term (L.sort (responseTy sh.result sh.rejection))) :
    Except EncodeGap (Encoded (ResponseOut L v shs)) := do
  let PE : Found L (pendingEntry shs) := ⟨senv.dP, senv.nP, senv.hPE⟩
  let de := PE.d
  let PS := slotsOf (L.dtOf (pendingTable shs)) senv.dtT senv.nT [L.sort (.dsl .fresh []), L.sort (pendingEntry shs)] S.pending
  let sl := pendingSlotAt L shs (L.dtOf (pendingTable shs)) senv.dtT j S.pending
  let entry := PE.view sl.entry
  let hit := Term.and sl.flag (.and (.eq sl.id to) (.is de k entry))
  let σa := tupleCodes (senv.responseΓs sh hm).d sh.responseΓ sh.onResponse.hΓ sh.onResponse.hF (.sel de k 3 entry) 0
  let vc := Code.ofSorted (responseTy sh.result sh.rejection) value (responseTy_termCoded hsh.2 _)
  let (evs, c1, c2) ← encodeOnResponse L senv.events sh.onResponse σa vc
  let (holds, c3) ← ensuresTerm L sh hsh.1 (senv.ensuresΓs sh hm) de k entry vc
  let (o, c4) ← events S.now evs S.data S.machines S.nextId (.int 0)
  let ⟨fo, cf⟩ ← finish S.now S.fresh (slotsTerm (L.dtOf (pendingTable shs)) senv.dtT (filterSlots PS (keepQs .eq to PS))) o
  pure ⟨⟨hit, holds, fo⟩,
    .ite hit (andT c1 (andT c2 (andT c3 (.ite holds (andT c4 cf) tt)))) tt⟩

def encodeResponse (P : List (AnySite T)) (live : Option (List SiteId)) (shs : List (PendingShape T v.event)) (k : Nat) (sh : PendingShape T v.event)
    (hm : sh ∈ shs) (hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true)
    (senv : ServiceEnv L P v shs) (j : Fin senv.nT) (fin : ServiceCode L v) (S : SymState L v shs) (to : Term .int) (value : Term (L.sort (responseTy sh.result sh.rejection))) :
    Except EncodeGap (Encoded (ResponseOut L v shs)) :=
  encodeResponseWith L P shs k sh hm hsh senv (encodeEvents L v shs senv fin.apply)
    (encodeFinish L P live v shs senv fin.apply fin.invariants) j S to value

end

section
variable {v : ServiceV T}

def responseFits [Runnable v] (S : Ty → Nat) (w : Written) (shs : List (PendingShape T v.event)) (s : State v)
    (p : Step.Pending T v.event) (to : Nat) (a : (t : Ty) × t.den0) : Prop :=
  match Ty.same a.1 (responseTy p.request.result p.request.rejection) with
  | none => True
  | some ⟨h⟩ =>
    let evs := p.request.onResponse.fn (h ▸ a.2, ())
    (p.request.onResponse.fits S).1 ∧ p.request.onResponse.appFits S (h ▸ a.2, ()) ∧
      ensuresFits S p.request.ensures.get? p.request.value (h ▸ a.2) ∧
      (p.request.holds (h ▸ a.2) = true →
        eventsFit S (s.filterPending (·.id != to)) evs ∧
          finishFits S w shs (Step.applyEvents { state := s.filterPending (·.id != to) } evs))

end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

def ResponseOut.Rel (M : SolverModel) (L : Layout) {v : ServiceV T} (shs : List (PendingShape T v.event))
    (s : State v) (to : Nat) (o : ResponseOut L v shs) (r : Stepped v) : Prop :=
  if (o.holds.denote M).toBool then Finished M L shs o.finish s { state := s.filterPending (·.id != to) } r
  else r = ⟨s, .halted (.notEnabled .responseBreaks), [], []⟩

theorem response_encode [Runnable v] {P : List (AnySite T)} (chk : Checked P v)
    {shs : List (PendingShape T v.event)} (hshs : ∀ sh ∈ shs, sh.InSites P) (hshp : ShapesHold shs v.declared)
    (s : State v) (hsinv : Step.PendingInv P s)
    {k : Nat} {sh : PendingShape T v.event} (hk : shs[k]? = some sh)
    (to : Nat) (value : (responseTy sh.result sh.rejection).den0)
    {fin : ServiceCode L v} (hfin : ServiceCode.of L v = .ok fin) (hcf : Holds M fin.fits)
    (senv : ServiceEnv L P v shs) (j : Fin senv.nT)
    {S : SymState L v shs} (hR : StateRel M L shs S s) {toT : Term .int} {valT : Term (L.sort _)} (hto : toT.denote M = .int (Int.ofNat to))
    (hans : (responseTy sh.result sh.rejection).isStructureFree = true)
    (hval : RelV (T := T) L _ (Ty.up _ hans value) (valT.denote M))
    {o : ResponseOut L v shs} {cond : Term .bool}
    {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b')
    (hJ : ∀ (env : (Ty.tuple sh.responseΓ).den0),
      J (Step.applyEvents { state := s.filterPending (·.id != to) } ((sh.onResponse.fn env).fn (value, ()))))
    {hm : sh ∈ shs} {hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true}
    (henc : encodeResponse L P live shs k sh hm hsh senv j fin S toT valT =
      .ok ⟨o, cond⟩) (hcfx : SitesFit L P v) :
    let r := step v s (.response to ⟨_, value⟩)
    (Holds M cond ↔ (Holds M o.hit →
      ∀ p, s.pending.find? (·.id == to) = some p → responseFits L.count L.written shs s p to ⟨_, value⟩)) ∧
    (Holds M cond → Holds M o.hit → o.Rel M L shs s to r ∧
      ∀ p, s.pending.find? (·.id == to) = some p →
        ∀ h : responseTy sh.result sh.rejection = responseTy p.request.result p.request.rejection,
        p.request.holds (h ▸ value) = true →
        QueueCoded L (Step.applyEvents { state := s.filterPending (·.id != to) } (p.request.onResponse.fn (h ▸ value, ())))) := by
  intro r
  obtain ⟨apply, ca, inv, ci⟩ := fin
  obtain ⟨happ, hinv⟩ := ServiceCode.of_ok hfin
  obtain ⟨hca, hci⟩ := (holds_andT _ _).1 hcf
  unfold encodeResponse encodeResponseWith at henc
  generalize senv.responseΓs sh hm = A at henc
  obtain ⟨da, dan, h4⟩ := A
  generalize senv.ensuresΓs sh hm = E at henc
  obtain ⟨dn, dnn, hE⟩ := E
  have h1 := senv.hT
  have h3' := pendingSlot_at L shs (d := L.dtOf (pendingTable shs)) (dt := senv.dtT) j.2 S.pending
  generalize pendingSlotAt L shs (L.dtOf (pendingTable shs)) senv.dtT j S.pending = sl at h3' henc
  obtain ⟨f, tkT, teT⟩ := sl
  generalize (j : Nat) = jn at h3'
  generalize senv.dtT = dt at h1 h3' henc
  generalize senv.nT = n at h1 h3' henc
  generalize (⟨senv.dP, senv.nP, senv.hPE⟩ : Found L (pendingEntry shs)) = PE at henc
  obtain ⟨de, nP, h2⟩ := PE
  obtain ⟨⟨evS, c1, c2⟩, h7, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨holds, c3⟩, h9, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨oe, c4⟩, h12, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨fo, cf⟩, h12', henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  refine holds_ite_split fun hhit => ?_
  have v.event_isStructureFree : v.event.isStructureFree = true := by
    have := sh.onResponse.ht; simp only [Ty.isStructureFree, Ty.isStructureFrees, Bool.and_eq_true] at this; exact this.2
  obtain ⟨sh0, rest, rfl⟩ : ∃ a b, shs = a :: b := by
    cases shs with
    | nil => simp at hk
    | cons a b => exact ⟨a, b, rfl⟩
  obtain ⟨tbl, htbl, hlist⟩ := hR.pending
  obtain ⟨hhf, hhrest⟩ := (holds_and _ _).1 hhit
  obtain ⟨hheq, hhis⟩ := (holds_and _ _).1 hhrest
  obtain ⟨sv, ys, hS, hl, hw, hperm, hh⟩ := table_view (M := M) htbl h1
  obtain ⟨b, hbsv, hfb⟩ := slot_at hS jn h3'
  have hb : b = true := by simpa [Holds, hfb, Val.toBool] using hhf
  subst hb
  obtain ⟨y, hy, zk, zv, hxs, hzk, hzv⟩ := forall2_mem_right hh _ (by
    simp only [occupied, List.mem_filterMap]; exact ⟨_, hbsv, rfl⟩)
  simp only [SlotItems.denotes, List.cons.injEq, and_true] at hxs
  obtain ⟨htk, hte⟩ := hxs
  have hkey : (y.1 : Nat) = to := by
    have e := Val.eq_of_beq _ _ (by simp only [Holds, Term.denote, Val.toBool] at hheq; exact hheq)
    change zk = Val.int (Int.ofNat y.1) at hzk
    rw [htk, hzk, hto] at e
    exact Int.ofNat.inj (Val.int.inj e)
  obtain ⟨d', n', hf', hra⟩ := hzv
  have hde := find_det hf' h2
  subst d'
  obtain ⟨j', sh', fx, vals, hj', hzv', hfx, hpo⟩ := relAlts_pending (L := L) to (sh0 :: rest) 0 y.2 zv hra
  have hjk : j' = k := by
    have := hhis
    simp only [Holds, Term.denote, Found.view, Term.denote_cast, hte, hzv', Val.toBool, beq_self_eq_true, Bool.true_and,
      beq_iff_eq] at this
    omega
  subst j'
  rw [hk] at hj'
  cases hj'
  have hfind : s.pending.find? (·.id == to) = some (sh.pending to fx) := by
    rw [find?_perm_ids hlist (pendingList_nodup _ tbl), ← hpo, ← hkey]
    exact find_pending (sh0 :: rest) tbl.1 tbl.2 y (hperm.mem_iff.1 hy)
  obtain ⟨f0, f1, f2, f3, ⟨⟩⟩ := fx
  obtain ⟨v0, vs0, rfl, -, v1, vs1, rfl, hv1, v2, vs2, rfl, hv2, v3, vs3, rfl, hv3, rfl⟩ := hfx
  have hsel (i : Nat) (w : Val) (hw : [v0, v1, v2, v3][i]? = some w) {s : SmtSort} :
      (Term.sel (s := s) de k i (Found.view ⟨de, nP, h2⟩ teT)).denote M = w := by
    rw [Nat.zero_add] at hzv'
    rw [sel_ctorT (d := de) (x := Found.view ⟨de, nP, h2⟩ teT) _ ((Found.denote_view M ⟨de, nP, h2⟩ teT _).trans (hte.trans hzv')) hw]
  have hd0 : (Ty.tuple sh.ks).isStructureFree = true := sh.hks
  have hStructureFree := sh.hfields
  simp only [Ty.isStructureFree, Ty.isStructureFrees, Bool.and_eq_true, Bool.and_true] at hStructureFree
  obtain ⟨hd1, hd2, hd3⟩ := hStructureFree
  replace hd2 : (Ty.tuple sh.ensuresΓ).isStructureFree = true := hd2
  replace hd3 : (Ty.tuple sh.responseΓ).isStructureFree = true := hd3
  have hdown : Ty.down (.tuple sh.fields) sh.hStructureFree (f0, f1, f2, f3, ()) =
      (Ty.down _ hd0 f0, Ty.down _ hd1 f1, Ty.down _ hd2 f2, Ty.down _ hd3 f3, ()) := by
    simp only [PendingShape.fields, ExternalShape.fields]
    have e2 : (Ty.tuple [Ty.tuple sh.ensuresΓ, Ty.tuple sh.responseΓ]).isStructureFree = true := by
      simp only [Ty.isStructureFree, Ty.isStructureFrees] at hd2 hd3 ⊢; simp [hd2, hd3]
    have e1 : (Ty.tuple [sh.payload, Ty.tuple sh.ensuresΓ, Ty.tuple sh.responseΓ]).isStructureFree = true := by
      simp only [Ty.isStructureFree, Ty.isStructureFrees] at hd1 hd2 hd3 ⊢; simp [hd1, hd2, hd3]
    have e3 : (Ty.tuple [Ty.tuple sh.responseΓ]).isStructureFree = true := by
      simp only [Ty.isStructureFree, Ty.isStructureFrees] at hd3 ⊢; simp [hd3]
    erw [down_tuple _ _ _ hd0 e1, down_tuple _ _ _ hd1 e2, down_tuple _ _ _ hd2 e3, down_tuple _ _ _ hd3 rfl]
    rfl
  have hY1 : (Ty.down (.tuple sh.fields) sh.hStructureFree (f0, f1, f2, f3, ())).2.1 = Ty.down _ hd1 f1 := by rw [hdown]
  have hY2 : (Ty.down (.tuple sh.fields) sh.hStructureFree (f0, f1, f2, f3, ())).2.2.1 = Ty.down _ hd2 f2 := by rw [hdown]
  have hY3 : (Ty.down (.tuple sh.fields) sh.hStructureFree (f0, f1, f2, f3, ())).2.2.2.1 = Ty.down _ hd3 f3 := by rw [hdown]
  obtain ⟨da', na', vals3, hfa, hv3e, hrel3⟩ := hv3
  obtain rfl := find_det hfa h4
  have hσa : Rels M L sh.responseΓ f3 (tupleCodes da' sh.responseΓ sh.onResponse.hΓ sh.onResponse.hF (Term.sel de k 3 (Found.view ⟨de, nP, h2⟩ teT)) 0) :=
    tupleCodes_rels sh.responseΓ _ _ [] vals3 f3 (by rw [hsel 3 v3 rfl, hv3e]; rfl) hrel3
  generalize hvcE : Code.ofSorted (L := L) (responseTy sh.result sh.rejection) valT (responseTy_termCoded hsh.2 _) = vc at h7 h9
  have h6 : Code.ofSorted? (L := L) _ valT = some vc := by rw [← hvcE]; exact Code.ofSorted?_some
  have hvc : Smt.Rel M L _ (Ty.up _ hans value) vc := (rel_ofSorted? h6 _).2 hval
  have hOA : (sh.pending to (f0, f1, f2, f3, ())).request.onResponse = sh.onResponse.fn (Ty.down _ hd3 f3) := by
    show sh.onResponse.fn _ = _; rw [hY3]
  have OA := onResponse_slots senv.events sh.onResponse (env := Ty.down _ hd3 f3) (by rw [Ty.up_down]; exact hσa)
    (notFn_of_holdsFns sh.onResponse.hF) v.event_isStructureFree hans (ofSorted_notFn h6) hvc h7
  have hEns : (sh.pending to (f0, f1, f2, f3, ())).request.ensures = sh.ensures.fn (Ty.down _ hd2 f2) := by
    show Ensures.fn _ _ = _; rw [hY2]
  have hValR : (sh.pending to (f0, f1, f2, f3, ())).request.value = Ty.down _ hd1 f1 := hY1
  have hholds : (sh.pending to (f0, f1, f2, f3, ())).request.holds value =
      (ensuresHolds (sh.ensures.fn (Ty.down _ hd2 f2)).get? (Ty.down _ hd1 f1) value) := by
    simp only [ExternalRequestV.holds, hEns, hValR]
    exact rfl
  have hens : (Holds M c3 ↔ ensuresFits L.count ((sh.ensures.fn (Ty.down _ hd2 f2)).get?) (Ty.down _ hd1 f1) value) ∧
      (Holds M c3 → (holds.denote M).toBool = ensuresHolds (sh.ensures.fn (Ty.down _ hd2 f2)).get? (Ty.down _ hd1 f1) value) := by
    unfold ensuresTerm at h9
    have hsi := hsh.1
    revert hsi h9
    obtain ⟨⟨_, _, si, so, sj, ens, _, _, _⟩, _, _, _⟩ := sh
    intro h9 hsi
    cases ens with
    | command =>
      cases pure_ok.1 h9
      exact ⟨iff_of_true holds_tt trivial, fun _ => rfl⟩
    | query es =>
      obtain ⟨Γ, es⟩ := es
      obtain ⟨⟨oe, ce⟩, g4, h9⟩ := bind_ok.1 h9
      obtain ⟨⟨rs, ce'⟩, g5, h9⟩ := bind_ok.1 h9
      cases pure_ok.1 h9
      obtain ⟨dn', nn', vals2, hfe, hv2e, hrel2⟩ := hv2
      obtain rfl := find_det hfe hE
      dsimp only [Found.view] at g5
      generalize hicE : Code.ofSorted (L := L) si (.sel de k 1 (Found.view ⟨de, nP, h2⟩ teT)) hsi = ic at g5
      have g3 : Code.ofSorted? (L := L) si (.sel de k 1 (Found.view ⟨de, nP, h2⟩ teT)) = some ic := hicE ▸ Code.ofSorted?_some
      have hσe : Rels M L Γ f2 (tupleCodes dn' Γ es.hΓ es.hF (Term.sel de k 2 (Found.view ⟨de, nP, h2⟩ teT)) 0) :=
        tupleCodes_rels Γ _ _ [] vals2 f2 (by rw [hsel 2 v2 rfl, hv2e]; rfl) hrel2
      have hσe' : Rels (T := T) M L Γ (Ty.up _ es.hΓ (Ty.down _ hd2 f2)) (tupleCodes dn' Γ es.hΓ es.hF (Term.sel de k 2 (Found.view ⟨de, nP, h2⟩ teT)) 0) := by
        have e : Ty.up (.tuple Γ) es.hΓ (Ty.down _ hd2 f2) = f2 := Ty.up_down _ hd2 f2
        rw [e]; exact hσe
      have hΓe := notFn_of_holdsFns es.hF
      have hic : Smt.Rel (T := T) M L si (Ty.up _ hd1 (Ty.down _ hd1 f1)) ic := by
        rw [Ty.up_down]; exact (rel_ofSorted? g3 _).2 (by rw [hsel 1 v1 rfl]; exact hv1)
      have hte2 : (Ty.tuple [si, responseTy so none]).isStructureFree = true := by
        simp [Ty.isStructureFree, Ty.isStructureFrees, hd1, hans]
      have hargs2 : Smt.Rels M L [si, responseTy so none]
          (Ty.up (.tuple [si, responseTy so none]) hte2 (Ty.down _ hd1 f1, value, ())) (ic, vc, ()) :=
        rels2 hd1 hans hte2 hic hvc
      have hnf2 : ∀ t ∈ [si, responseTy so none], t.isFn = false := by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact ofSorted_notFn g3
        · exact ofSorted_notFn h6
      have e3a := (es.code_exact hσe' hΓe g4).1
      have e3b := fun hce => es.app_exact hσe' hΓe g4 hce hnf2 _ _ hargs2 g5
      refine ⟨?_, fun hc3 => ?_⟩
      · rw [holds_andT]
        simp only [Ensures.fn, Ensures.get?, ensuresFits]
        exact ⟨fun ⟨a, b⟩ => ⟨e3a.1 a, (e3b a).1 b⟩, fun ⟨a, b⟩ => ⟨e3a.2 a, (e3b (e3a.2 a)).2 b⟩⟩
      · rw [holds_andT] at hc3
        have hrs := es.code_rel hσe' g4 hc3.1 _ _ hargs2 _ ce' g5 hc3.2
        erw [Ty.up_fn _ Ty.bool _ hte2 rfl] at hrs
        exact congrArg Val.toBool hrs
  have hrem : PendingRel L (sh0 :: rest) ((slotsTerm (L.dtOf (pendingTable (sh0 :: rest))) dt (filterSlots (slotsOf (L.dtOf (pendingTable (sh0 :: rest))) dt n [L.sort (.dsl .fresh []), L.sort (pendingEntry (sh0 :: rest))] S.pending)
      (keepQs .eq toT (slotsOf (L.dtOf (pendingTable (sh0 :: rest))) dt n [L.sort (.dsl .fresh []), L.sort (pendingEntry (sh0 :: rest))] S.pending)))).denote M) (s.pending.filter (·.id != to)) := by
    have ha := keep_aligned (L := L) (k := .dsl .fresh []) (w := pendingEntry (sh0 :: rest)) (eqOk_eq rfl) (to : Nat) toT hto hS hh
    obtain ⟨sv', hS', hh', hsnd⟩ := filterSlots_den ha
    have hl' : sv'.length = n := by rw [← hl]; simpa using congrArg List.length hsnd
    have hw' : ∀ p ∈ sv', p.2.length = 2 := fun p hp' => by
      have : p.2 ∈ sv.map (·.2) := hsnd ▸ List.mem_map_of_mem hp'
      obtain ⟨q, hq, e⟩ := List.mem_map.1 this
      rw [← e]; exact hw q hq
    let Q := fun (e : (Ty.dsl .fresh []).den T × (pendingEntry (sh0 :: rest)).den T) =>
      !((Ty.dsl .fresh []).deq T (to : Nat) e.1 || (Ty.dsl .fresh []).deq T e.1 (to : Nat))
    let tbl' : (pendingTable (sh0 :: rest)).den T := ⟨tbl.1.filter Q, tbl.2.filter Q⟩
    have hrel := table_mk (x := tbl') h1 hS' hl' hw' (hperm.filter _) hh'
    refine ⟨tbl', hrel, ?_⟩
    exact (List.Perm.of_eq (filter_pendingList (sh0 :: rest) to tbl.1)).trans (hlist.filter _)
  let s' : State v := s.filterPending (·.id != to)
  have hinv' : Step.PendingInv P s' := hsinv.filterPending _
  refine ⟨?_, fun hc => ?_⟩
  · have hdom : (∀ p, s.pending.find? (·.id == to) = some p → responseFits L.count L.written (sh0 :: rest) s p to ⟨_, value⟩) ↔
        responseFits L.count L.written (sh0 :: rest) s (sh.pending to (f0, f1, f2, f3, ())) to ⟨_, value⟩ :=
      ⟨fun h => h _ hfind, fun h p hp => by rw [hfind] at hp; cases hp; exact h⟩
    rw [hdom]
    show _ ↔ responseFits L.count L.written (sh0 :: rest) s (sh.pending to (f0, f1, f2, f3, ())) to
      ⟨responseTy (sh.pending to (f0, f1, f2, f3, ())).request.result (sh.pending to (f0, f1, f2, f3, ())).request.rejection,
        value⟩
    simp only [responseFits, Ty_same_rfl]
    rw [hOA]
    rw [hEns, hValR, hholds]
    have e45 : Holds M c1 → Holds M c2 → Holds M c3 →
        (Holds M (.ite holds (andT c4 cf) tt) ↔
        (ensuresHolds (sh.ensures.fn (Ty.down _ hd2 f2)).get? (Ty.down _ hd1 f1) value = true →
          eventsFit L.count (s.filterPending (·.id != to))
              ((sh.onResponse.fn (Ty.down _ hd3 f3)).fn (value, ())) ∧
            finishFits L.count L.written (sh0 :: rest) (Step.applyEvents
              { state := s.filterPending (·.id != to) }
              ((sh.onResponse.fn (Ty.down _ hd3 f3)).fn (value, ()))))) := by
      intro hc1 hc2 hc3
      obtain ⟨svl, hSl, hhl⟩ := OA.2.2 hc1 hc2
      rw [holds_ite_tt (hens.2 hc3)]
      refine imp_congr_right fun _ => ?_
      rw [holds_andT]
      let evL := (sh.onResponse.fn (Ty.down _ hd3 f3)).fn (value, ())
      let sA := (Step.reactAll s' evL).1
      have e4 : Holds M c4 ↔ eventsFit L.count s' evL :=
        (events_encode chk hshs hshp happ hca senv _ svl hSl _ hhl s' hR.now hR.data hR.machines h12).1
      have ef : Holds M c4 → (Holds M cf ↔ finishFits L.count L.written (sh0 :: rest) (Step.applyEvents { state := s' } evL)) :=
        fun hc4 => (finish_encode chk hshs hshp happ hca hinv hci senv s
          { state := s' } rfl hR.now hrem (loop_acc chk hshs hshp happ hca senv
            { state := s' } hR.now hSl hhl hR.data hR.machines hR.nextId (q := .int 0) (q0 := 0) rfl hR.fresh h12 hc4) (applyEvents_ok chk.sites chk.reach _ rfl hinv' _) J hJl hJr
          (hJ _) h12' hcfx).1
      constructor
      · rintro ⟨hc4, hcf⟩
        exact ⟨e4.1 hc4, (ef hc4).1 hcf⟩
      · rintro ⟨p4, pf⟩
        have hc4 := e4.2 p4
        exact ⟨hc4, (ef hc4).2 pf⟩
    rw [holds_andT, holds_andT, holds_andT]
    constructor
    · rintro ⟨hc1, hc2, hc3, hc45⟩
      exact ⟨OA.1.1 hc1, (OA.2.1 hc1).1 hc2, hens.1.1 hc3, (e45 hc1 hc2 hc3).1 hc45⟩
    · rintro ⟨p1, p2, p3, p45⟩
      have hc1 := OA.1.2 p1
      have hc2 := (OA.2.1 hc1).2 p2
      have hc3 := hens.1.2 p3
      exact ⟨hc1, hc2, hc3, (e45 hc1 hc2 hc3).2 p45⟩
  · rw [holds_andT, holds_andT, holds_andT] at hc
    obtain ⟨hc1, hc2, hc3, hc45⟩ := hc
    obtain ⟨svl, hSl, hhl⟩ := OA.2.2 hc1 hc2
    rw [← hOA] at hhl
    have hbroken : (holds.denote M).toBool = (sh.pending to (f0, f1, f2, f3, ())).request.holds value := by
      rw [hholds]; exact hens.2 hc3
    have hstep : step v s (.response to ⟨_, value⟩) = if (sh.pending to (f0, f1, f2, f3, ())).request.holds value then
          Step.finish s (Step.applyEvents { state := s.filterPending (·.id != to) }
            ((sh.pending to (f0, f1, f2, f3, ())).request.onResponse.fn (value, ())))
        else ⟨s, .halted (.notEnabled .responseBreaks), [], []⟩ := by
      have e : (responseTy sh.result sh.rejection).same
          (responseTy (sh.pending to (f0, f1, f2, f3, ())).request.result (sh.pending to (f0, f1, f2, f3, ())).request.rejection) = some ⟨rfl⟩ :=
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
        Holds M cf ∧ AccRel M L (sh0 :: rest) { state := s' } oe S.fresh 0
          (.ok (Step.applyEvents { state := s' } ((sh.pending to (f0, f1, f2, f3, ())).request.onResponse.fn (value, ())))) := by
      intro hb
      obtain ⟨hc4, hcf⟩ : Holds M c4 ∧ Holds M cf := by
        have := (holds_ite _ _ _).1 hc45; rw [hbroken, hb] at this
        simpa [holds_andT] using this
      have hdone := loop_acc chk hshs hshp happ hca senv
        { state := s' } hR.now hSl hhl hR.data hR.machines hR.nextId (q := .int 0) (q0 := 0) rfl hR.fresh h12 hc4
      exact ⟨hcf, hdone⟩
    refine ⟨?_, fun p hp h hhold => ?_⟩
    · have hr : r = _ := hstep
      rw [ResponseOut.Rel, hr, hbroken]
      cases hb : (sh.pending to (f0, f1, f2, f3, ())).request.holds value with
      | false => rfl
      | true =>
      simp only [ite_true]
      obtain ⟨hcf, hdone⟩ := hnil hb
      exact (finish_encode chk hshs hshp happ hca hinv hci senv s
        { state := s' } rfl hR.now hrem hdone (applyEvents_ok chk.sites chk.reach _ rfl hinv' _) J hJl hJr
        (hJ _) h12' hcfx).2 hcf
    · rw [hfind] at hp
      cases hp
      exact (hnil hhold).2.queueCoded rfl _ rfl

end

end Tazuna.Smt
