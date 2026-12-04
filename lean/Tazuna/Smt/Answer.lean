import Tazuna.Smt.Finish

/-! `step_encode` for an answer. The answer names the pending request by its wire id `to`; the pending table's slot that holds
`to` holds the request as an entry of one shape, so the step runs that shape's sites at the captured values the entry
holds: its query's `ensures` on the input and the answer, then its `on_answer`, whose events run through the events
loop (machines and reactions react) before the step ends (`encodeFinish`). The request leaves the table. An answer
that names no request of a shape with its type is refused (`answer_unmatched`), so the two cases
cover every answer of a given type. -/

namespace Tazuna.Smt

open Tazuna.Ir

variable {T : List Ir.TypeDecl}

section
variable {M : Model} {L : Layout}

theorem slot_at {ss : List SmtSort} : {S : List (Slot ss)} → {sv : List (Bool × List Val)} → SlotsDen M S sv → (j : Nat) →
    {f : TTerm .bool} → {xs : SlotItems ss} → S[j]? = some (f, xs) → ∃ b, (b, Term.denotes M xs.raws) ∈ sv ∧ f.raw.denote M = .bool b
  | [], [], _, _, _, _, h => by simp at h
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hxs, hS⟩, 0, _, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨b, by simp [hxs], hf⟩
  | _ :: S, _ :: sv, ⟨_, _, hS⟩, j + 1, _, _, h => by
    obtain ⟨b, hb, hf⟩ := slot_at hS j (by simpa using h)
    exact ⟨b, by simp [hb], hf⟩
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => h.elim

theorem relAlts_pending {e : Ty} {d : Nat} (id : Nat) : (shs : List (PendingShape e)) → (k0 : Nat) →
    (x : Ty.alts (shs.map PendingShape.fields)) → (w : Val) → RelAlts L d k0 (shs.map PendingShape.fields) x w →
    ∃ j sh fx vals, shs[j]? = some sh ∧ w = .ctor d (k0 + j) vals ∧ RelVs L sh.fields fx vals ∧
      pendingOf shs id x = sh.pending id fx
  | sh :: _, k0, .inl fx, _, ⟨vals, e, h⟩ => ⟨0, sh, fx, vals, rfl, by simpa using e, h, rfl⟩
  | _ :: shs, k0, .inr y, w, h => by
    obtain ⟨j, sh, fx, vals, hj, e, h, hp⟩ := relAlts_pending id shs (k0 + 1) y w h
    exact ⟨j + 1, sh, fx, vals, by simpa using hj, by rw [e]; congr 1; omega, h, hp⟩

/-- Finding a request by its wire id does not read the order of requests whose wire ids are distinct. -/
theorem find?_perm_ids {e : Ty} {l l' : List (Step.Pending e)} (h : l.Perm l') (hnd : (l.map (·.id)).Nodup)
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

theorem find_pending {e : Ty} (shs : List (PendingShape e)) :
    (tbl : List (Nat × Ty.alts (shs.map PendingShape.fields))) →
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

theorem down_tuple (t : Ty) (ts : List Ty) (h : (Ty.tuple (t :: ts)).isData = true) (ht : t.isData = true)
    (hts : (Ty.tuple ts).isData = true) (x : Ty.dens (t :: ts)) :
    Ty.down (.tuple (t :: ts)) h x = (Ty.down t ht x.1, Ty.down (.tuple ts) hts x.2) := by
  have hu := Ty.up_tuple t ts h ht hts (Ty.down (.tuple (t :: ts)) h x)
  erw [Ty.up_down] at hu
  have e1 : x.1 = Ty.up t ht (Ty.down (.tuple (t :: ts)) h x).1 := congrArg Prod.fst hu
  have e2 : x.2 = Ty.up (.tuple ts) hts (Ty.down (.tuple (t :: ts)) h x).2 := congrArg Prod.snd hu
  rw [e1, e2]; erw [Ty.down_up, Ty.down_up]; rfl

end

section
variable (L : Layout) {v : ServiceV}

/-- The rules a query's `ensures` keeps for an answer, from the entry's input and captured values, with their
condition; a command's answers keep none. -/
def ensuresTerms {e : Ty} (R : RulesD L) (sh : PendingShape e) (hi : sh.input.termCoded = true)
    (E : Found L (.tuple sh.ensuresΓ)) (de k : Nat) (entry : TTerm (.dt de))
    (vc : Code L (answerTy sh.output sh.rejection)) : Except EncodeGap (List (String × TTerm .bool) × TTerm .bool) :=
  match sh.ensures.get? with
  | none => pure ([], tt)
  | some ⟨Γ, es⟩ => do
    let σe := tupleCodes E.d Γ es.hΓ es.hF (.sel de k 2 entry) 0
    let ic := Code.ofSorted sh.input (.sel de k 1 entry) hi
    let (oe, c) ← es.code L σe
    let (rs, c') ← oe (ic, vc, ())
    pure (← ruleTerms L R rs, andT c c')

/-- Whether no slot holds the request `to` names as an entry of a shape whose answers have the type `t`. -/
def answerUnmatchedT {shs : List (PendingShape v.event)} (senv : StepEnv L shs) (t : Ty) (pending : TTerm (L.sort (pendingTable shs))) (to : TTerm .int) : TTerm .bool :=
  let typed := (List.range shs.length).filter fun k => match shs[k]? with
    | some sh => (Ty.same (answerTy sh.output sh.rejection) t).isSome
    | none => false
  allT ((pendingSlotsOf L shs (L.dtOf (pendingTable shs)) senv.dtT senv.nT pending).map fun s =>
    .not (.and s.flag (.and (.eq s.id to) (anyT (typed.map fun k => .is senv.dP k (Found.view ⟨senv.dP, senv.nP, senv.hPE⟩ s.entry))))))

end

section
variable {M : Model} {L : Layout} {v : ServiceV}

theorem filter_pendingList (shs : List (PendingShape v.event)) (to : Nat)
    (xs : List (Nat × Ty.alts (shs.map PendingShape.fields))) :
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
    ∃ q ∈ S, q.1.raw.denote M = .bool p.1 ∧ Term.denotes M q.2.raws = p.2
  | [], [], _, _, hp => by simp at hp
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hxs, hS⟩, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨(f, xs), by simp, hf, hxs⟩
    · obtain ⟨q, hq, h⟩ := slot_mem hS p hp; exact ⟨q, by simp [hq], h⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

/-- Where the term holds, the request the wire id names, if any, has answers of another type than `t`. -/
theorem unmatched_types (s : State v) {shs : List (PendingShape v.event)} (to : Nat) (t : Ty)
    {pending : TTerm (L.sort (pendingTable shs))} {toT : TTerm .int} (hpend : PendingRel L shs (pending.raw.denote M) s.pending)
    (hto : toT.raw.denote M = .int (Int.ofNat to)) (senv : StepEnv L shs) (hu : Holds M (answerUnmatchedT L senv t pending toT)) (p : Step.Pending v.event) (hf : s.pending.find? (·.id == to) = some p) :
    Ty.same t (answerTy p.request.output p.request.rejection) = none := by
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
  simp only [PendingSlot.slot, SlotItems.raws, Term.denotes, List.cons.injEq, and_true] at hxs2 hf1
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
  cases hsame : Ty.same t (answerTy (sh'.pending y1 fx).request.output (sh'.pending y1 fx).request.rejection) with
  | none => rfl
  | some e =>
    exfalso
    obtain ⟨heq⟩ := e
    have hlt : j' < (sh0 :: rest).length := (List.getElem?_eq_some_iff.1 hj').1
    have htyped : j' ∈ (List.range (sh0 :: rest).length).filter fun k => match (sh0 :: rest)[k]? with
        | some sh => (Ty.same (answerTy sh.output sh.rejection) t).isSome
        | none => false := by
      subst heq
      simp only [List.mem_filter, List.mem_range, hlt, hj', true_and]
      exact Ty_same_self _
    have hX : Holds M (f.and ((tk.eq toT).and (anyT (((List.range (sh0 :: rest).length).filter fun k =>
        match (sh0 :: rest)[k]? with
        | some sh => (Ty.same (answerTy sh.output sh.rejection) t).isSome
        | none => false).map fun k => TTerm.is senv.dP k (Found.view ⟨senv.dP, senv.nP, senv.hPE⟩ te))))) := by
      rw [holds_and, holds_and]
      refine ⟨by simp [Holds, hf1, Val.toBool], ?_, ?_⟩
      · simp only [Holds, TTerm.raw, Term.denote, htk, hzk, hto, hkey, Val.toBool]
        show Val.beq (.int _) (.int _) = true
        simp [Val.beq]
      · simp only [Holds]; rw [anyT_denote]
        rw [Nat.zero_add] at hzv'
        refine List.any_eq_true.2 ⟨TTerm.is senv.dP j' (Found.view ⟨senv.dP, senv.nP, senv.hPE⟩ te), List.mem_map_of_mem htyped, ?_⟩
        simp [Term.denote, Found.view, hte, hzv', Val.toBool]
    have hX' : (Term.denote M _).toBool = true := hX
    have hs' : (Val.bool !(Term.denote M _).toBool).toBool = true := hslot
    rw [hX'] at hs'
    simp [Val.toBool] at hs'

/-- `step_encode` for an answer that names no request of a shape whose answers have its type: wherever the term holds, the step
is refused as unmatched, whatever the records. -/
theorem answer_unmatched (s : State v) {shs : List (PendingShape v.event)} (to : Nat) (t : Ty) (value : t.den0)
    {pending : TTerm (L.sort (pendingTable shs))} {toT : TTerm .int} (hpend : PendingRel L shs (pending.raw.denote M) s.pending)
    (hto : toT.raw.denote M = .int (Int.ofNat to)) (senv : StepEnv L shs) (hu : Holds M (answerUnmatchedT L senv t pending toT)) :
    step T v s (.answer to ⟨t, value⟩) = ⟨s, .halted (.refused .unmatched), [], []⟩ := by
  exact Step.step_unmatched T fun p hf => unmatched_types s to t hpend hto senv hu p hf

end

section
variable {v : ServiceV}

/-- Whether a query's `ensures`, if any, fits as a source and at the input and the answer. -/
def ensuresFits (S : Ty → Nat) {i a : Ty} : Option (Fun (Ty.fn [i, a] Ty.rules)) → i.den0 → a.den0 → Prop
  | none, _, _ => True
  | some f, x, y => (f.fits S).1 ∧ f.appFits S (x, y, ())

end

/-- The terms of an answer step at one slot: whether the slot holds the request `to` names as an entry of the shape,
the `ensures` rules, and the step's end from the pending table without the request. -/
structure AnswerOut (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) where
  hit : TTerm .bool
  rules : List (String × TTerm .bool)
  finish : FinishOut L v shs

section
variable (L : Layout) (T : List TypeDecl) {v : ServiceV}

/-- An answer step's terms at slot `j` for requests of the shape `sh`, the `k`-th of `shs` and its condition, from the service's end codes and the terms of the state, the wire id the answer names and the
answer. -/
theorem answerTy_termCoded {o : Ty} (h : o.termCoded = true) : (j : Option Ty) → (answerTy o j).termCoded = true
  | some _ => rfl
  | none => h

def encodeAnswer (P : List AnySite) (live : Option (List SiteId)) (shs : List (PendingShape v.event)) (k : Nat) (sh : PendingShape v.event)
    (hm : sh ∈ shs) (hsh : sh.input.termCoded = true ∧ sh.output.termCoded = true)
    (senv : ServiceEnv L v shs) (j : Fin senv.nT) (fin : ServiceCode L v) (S : SymState L v shs) (to : TTerm .int) (value : TTerm (L.sort (answerTy sh.output sh.rejection))) :
    Except EncodeGap (Encoded (AnswerOut L v shs)) := do
  let PE : Found L (pendingEntry shs) := ⟨senv.dP, senv.nP, senv.hPE⟩
  let de := PE.d
  let PS := slotsOf (L.dtOf (pendingTable shs)) senv.dtT senv.nT [L.sort (.dsl .fresh []), L.sort (pendingEntry shs)] S.pending
  let sl := pendingSlotAt L shs (L.dtOf (pendingTable shs)) senv.dtT j S.pending
  let entry := PE.view sl.entry
  let hit := TTerm.and sl.flag (.and (.eq sl.id to) (.is de k entry))
  let σa := tupleCodes (senv.answerΓs sh hm).d sh.answerΓ sh.onAnswer.hΓ sh.onAnswer.hF (.sel de k 3 entry) 0
  let vc := Code.ofSorted (answerTy sh.output sh.rejection) value (answerTy_termCoded hsh.2 _)
  let (evs, c1, c2) ← encodeOnAnswer L senv.events sh.onAnswer σa vc
  let (rules, c3) ← ensuresTerms L senv.rules sh hsh.1 (senv.ensuresΓs sh hm) de k entry vc
  let (o, c4) ← encodeEvents L T v shs senv fin.apply S.now evs S.records S.machines S.nextId (.int 0)
  let ⟨fo, cf⟩ ← encodeFinish L T P live v shs senv fin.apply fin.invariants S.now S.fresh
    (slotsTerm (L.dtOf (pendingTable shs)) senv.dtT (filterSlots PS (keepQs .eq to PS))) o
  pure ⟨⟨hit, rules, fo⟩,
    .ite hit (andT c1 (andT c2 (andT c3 (.ite (allT (rules.map (·.2))) (andT c4 cf) tt)))) tt⟩

end

section
variable {v : ServiceV}

/-- Whether what an answer step applies fits, for the pending request `p` the answer names by `to` and the answer `a`
of `p`'s type: the request's `on_answer` source and its application to the answer, a query's `ensures` source and
its application to the input and the answer, and, where those rules hold, the events' applications in turn on the
state without the request (`eventsFit`) and the step's end (`finishFits`). An answer of another type applies
nothing. -/
def answerFits (S : Ty → Nat) (w : Written) (T : List TypeDecl) (shs : List (PendingShape v.event)) (s : State v)
    (p : Step.Pending v.event) (to : Nat) (a : (t : Ty) × t.den0) : Prop :=
  match Ty.same a.1 (answerTy p.request.output p.request.rejection) with
  | none => True
  | some ⟨h⟩ =>
    let evs := p.request.onAnswer.fn (h ▸ a.2, ())
    (p.request.onAnswer.fits S).1 ∧ p.request.onAnswer.appFits S (h ▸ a.2, ()) ∧
      ensuresFits S p.request.ensures.get? p.request.value (h ▸ a.2) ∧
      (Step.broken (p.request.holds (h ▸ a.2)) = [] →
        eventsFit S T (s.filterPending (·.id != to)) evs ∧
          finishFits S w T shs (Step.applyEvents T { state := s.filterPending (·.id != to) } evs))

end

section
variable {M : Model} {L : Layout} {T : List TypeDecl} {v : ServiceV}

/-- What an answer's terms say of its result `r` from the state `s`, for the answer to the wire id `to`. -/
def AnswerOut.Rel (M : Model) (L : Layout) (T : List TypeDecl) {v : ServiceV} (shs : List (PendingShape v.event))
    (s : State v) (to : Nat) (o : AnswerOut L v shs) (r : Result v) : Prop :=
  match brokenIn M o.rules with
  | n :: ns => r = ⟨s, .halted (.refused (.answerBreaks (n :: ns))), [], []⟩
  | [] => Finished M L T shs o.finish s { state := s.filterPending (·.id != to) } r

/-- An answer at the slot `j` and the shape `sh`: where the codes' conditions hold and the slot holds the request the
answer names, the condition holds exactly when what the step applies for that request fits (`answerFits`); wherever
it holds, a broken `ensures` rule makes the answer Invalid, and otherwise the request leaves the pending table, the
events of `on_answer` run through the events loop and the step ends as its end terms say (`Finished`), the cascade
it starts waiting only on own effects the own slots code. -/
theorem answer_encode {P : List AnySite} (chk : Checked P T v)
    {shs : List (PendingShape v.event)} (hshs : ∀ sh ∈ shs, sh.InSites P) (hshp : ShapesHold shs v.declared)
    (s : State v) (hsinv : Step.PendingInv P s)
    {k : Nat} {sh : PendingShape v.event} (hk : shs[k]? = some sh)
    (to : Nat) (value : (answerTy sh.output sh.rejection).den0)
    {fin : ServiceCode L v} (hfin : ServiceCode.of L v = .ok fin) (hcf : Holds M fin.fits)
    (senv : ServiceEnv L v shs) (j : Fin senv.nT)
    {S : SymState L v shs} (hR : StateRel M L T shs S s) {toT : TTerm .int} {valT : TTerm (L.sort _)} (hto : toT.raw.denote M = .int (Int.ofNat to))
    (hans : (answerTy sh.output sh.rejection).isData = true)
    (hval : RelV L _ (Ty.up _ hans value) (valT.raw.denote M))
    {o : AnswerOut L v shs} {cond : TTerm .bool}
    {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn T b o = .ok b' → J b')
    (hJ : ∀ (env : (Ty.tuple sh.answerΓ).den0) a1,
      Step.applyEvents T { state := s.filterPending (·.id != to) }
        ((sh.onAnswer.fn env).fn (value, ())) = .ok a1 → J a1)
    {hm : sh ∈ shs} {hsh : sh.input.termCoded = true ∧ sh.output.termCoded = true}
    (henc : encodeAnswer L T P live shs k sh hm hsh senv j fin S toT valT =
      .ok ⟨o, cond⟩) (hcfx : SitesFit L P v) :
    let r := step T v s (.answer to ⟨_, value⟩)
    (Holds M cond ↔ (Holds M o.hit →
      ∀ p, s.pending.find? (·.id == to) = some p → answerFits L.count L.written T shs s p to ⟨_, value⟩)) ∧
    (Holds M cond → Holds M o.hit → o.Rel M L T shs s to r ∧
      ∀ p, s.pending.find? (·.id == to) = some p →
        ∀ h : answerTy sh.output sh.rejection = answerTy p.request.output p.request.rejection,
        Step.broken (p.request.holds (h ▸ value)) = [] → ∀ a,
        Step.applyEvents T { state := s.filterPending (·.id != to) }
          (p.request.onAnswer.fn (h ▸ value, ())) = .ok a → QueueCoded L a) := by
  intro r
  obtain ⟨apply, ca, inv, ci⟩ := fin
  obtain ⟨happ, hinv⟩ := ServiceCode.of_ok hfin
  obtain ⟨hca, hci⟩ := (holds_andT _ _).1 hcf
  unfold encodeAnswer at henc
  generalize senv.answerΓs sh hm = A at henc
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
  obtain ⟨⟨rules, c3⟩, h9, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨oe, c4⟩, h12, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨fo, cf⟩, h12', henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  refine holds_ite_split fun hhit => ?_
  have v.event_data : v.event.isData = true := by
    have := sh.onAnswer.ht; simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true] at this; exact this.2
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
  simp only [SlotItems.raws, Term.denotes, List.cons.injEq, and_true] at hxs
  obtain ⟨htk, hte⟩ := hxs
  have hkey : (y.1 : Nat) = to := by
    have e := Val.eq_of_beq _ _ (by simp only [Holds, TTerm.raw, Term.denote, Val.toBool] at hheq; exact hheq)
    change zk = Val.int (Int.ofNat y.1) at hzk
    rw [htk, hzk, hto] at e
    exact Int.ofNat.inj (Val.int.inj e)
  obtain ⟨d', n', hf', hra⟩ := hzv
  have hde := find_det hf' h2
  subst d'
  obtain ⟨j', sh', fx, vals, hj', hzv', hfx, hpo⟩ := relAlts_pending (L := L) to (sh0 :: rest) 0 y.2 zv hra
  have hjk : j' = k := by
    have := hhis
    simp only [Holds, TTerm.raw] at this
    erw [Found.raw_view] at this
    simp only [Term.denote, hte, hzv', Val.toBool, beq_self_eq_true, Bool.true_and, beq_iff_eq] at this
    omega
  subst j'
  rw [hk] at hj'
  cases hj'
  have hfind : s.pending.find? (·.id == to) = some (sh.pending to fx) := by
    rw [find?_perm_ids hlist (pendingList_nodup _ tbl), ← hpo, ← hkey]
    exact find_pending (sh0 :: rest) tbl.1 tbl.2 y (hperm.mem_iff.1 hy)
  obtain ⟨f0, f1, f2, f3, ⟨⟩⟩ := fx
  obtain ⟨v0, vs0, rfl, -, v1, vs1, rfl, hv1, v2, vs2, rfl, hv2, v3, vs3, rfl, hv3, rfl⟩ := hfx
  have hsel (i : Nat) (w : Val) (hw : [v0, v1, v2, v3][i]? = some w) : (Term.sel de k i teT.raw).denote M = w := by
    rw [Nat.zero_add] at hzv'
    rw [sel_ctor _ (hte.trans hzv'), hw]; rfl
  have hd0 : (Ty.tuple sh.ks).isData = true := sh.hks
  have hdata := sh.hfields
  simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true, Bool.and_true] at hdata
  obtain ⟨hd1, hd2, hd3⟩ := hdata
  replace hd2 : (Ty.tuple sh.ensuresΓ).isData = true := hd2
  replace hd3 : (Ty.tuple sh.answerΓ).isData = true := hd3
  have hdown : Ty.down (.tuple sh.fields) sh.hdata (f0, f1, f2, f3, ()) =
      (Ty.down _ hd0 f0, Ty.down _ hd1 f1, Ty.down _ hd2 f2, Ty.down _ hd3 f3, ()) := by
    simp only [PendingShape.fields, RequestShape.fields]
    have e2 : (Ty.tuple [Ty.tuple sh.ensuresΓ, Ty.tuple sh.answerΓ]).isData = true := by
      simp only [Ty.isData, Ty.isDatas] at hd2 hd3 ⊢; simp [hd2, hd3]
    have e1 : (Ty.tuple [sh.input, Ty.tuple sh.ensuresΓ, Ty.tuple sh.answerΓ]).isData = true := by
      simp only [Ty.isData, Ty.isDatas] at hd1 hd2 hd3 ⊢; simp [hd1, hd2, hd3]
    have e3 : (Ty.tuple [Ty.tuple sh.answerΓ]).isData = true := by
      simp only [Ty.isData, Ty.isDatas] at hd3 ⊢; simp [hd3]
    erw [down_tuple _ _ _ hd0 e1, down_tuple _ _ _ hd1 e2, down_tuple _ _ _ hd2 e3, down_tuple _ _ _ hd3 rfl]
    rfl
  have hY1 : (Ty.down (.tuple sh.fields) sh.hdata (f0, f1, f2, f3, ())).2.1 = Ty.down _ hd1 f1 := by rw [hdown]
  have hY2 : (Ty.down (.tuple sh.fields) sh.hdata (f0, f1, f2, f3, ())).2.2.1 = Ty.down _ hd2 f2 := by rw [hdown]
  have hY3 : (Ty.down (.tuple sh.fields) sh.hdata (f0, f1, f2, f3, ())).2.2.2.1 = Ty.down _ hd3 f3 := by rw [hdown]
  obtain ⟨da', na', vals3, hfa, hv3e, hrel3⟩ := hv3
  obtain rfl := find_det hfa h4
  have hσa : Rels M L sh.answerΓ f3 (tupleCodes da' sh.answerΓ sh.onAnswer.hΓ sh.onAnswer.hF (TTerm.sel de k 3 (Found.view ⟨de, nP, h2⟩ teT)) 0) :=
    tupleCodes_rels sh.answerΓ _ _ [] vals3 f3 (by simp only [TTerm.raw]; erw [Found.raw_view]; rw [hsel 3 v3 rfl, hv3e]; rfl) hrel3
  generalize hvcE : Code.ofSorted (L := L) (answerTy sh.output sh.rejection) valT (answerTy_termCoded hsh.2 _) = vc at h7 h9
  have h6 : Code.ofSorted? (L := L) _ valT = some vc := by rw [← hvcE]; exact Code.ofSorted?_some
  have hvc : Smt.Rel M L _ (Ty.up _ hans value) vc := (rel_ofSorted? h6 _).2 hval
  have hOA : (sh.pending to (f0, f1, f2, f3, ())).request.onAnswer = sh.onAnswer.fn (Ty.down _ hd3 f3) := by
    show sh.onAnswer.fn _ = _; rw [hY3]
  have OA := onAnswer_slots senv.events sh.onAnswer (env := Ty.down _ hd3 f3) (by rw [Ty.up_down]; exact hσa)
    (notFn_of_holdsFns sh.onAnswer.hF) v.event_data hans (ofSorted_notFn h6) hvc h7
  have hEns : (sh.pending to (f0, f1, f2, f3, ())).request.ensures = sh.ensures.fn (Ty.down _ hd2 f2) := by
    show Ensures.fn _ _ = _; rw [hY2]
  have hValR : (sh.pending to (f0, f1, f2, f3, ())).request.value = Ty.down _ hd1 f1 := hY1
  have hholds : (sh.pending to (f0, f1, f2, f3, ())).request.holds value =
      (ensuresRules (sh.ensures.fn (Ty.down _ hd2 f2)).get? (Ty.down _ hd1 f1) value) := by
    simp only [RequestV.holds, hEns, hValR]
    exact rfl
  have hens : (Holds M c3 ↔ ensuresFits L.count ((sh.ensures.fn (Ty.down _ hd2 f2)).get?) (Ty.down _ hd1 f1) value) ∧
      (Holds M c3 → brokenIn M rules = Step.broken (ensuresRules (sh.ensures.fn (Ty.down _ hd2 f2)).get? (Ty.down _ hd1 f1) value)) := by
    unfold ensuresTerms at h9
    have hsi := hsh.1
    revert hsi h9
    obtain ⟨⟨_, _, si, so, sj, ens, _, _, _⟩, _, _, _⟩ := sh
    intro h9 hsi
    cases ens with
    | command =>
      cases pure_ok.1 h9
      simp [Ensures.fn, Ensures.get?, ensuresRules, ensuresFits, brokenIn, TTerm.denote, Step.broken, holds_tt]
    | query es =>
      obtain ⟨Γ, es⟩ := es
      obtain ⟨⟨oe, ce⟩, g4, h9⟩ := bind_ok.1 h9
      obtain ⟨⟨rs, ce'⟩, g5, h9⟩ := bind_ok.1 h9
      obtain ⟨rl, g6, h9⟩ := bind_ok.1 h9
      cases pure_ok.1 h9
      obtain ⟨dn', nn', vals2, hfe, hv2e, hrel2⟩ := hv2
      obtain rfl := find_det hfe hE
      dsimp only [Found.view, TTerm.raw_cast] at g5
      generalize hicE : Code.ofSorted (L := L) si (.sel de k 1 (Found.view ⟨de, nP, h2⟩ teT)) hsi = ic at g5
      have g3 : Code.ofSorted? (L := L) si (.sel de k 1 (Found.view ⟨de, nP, h2⟩ teT)) = some ic := hicE ▸ Code.ofSorted?_some
      have hσe : Rels M L Γ f2 (tupleCodes dn' Γ es.hΓ es.hF (TTerm.sel de k 2 (Found.view ⟨de, nP, h2⟩ teT)) 0) :=
        tupleCodes_rels Γ _ _ [] vals2 f2 (by simp only [TTerm.raw]; erw [Found.raw_view]; rw [hsel 2 v2 rfl, hv2e]; rfl) hrel2
      have hσe' : Rels M L Γ (Ty.up _ es.hΓ (Ty.down _ hd2 f2)) (tupleCodes dn' Γ es.hΓ es.hF (TTerm.sel de k 2 (Found.view ⟨de, nP, h2⟩ teT)) 0) := by
        have e : Ty.up (.tuple Γ) es.hΓ (Ty.down _ hd2 f2) = f2 := Ty.up_down _ hd2 f2
        rw [e]; exact hσe
      have hΓe := notFn_of_holdsFns es.hF
      have hic : Smt.Rel M L si (Ty.up _ hd1 (Ty.down _ hd1 f1)) ic := by
        rw [Ty.up_down]; exact (rel_ofSorted? g3 _).2 (by simp only [TTerm.raw]; erw [Found.raw_view]; rw [hsel 1 v1 rfl]; exact hv1)
      have hte2 : (Ty.tuple [si, answerTy so none]).isData = true := by
        simp [Ty.isData, Ty.isDatas, hd1, hans]
      have hargs2 : Smt.Rels M L [si, answerTy so none]
          (Ty.up (.tuple [si, answerTy so none]) hte2 (Ty.down _ hd1 f1, value, ())) (ic, vc, ()) :=
        rels2 hd1 hans hte2 hic hvc
      have hnf2 : ∀ t ∈ [si, answerTy so none], t.isFn = false := by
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
        have hrs := es.code_rel hσe' g4 hc3.1 _ _ hargs2 rs ce' g5 hc3.2
        erw [Ty.up_fn _ Ty.rules _ hte2 rfl] at hrs
        rw [rules_broken g6 _ hrs]
        rfl
  have hrem : PendingRel L (sh0 :: rest) ((slotsTerm (L.dtOf (pendingTable (sh0 :: rest))) dt (filterSlots (slotsOf (L.dtOf (pendingTable (sh0 :: rest))) dt n [L.sort (.dsl .fresh []), L.sort (pendingEntry (sh0 :: rest))] S.pending)
      (keepQs .eq toT (slotsOf (L.dtOf (pendingTable (sh0 :: rest))) dt n [L.sort (.dsl .fresh []), L.sort (pendingEntry (sh0 :: rest))] S.pending)))).raw.denote M) (s.pending.filter (·.id != to)) := by
    have ha := keep_aligned (L := L) (k := .dsl .fresh []) (w := pendingEntry (sh0 :: rest)) (eqOk_eq rfl) (to : Nat) toT hto hS hh
    obtain ⟨sv', hS', hh', hsnd⟩ := filterSlots_den ha
    have hl' : sv'.length = n := by rw [← hl]; simpa using congrArg List.length hsnd
    have hw' : ∀ p ∈ sv', p.2.length = 2 := fun p hp' => by
      have : p.2 ∈ sv.map (·.2) := hsnd ▸ List.mem_map_of_mem hp'
      obtain ⟨q, hq, e⟩ := List.mem_map.1 this
      rw [← e]; exact hw q hq
    let Q := fun (e : (Ty.dsl .fresh []).den × (pendingEntry (sh0 :: rest)).den) =>
      !((Ty.dsl .fresh []).deq (to : Nat) e.1 || (Ty.dsl .fresh []).deq e.1 (to : Nat))
    let tbl' : (pendingTable (sh0 :: rest)).den := ⟨tbl.1.filter Q, tbl.2.filter Q⟩
    have hrel := table_mk (x := tbl') h1 hS' hl' hw' (hperm.filter _) hh'
    refine ⟨tbl', hrel, ?_⟩
    exact (List.Perm.of_eq (filter_pendingList (sh0 :: rest) to tbl.1)).trans (hlist.filter _)
  let s' : State v := s.filterPending (·.id != to)
  have hinv' : Step.PendingInv P s' := hsinv.filterPending _
  refine ⟨?_, fun hc => ?_⟩
  · have hdom : (∀ p, s.pending.find? (·.id == to) = some p → answerFits L.count L.written T (sh0 :: rest) s p to ⟨_, value⟩) ↔
        answerFits L.count L.written T (sh0 :: rest) s (sh.pending to (f0, f1, f2, f3, ())) to ⟨_, value⟩ :=
      ⟨fun h => h _ hfind, fun h p hp => by rw [hfind] at hp; cases hp; exact h⟩
    rw [hdom]
    show _ ↔ answerFits L.count L.written T (sh0 :: rest) s (sh.pending to (f0, f1, f2, f3, ())) to
      ⟨answerTy (sh.pending to (f0, f1, f2, f3, ())).request.output (sh.pending to (f0, f1, f2, f3, ())).request.rejection,
        value⟩
    simp only [answerFits, Ty_same_rfl]
    rw [hOA]
    rw [hEns, hValR, hholds]
    have e45 : Holds M c1 → Holds M c2 → Holds M c3 →
        (Holds M (.ite (allT (rules.map (·.2))) (andT c4 cf) tt) ↔
        (Step.broken (ensuresRules (sh.ensures.fn (Ty.down _ hd2 f2)).get? (Ty.down _ hd1 f1) value) = [] →
          eventsFit L.count T (s.filterPending (·.id != to))
              ((sh.onAnswer.fn (Ty.down _ hd3 f3)).fn (value, ())) ∧
            finishFits L.count L.written T (sh0 :: rest) (Step.applyEvents T
              { state := s.filterPending (·.id != to) }
              ((sh.onAnswer.fn (Ty.down _ hd3 f3)).fn (value, ()))))) := by
      intro hc1 hc2 hc3
      obtain ⟨svl, hSl, hhl⟩ := OA.2.2 hc1 hc2
      have hbroken := hens.2 hc3
      have hall : ((allT (rules.map (·.2))).raw.denote M).toBool = decide (Step.broken (ensuresRules (sh.ensures.fn (Ty.down _ hd2 f2)).get? (Ty.down _ hd1 f1) value) = []) := by
        rw [toBool_allT_rules, hbroken]
      rw [holds_ite_tt hall, decide_eq_true_iff]
      refine imp_congr_right fun _ => ?_
      rw [holds_andT]
      let evL := (sh.onAnswer.fn (Ty.down _ hd3 f3)).fn (value, ())
      let sA := (Step.reactAll T s' evL).1
      have e4 : Holds M c4 ↔ eventsFit L.count T s' evL :=
        (events_encode chk hshs hshp happ hca senv _ svl hSl _ hhl s' hR.now hR.records hR.machines h12).1
      have ef : Holds M c4 → (Holds M cf ↔ finishFits L.count L.written T (sh0 :: rest) (Step.applyEvents T { state := s' } evL)) :=
        fun hc4 => (finish_encode chk hshs hshp happ hca hinv hci senv s
          { state := s' } rfl hR.now hrem (loop_acc (T := T) chk hshs hshp happ hca senv
            { state := s' } hR.now hSl hhl hR.records hR.machines hR.nextId (q := .int 0) (q0 := 0) rfl hR.fresh h12 hc4) (applyEvents_ok chk.sites chk.reach _ rfl hinv' _) J hJl hJr
          (fun a1 h => hJ _ a1 h) h12' hcfx).1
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
    have hbroken : brokenIn M rules = Step.broken ((sh.pending to (f0, f1, f2, f3, ())).request.holds value) := by
      rw [hholds]; exact hens.2 hc3
    have hstep : step T v s (.answer to ⟨_, value⟩) = match Step.broken ((sh.pending to (f0, f1, f2, f3, ())).request.holds value) with
        | r :: rs => ⟨s, .halted (.refused (.answerBreaks (r :: rs))), [], []⟩
        | [] => Step.finish T s (Step.applyEvents T { state := s.filterPending (·.id != to) }
            ((sh.pending to (f0, f1, f2, f3, ())).request.onAnswer.fn (value, ()))) := by
      have e : (answerTy sh.output sh.rejection).same
          (answerTy (sh.pending to (f0, f1, f2, f3, ())).request.output (sh.pending to (f0, f1, f2, f3, ())).request.rejection) = some ⟨rfl⟩ :=
        Ty_same_rfl _
      have hb : Step.begin T s (.answer to ⟨_, value⟩) =
          match Step.broken ((sh.pending to (f0, f1, f2, f3, ())).request.holds value) with
          | r :: rs => .done (.refused (.answerBreaks (r :: rs)))
          | [] => .cascade (Step.applyEvents T { state := s.filterPending (·.id != to) }
              ((sh.pending to (f0, f1, f2, f3, ())).request.onAnswer.fn (value, ()))) := by
        simp only [Step.begin, hfind]
        rw [e]
        rfl
      show Step.Begun.finish T _ _ = _
      rw [hb]
      split <;> rfl
    have hnil : Step.broken ((sh.pending to (f0, f1, f2, f3, ())).request.holds value) = [] →
        Holds M cf ∧ AccRel M L T (sh0 :: rest) { state := s' } oe S.fresh 0
          (Step.applyEvents T { state := s' } ((sh.pending to (f0, f1, f2, f3, ())).request.onAnswer.fn (value, ()))) := by
      intro hb
      have hall : (allT (rules.map (·.2))).raw.denote M = .bool true := by
        rw [allT_denote]; exact congrArg Val.bool ((brokenIn_nil rules).1 (hbroken.trans hb))
      obtain ⟨hc4, hcf⟩ : Holds M c4 ∧ Holds M cf := by
        have := (holds_ite _ _ _).1 hc45; rw [hall] at this
        simpa [Val.toBool, holds_andT] using this
      have hdone := loop_acc (T := T) chk hshs hshp happ hca senv
        { state := s' } hR.now hSl hhl hR.records hR.machines hR.nextId (q := .int 0) (q0 := 0) rfl hR.fresh h12 hc4
      exact ⟨hcf, hdone⟩
    refine ⟨?_, fun p hp h hhold a happly => ?_⟩
    · have hr : r = _ := hstep
      rw [AnswerOut.Rel, hr, hbroken]
      cases hb : Step.broken ((sh.pending to (f0, f1, f2, f3, ())).request.holds value) with
      | cons n ns => rfl
      | nil =>
      simp only
      obtain ⟨hcf, hdone⟩ := hnil hb
      exact (finish_encode chk hshs hshp happ hca hinv hci senv s
        { state := s' } rfl hR.now hrem hdone (applyEvents_ok chk.sites chk.reach _ rfl hinv' _) J hJl hJr
        (fun a1 h => hJ _ a1 h) h12' hcfx).2 hcf
    · rw [hfind] at hp
      cases hp
      exact (hnil hhold).2.queueCoded rfl a happly

end

end Tazuna.Smt
