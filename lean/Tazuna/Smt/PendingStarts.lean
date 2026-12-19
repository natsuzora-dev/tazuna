import Tazuna.Smt.StepEnv
import Tazuna.Smt.Own
import Tazuna.Smt.EncodeExact
import Tazuna.Semantics.Start

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {v : ServiceV T}

abbrev startedBy (s : State v) (data : v.data.den0 T) (ev : v.event.den0 T) :
    List (Requester T × RequestV T v.event) :=
  s.machines.toSigma.flatMap fun sm => (Step.machineStep data s.now ev sm.1 sm.2).2

end

structure PendingSlot (L : Layout) (T : TypeTable) where
  flag : Tm .bool
  id : Tm .int
  entry : Tm (L.sort (pendingEntry T))

def PendingSlot.slot {L : Layout} (s : PendingSlot L T) :
    Slot [L.sort (.dsl .fresh []), L.sort (pendingEntry T)] := (s.flag, s.id, s.entry, ())

def gatePending {L : Layout} (f : Tm .bool) (S : List (PendingSlot L T)) : B (List (PendingSlot L T)) :=
  S.mapM fun s => do pure { s with flag := ← B.and f s.flag }

def pendingSlotAt (L : Layout) (T : TypeTable) (d dt i : Nat) (s : Tm (.dt d)) : B (PendingSlot L T) := do
  let x : Tm (.dt dt) ← B.sel d 0 i s
  pure ⟨← B.sel dt 0 0 x, ← B.sel dt 0 1 x, ← B.sel dt 0 2 x⟩

def pendingSlotsOf (L : Layout) (T : TypeTable) (d dt n : Nat) (s : Tm (.dt d)) : B (List (PendingSlot L T)) :=
  (List.range n).mapM fun i => pendingSlotAt L T d dt i s

/-- The slots `k ..< k + n` of the collection `s`, one read per index, mean its value's slots. -/
theorem slotsDen_of_range {X : TermTable} {M : SolverModel} {d dt : Nat} {ss : List SmtSort} {s : Tm (.dt d)} :
    (k n : Nat) → {S : List (Slot ss)} →
    Forall2 (fun i (sl : Slot ss) => ∀ b vs, M.sel d 0 i (X.den M s.id) = .ctor dt 0 (.bool b :: vs) →
      vs.length = ss.length → X.den M sl.1.id = .bool b ∧ sl.2.dens X M = vs) (List.range' k n) S →
    ∀ sv : List (Bool × List Val), sv.length = n → (∀ i (h : i < sv.length),
      M.sel d 0 (k + i) (X.den M s.id) = .ctor dt 0 (.bool sv[i].1 :: sv[i].2)) →
    (∀ p ∈ sv, p.2.length = ss.length) → SlotsDen X M S sv
  | _, 0, [], _, [], _, _, _ => trivial
  | k, n + 1, sl :: S, ⟨hsl, hS⟩, p :: sv, hl, hi, hw => by
    have e := hsl p.1 p.2 (by have := hi 0 (by simp); simpa using this) (hw p (by simp))
    exact ⟨e.1, e.2, slotsDen_of_range (k + 1) n hS sv (by simpa using hl) (fun i h => by
      have := hi (i + 1) (by simp; omega); rw [show k + (i + 1) = k + 1 + i by omega] at this; simpa using this)
      fun q hq => hw q (by simp [hq])⟩
  | _, 0, _ :: _, h, _, _, _, _ | _, _ + 1, [], h, _, _, _, _ => h.elim
  | _, 0, [], _, _ :: _, hl, _, _ | _, _ + 1, _ :: _, _, [], hl, _, _ => by simp at hl

theorem pendingSlotAt_made (L : Layout) (T : TypeTable) {d dt : Nat} {s : Tm (.dt d)} {st : Interning}
    (hs : s.Valid st.tab) (i : Nat) :
    Made st (pendingSlotAt L T d dt i s st) fun X p => (p.slot.1.Valid X ∧ p.slot.2.Valid X) ∧ ∀ M b vs,
      M.sel d 0 i (X.den M s.id) = .ctor dt 0 (.bool b :: vs) → vs.length = 2 →
      X.den M p.slot.1.id = .bool b ∧ p.slot.2.dens X M = vs := by
  simp only [pendingSlotAt]
  refine Made.bind' (B.sel_made (s := .dt dt) (k := 0) (j := i) hs) fun x st1 h1 hx => ?_
  have hx1 := (hx _ (TermTable.Le.refl _)).1
  refine Made.bind' (B.sel_made (s := .bool) (k := 0) (j := 0) hx1) fun f st2 h2 hf => ?_
  refine Made.bind' (B.sel_made (s := L.sort (.dsl .fresh [])) (k := 0) (j := 1) (hx1.le h2)) fun a st3 h3 ha => ?_
  refine Made.bind' (B.sel_made (s := L.sort (pendingEntry T)) (k := 0) (j := 2) (hx1.le (h2.trans h3)))
    fun c st4 h4 hc => Made.pure' fun X hX => ?_
  refine ⟨⟨(hf X (h3.trans (h4.trans hX))).1, (ha X (h4.trans hX)).1, (hc X hX).1, trivial⟩, fun M b vs he hl => ?_⟩
  have ex := (hx X (h2.trans (h3.trans (h4.trans hX)))).2 M
  rw [he] at ex
  match vs, hl with
  | [y, z], _ =>
    refine ⟨by show X.den M f.id = _; rw [(hf X (h3.trans (h4.trans hX))).2 M, ex]; simp, ?_⟩
    simp only [PendingSlot.slot, SlotItems.dens, (ha X (h4.trans hX)).2 M, (hc X hX).2 M, ex]
    simp

/-- The slot `i` of the pending table `w`: its flag, its request's id and its entry. -/
def pendingSlotV (M : SolverModel) (d dt i : Nat) (w : Val) : Val × Val × Val :=
  (M.sel dt 0 0 (M.sel d 0 i w), M.sel dt 0 1 (M.sel d 0 i w), M.sel dt 0 2 (M.sel d 0 i w))

theorem pendingSlotAt_den (L : Layout) (T : TypeTable) {d dt : Nat} {s : Tm (.dt d)} {st : Interning}
    (hs : s.Valid st.tab) (i : Nat) :
    Made st (pendingSlotAt L T d dt i s st) fun X p => ∀ M,
      (X.den M p.flag.id, X.den M p.id.id, X.den M p.entry.id) = pendingSlotV M d dt i (X.den M s.id) := by
  simp only [pendingSlotAt]
  refine Made.bind' (B.sel_made (s := .dt dt) (k := 0) (j := i) hs) fun x st1 h1 hx => ?_
  have hx1 := (hx _ (TermTable.Le.refl _)).1
  refine Made.bind' (B.sel_made (s := .bool) (k := 0) (j := 0) hx1) fun f st2 h2 hf => ?_
  refine Made.bind' (B.sel_made (s := L.sort (.dsl .fresh [])) (k := 0) (j := 1) (hx1.le h2)) fun a st3 h3 ha => ?_
  refine Made.bind' (B.sel_made (s := L.sort (pendingEntry T)) (k := 0) (j := 2) (hx1.le (h2.trans h3)))
    fun c st4 h4 hc => Made.pure' fun X hX M => ?_
  have ex := (hx X (h2.trans (h3.trans (h4.trans hX)))).2 M
  simp only [pendingSlotV, (hf X (h3.trans (h4.trans hX))).2 M, (ha X (h4.trans hX)).2 M, (hc X hX).2 M, ex]

/-- The pending table's slots, read from its term `s`. -/
theorem pendingSlotsOf_made (L : Layout) (T : TypeTable) {d dt n : Nat} {s : Tm (.dt d)} {st : Interning}
    (hs : s.Valid st.tab) :
    Made st (pendingSlotsOf L T d dt n s st) fun X ps => SlotsValid X (ps.map PendingSlot.slot) ∧ ∀ M sv,
      X.den M s.id = slotsVal d dt sv → sv.length = n → (∀ p ∈ sv, p.2.length = 2) →
      SlotsDen X M (ps.map PendingSlot.slot) sv := by
  unfold pendingSlotsOf
  refine (Made.mapM (R := fun i X (p : PendingSlot L T) => (p.slot.1.Valid X ∧ p.slot.2.Valid X) ∧ ∀ M b vs,
      M.sel d 0 i (X.den M s.id) = .ctor dt 0 (.bool b :: vs) → vs.length = 2 →
      X.den M p.slot.1.id = .bool b ∧ p.slot.2.dens X M = vs) (List.range n) fun i _ st' h' => ?_).mono
    fun X ps _ h => ⟨fun sl hsl => ?_, fun M sv hsv hl hw => ?_⟩
  · exact pendingSlotAt_made L T (hs.le h') i
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hsl
    obtain ⟨_, -, hr⟩ := forall2_mem_right h p hp
    exact hr.1
  · refine slotsDen_of_range 0 n (forall2_map_right PendingSlot.slot (R' := fun i (sl : Slot _) => ∀ b vs,
        M.sel d 0 i (X.den M s.id) = .ctor dt 0 (.bool b :: vs) → vs.length = 2 →
        X.den M sl.1.id = .bool b ∧ sl.2.dens X M = vs) (fun i (p : PendingSlot L T) (hr : (p.slot.1.Valid X ∧
          p.slot.2.Valid X) ∧ ∀ M b vs, M.sel d 0 i (X.den M s.id) = .ctor dt 0 (.bool b :: vs) → vs.length = 2 →
          X.den M p.slot.1.id = .bool b ∧ p.slot.2.dens X M = vs) => hr.2 M) ?_) sv hl
      (fun i hi => by simp [hsv, slotsVal, SolverModel.sel, hi]) hw
    rw [← List.range_eq_range']
    exact h

section
variable (L : Layout) {d e : Ty}

def pendingSlot (T : TypeTable) (K : RequestKeys L e) (dE dP dk : Nat) (hE : L.dtOf (.dsl .request [e]) = dE)
    (hP : L.dtOf (pendingEntry T) = dP) (dflt : Tm (L.sort (pendingEntry T))) (js : List (Option Nat))
    (keyT : List (Σ s, Tm s)) (f : Tm .bool) (id : Tm .int) (req : Tm (L.sort (.dsl .request [e]))) :
    B (PendingSlot L T) := do
  pure ⟨f, id, (← entryT L dE dP dk (dflt.cast (by subst hP; rfl)) keyT
    (req.cast (by subst hE; rfl)) 0 (K.externals.zip js)).cast (by subst hP; rfl)⟩

def externalSlots (T : TypeTable) (K : RequestKeys L e) (dE dP dk : Nat) (hE : L.dtOf (.dsl .request [e]) = dE)
    (hP : L.dtOf (pendingEntry T) = dP) (dflt : Tm (L.sort (pendingEntry T))) (js : List (Option Nat))
    (keyT : List (Σ s, Tm s)) : List (Slot [L.sort (.dsl .request [e])]) → Tm .int → B (List (PendingSlot L T) × Tm .int)
  | [], n => pure ([], n)
  | (f, x, ()) :: S, n => do
    let p ← pendingSlot L T K dE dP dk hE hP dflt js keyT f n x
    let rest ← externalSlots T K dE dP dk hE hP dflt js keyT S (← B.add n (← B.ite f (← B.int 1) (← B.int 0)))
    pure (p :: rest.1, rest.2)

def startSplit (K : RequestKeys L e) {m : MachineV T d e} (me : MachineEnv L m)
    (s : StartSlot L m) : B (List (Slot [L.sort (.dsl .request [e])]) × List (Slot [L.sort (.dsl .request [e])])) := do
  splitItems K (← startItems me.requests.dt me.requests.n s)

def startParts {v : ServiceV T} {lf : LayoutFacts v} (senv : StepEnv L lf) {m : MachineV T d v.event} (me : MachineEnv L m)
    (js : List (Option Nat)) (nb qb : StartSlot L m → B (Tm .int)) (st : List (StartSlot L m)) :
    B (List (PendingSlot L T) × List (OwnSlot L v.event)) := do
  let ps ← st.flatMapM fun s => do
    pure (← externalSlots L T senv.requests senv.dE senv.dP me.keyTuple.d (Layout.dtOf_eq senv.hE) (Layout.dtOf_eq senv.hPE)
      senv.pdflt js [⟨_, s.key⟩] (← startSplit L senv.requests me s).1 (← nb s)).1
  let os ← st.flatMapM fun s => do pure (← ownSlots (← startSplit L senv.requests me s).2 (← qb s)).1
  pure (ps, os)

def reqCount (K : RequestKeys L e) {m : MachineV T d e} (me : MachineEnv L m)
    (st : List (StartSlot L m)) : B (Tm .int) := do
  B.sumT (← st.mapM fun s => do sizeT (← startSplit L K me s).1)

def ownCount (K : RequestKeys L e) {m : MachineV T d e} (me : MachineEnv L m)
    (st : List (StartSlot L m)) : B (Tm .int) :=
  if K.owns.isEmpty then B.int 0 else do B.sumT (← st.mapM fun s => do sizeT (← startSplit L K me s).2)

def encodeStarts {v : ServiceV T} (lf : LayoutFacts v) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds)
    (senv : StepEnv L lf) :
    (ms : List (MachineV T d v.event)) → PerMachine (MachineEnv L) ms → PerMachine (fun m => List (StartSlot L m)) ms → (n q : Tm .int) →
    B (List (PendingSlot L T) × Tm .int × List (OwnSlot L v.event) × Tm .int)
  | [], .nil, .nil, n, q => pure ([], n, [], q)
  | m :: ms, .cons me mes, .cons st sts, n, q => do
    let js := shapeIdxs lf.shapes os ⟨[m.key], .machine m.name m.key⟩
    let ord := me.checks.order.1
    let cR ← st.mapM fun s => do pure (s, ← sizeT (← startSplit L senv.requests me s).1)
    let cO ← st.mapM fun s => do pure (s, ← sizeT (← startSplit L senv.requests me s).2)
    let SO ← startParts L senv me js (rankBase ord n cR) (rankBase ord q cO) st
    let q' ← if senv.requests.owns.isEmpty then pure q else do B.add q (← ownCount L senv.requests me st)
    let (rest, n', orest, q'') ← encodeStarts lf os senv ms mes sts (← B.add n (← reqCount L senv.requests me st)) q'
    pure (SO.1 ++ rest, n', SO.2 ++ orest, q'')

def encodePending {v : ServiceV T} {lf : LayoutFacts v} (senv : StepEnv L lf) (pending : Tm (L.sort (pendingTable T)))
    (news : List (PendingSlot L T)) : B (Tm (L.sort (pendingTable T)) × Tm .bool) := do
  let mv ← moveAll senv.dT senv.dtT
    (← slotsOf (L.dtOf (pendingTable T)) senv.dtT senv.nT [L.sort (.dsl .fresh []), L.sort (pendingEntry T)] pending)
    (news.map PendingSlot.slot)
  pure (← slotsTerm (L.dtOf (pendingTable T)) senv.dtT mv.1, mv.2)

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

def WritesEntry {v : ServiceV T} (lf : LayoutFacts v) (ds : List (String × (ExternalDeclaredV T)))
    (x : (Requester T × RequestV T v.event) × Nat)
    (y : (Ty.dsl .fresh []).den lf.table × (pendingEntry T).den lf.table) : Prop :=
  y.1 = x.2 ∧ Step.Writes ds x (pendingOf lf.shapes y.1 (lf.entry y.2))

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

theorem holds2_append {α : Type} {E : α → List Val → Prop} {ys zs : List α} {sv tv : List (Bool × List Val)}
    (h1 : Holds2 E ys sv) (h2 : Holds2 E zs tv) : Holds2 E (ys ++ zs) (sv ++ tv) := by
  unfold Holds2 at *
  rw [occupied_append]
  exact forall2_append h1 h2

/-- The new pending entries `xs`, each with its id, are those of the slots `news` in `X`. -/
def NewsAt (X : TermTable) (M : SolverModel) (L : Layout) {v : ServiceV T} (lf : LayoutFacts v)
    (ds : List (String × (ExternalDeclaredV T))) (news : List (PendingSlot L T))
    (xs : List ((Requester T × RequestV T v.event) × Nat)) : Prop :=
  ∃ sv zs, SlotsDen X M (news.map PendingSlot.slot) sv ∧ (∀ p ∈ sv, p.2.length = 2) ∧
    Holds2 (ETab (T := lf.table) L (.dsl .fresh []) (pendingEntry T)) zs sv ∧
    ∃ ys, ys.Perm xs ∧ Forall2 (WritesEntry lf ds) ys zs

abbrev NewsRel (X : TermTable) (M : SolverModel) (L : Layout) {v : ServiceV T} (lf : LayoutFacts v)
    (ds : List (String × (ExternalDeclaredV T))) (news : List (PendingSlot L T))
    (reqs : List (Requester T × RequestV T v.event)) (n0 : Nat) : Prop :=
  NewsAt X M L lf ds news (reqs.zipIdx n0)

section
variable {X : TermTable} {v : ServiceV T} {lf : LayoutFacts v} {ds : List (String × (ExternalDeclaredV T))}

theorem newsAt_append {S S' : List (PendingSlot L T)} {xs xs' : List ((Requester T × RequestV T v.event) × Nat)}
    (h : NewsAt X M L lf ds S xs) (h' : NewsAt X M L lf ds S' xs') : NewsAt X M L lf ds (S ++ S') (xs ++ xs') := by
  obtain ⟨sv, zs, hS, hw, hh, ys, hp, hq⟩ := h
  obtain ⟨sv', zs', hS', hw', hh', ys', hp', hq'⟩ := h'
  refine ⟨sv ++ sv', zs ++ zs', by rw [List.map_append]; exact slotsDen_append hS hS', ?_, holds2_append hh hh',
    ys ++ ys', hp.append hp', forall2_append hq hq'⟩
  intro p hp; rcases List.mem_append.1 hp with hp | hp
  · exact hw p hp
  · exact hw' p hp

theorem newsAt_perm {S : List (PendingSlot L T)} {xs xs' : List ((Requester T × RequestV T v.event) × Nat)}
    (h : NewsAt X M L lf ds S xs) (hp : xs.Perm xs') : NewsAt X M L lf ds S xs' := by
  obtain ⟨sv, zs, hS, hw, hh, ys, hy, hq⟩ := h
  exact ⟨sv, zs, hS, hw, hh, ys, hy.trans hp, hq⟩

theorem newsRel_append {S S' : List (PendingSlot L T)} {reqs reqs' : List (Requester T × RequestV T v.event)}
    {n0 : Nat} (h : NewsRel X M L lf ds S reqs n0) (h' : NewsRel X M L lf ds S' reqs' (n0 + reqs.length)) :
    NewsRel X M L lf ds (S ++ S') (reqs ++ reqs') n0 := by
  unfold NewsRel; rw [List.zipIdx_append]; exact newsAt_append h h'

end

theorem pendingSlot_made {v : ServiceV T} (K : RequestKeys L v.event) {dE dP dk : Nat}
    (hE : L.dtOf (.dsl .request [v.event]) = dE) (hP : L.dtOf (pendingEntry T) = dP) {dflt : Tm (L.sort (pendingEntry T))}
    (js : List (Option Nat)) {keyT : List (Σ s, Tm s)} (f : Tm .bool) (id : Tm .int)
    {req : Tm (L.sort (.dsl .request [v.event]))} {st : Interning} (hd : dflt.Valid st.tab) (hk : st.tab.AllValid keyT)
    (hr : req.Valid st.tab) :
    Made st (pendingSlot L T K dE dP dk hE hP dflt js keyT f id req st) fun X p => p.flag = f ∧ p.id = id ∧
      p.entry.Valid X ∧ ∀ M vals i key j, X.den M req.id = .ctor dE (0 + i) vals →
        ((L.externalsOf v.event).zip js)[i]? = some (key, some j) →
        X.den M p.entry.id = entryVal X M dE dP dk keyT (req.cast (by subst hE; rfl)) (0 + i) j := by
  simp only [pendingSlot]
  refine Made.bind' (entryT_made (L := L) dE dP dk (hd.cast _) hk (hr.cast _) 0 (K.externals.zip js)) fun c st1 _ hc =>
    Made.pure' fun X hX => ⟨rfl, rfl, Tm.Valid.cast (by subst hP; rfl) (hc X hX).1, fun M vals i key j he hj => ?_⟩
  rw [Tm.cast_id]
  exact (hc X hX).2 M vals i key j (by rw [Tm.cast_id]; exact he) (by rw [K.hexternals]; exact hj)

theorem externalSlots_made {v : ServiceV T} {lf : LayoutFacts v} (K : RequestKeys L v.event) {P : List (AnySite T)}
    (hP : SitesUnique P) {ks : List Ty} (sd : RequesterShape ks)
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) {ds : List (String × (ExternalDeclaredV T))}
    {os : Owners L v.event ds} {js : List (Option Nat)} (hjs : shapeIdxs lf.shapes os ⟨ks, sd⟩ = js)
    {dE nE dP nP dk : Nat} (hE : L.find? (.dsl .request [v.event]) = some (dE, nE))
    (hPE : L.find? (pendingEntry T) = some (dP, nP)) (dflt : Tm (L.sort (pendingEntry T))) (keyT : List (Σ s, Tm s)) :
    {st : Interning} → (S : List (Slot [L.sort (.dsl .request [v.event])])) → {n : Tm .int} →
    dflt.Valid st.tab → st.tab.AllValid keyT → SlotsValid st.tab S → n.Valid st.tab →
    Made st (externalSlots L T K dE dP dk (Layout.dtOf_eq hE) (Layout.dtOf_eq hPE) dflt js keyT S n st) fun X r =>
      SlotsValid X (r.1.map PendingSlot.slot) ∧ r.2.Valid X ∧ ∀ M (snd : Requester T) sv (reqs : List (RequestV T v.event)) (n0 : Nat),
      SlotsDen X M S sv → Holds2 (EBag L (.dsl .request [v.event])) reqs sv → (∀ x ∈ reqs, x.Reach P) →
      (∀ x ∈ reqs, ShapedFrom lf.shapes ds snd x) → (∀ x ∈ reqs, x.isExternal = true) →
      (reqs ≠ [] → ∃ kv, sd.requester kv = snd ∧ RelStructureFree L (.tuple ks) kv (.ctor dk 0 (X.dens M keyT))) →
      (reqs ≠ [] → X.den M n.id = .int n0) →
      (X.den M n.id = .int n0 → X.den M r.2.id = .int ((n0 + reqs.length : Nat) : Int)) ∧
        NewsRel X M L lf ds r.1 (reqs.map (snd, ·)) n0
  | st, [], n, _, _, _, hn => by
    refine Made.pure' fun X hX => ⟨fun _ h => (nomatch h), hn.le hX, fun M snd sv reqs n0 hS hh _ _ _ _ hn0 => ?_⟩
    cases sv with
    | cons _ _ => exact hS.elim
    | nil =>
      cases reqs with
      | nil => exact ⟨fun h => by simpa using h, [], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp,
          trivial⟩
      | cons _ _ => exact hh.elim
  | st, (f, x, ()) :: S, n, hd, hk, hS, hn => by
    have hS' := slotsValid_cons.1 hS
    have hf := hS'.1.1
    have hx : x.Valid st.tab := hS'.1.2.1
    simp only [externalSlots]
    refine Made.bind' (pendingSlot_made K (Layout.dtOf_eq hE) (Layout.dtOf_eq hPE) js f n hd hk hx)
      fun p st0 h0 hp => ?_
    refine Made.bind' (B.int_made 1) fun one st1 h1 hone => ?_
    refine Made.bind' (B.int_made 0) fun zero st2 h2 hzero => ?_
    refine Made.bind' (B.ite_made (hf.le (h0.trans (h1.trans h2))) (hone _ h2).1 (hzero _ (TermTable.Le.refl _)).1)
      fun i st3 h3 hi => ?_
    refine Made.bind' (B.add_made (hn.le (h0.trans (h1.trans (h2.trans h3)))) (hi _ (TermTable.Le.refl _)).1)
      fun n' st4 h4 hn' => ?_
    have l04 : st.tab.Le st4.tab := h0.trans (h1.trans (h2.trans (h3.trans h4)))
    refine Made.bind' (externalSlots_made K hP sd hshs hjs hE hPE dflt keyT S (hd.le l04)
      (TermTable.AllValid.le hk l04) (hS'.2.le l04) (hn' _ (TermTable.Le.refl _)).1)
      fun rest st5 h5 hrest => Made.pure' fun X hX => ?_
    have l4 : st4.tab.Le X := h5.trans hX
    have l0 : st0.tab.Le X := h1.trans (h2.trans (h3.trans (h4.trans l4)))
    obtain ⟨hpf, hpi, hpv, hpe⟩ := hp X l0
    obtain ⟨hv, hr2, hr⟩ := hrest X hX
    have hslot : p.slot = (f, n, p.entry, ()) := by simp [PendingSlot.slot, hpf, hpi]
    refine ⟨?_, hr2, fun M snd sv reqs n0 hSd hh hreach hat hrq hK hn0 => ?_⟩
    · exact slotsValid_cons.2 ⟨by rw [hslot]; exact ⟨hf.le (h0.trans l0), hn.le (h0.trans l0), hpv, trivial⟩, hv⟩
    have hnd : ∀ b : Bool, X.den M f.id = .bool b → X.den M n.id = .int n0 →
        X.den M n'.id = .int ((n0 + (if b then 1 else 0) : Nat) : Int) := by
      intro b hb hn0
      rw [(hn' X l4).2 M, (hi X (h4.trans l4)).2 M, hb, (hone X (h2.trans (h3.trans (h4.trans l4)))).2 M,
        (hzero X (h3.trans (h4.trans l4))).2 M, hn0]
      cases b <;> simp [Val.toBool, Val.toInt]
    match sv, reqs, hSd, hh with
    | (false, vs) :: sv, reqs, ⟨hfb, hxv, hSd'⟩, hh =>
      obtain ⟨h1', sv', zs, hS'', hw, hh', xs', hp', hq⟩ := hr M snd sv reqs n0 hSd' (by simpa [Holds2, occupied] using hh)
        hreach hat hrq hK (fun hne => by simpa using hnd false hfb (hn0 hne))
      refine ⟨fun e => by simpa using h1' (by simpa using hnd false hfb e), (false, [X.den M n.id, X.den M p.entry.id]) :: sv', zs, ?_, ?_,
        by simpa [Holds2, occupied] using hh', xs', hp', hq⟩
      · simp only [List.map_cons, hslot]
        exact ⟨hfb, rfl, hS''⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨rfl, hw⟩
    | (true, vs) :: sv, x' :: reqs, ⟨hfb, hxv, hSd'⟩, ⟨⟨z, hz, hxz⟩, hh⟩ =>
      have hn0' := hn0 (by simp)
      obtain ⟨h1', sv', zs, hS'', hw, hh', xs', hp', hq⟩ := hr M snd sv reqs (n0 + 1) hSd' hh
        (fun y hy => hreach y (by simp [hy])) (fun y hy => hat y (by simp [hy])) (fun y hy => hrq y (by simp [hy]))
        (fun _ => hK (by simp)) (fun _ => by simpa using hnd true hfb hn0')
      rw [hz] at hxv
      have hxz' : X.den M x.id = z := by simpa [SlotItems.dens] using hxv
      obtain ⟨kv, rfl, hkv⟩ := hK (by simp)
      obtain ⟨xr, o, rfl, ho, y, hyrel, hpend⟩ := entry_rel (X := X) (M := M) hP lf sd hshs hjs hE hPE kv hkv
        (hreach x' (by simp)) (hat x' (by simp)) (hrq x' (by simp))
        (reqT := x.cast (by rw [← Layout.dtOf_eq hE]))
        (by rw [Tm.cast_id, hxz']; exact hxz) n0 (w := X.den M p.entry.id)
        (fun vals i key j he hj => hpe M vals i key j (by rw [Tm.cast_id] at he; exact he) hj)
      refine ⟨fun _ => by rw [h1' (by simpa using hnd true hfb hn0')]; simp; omega, (true, [X.den M n.id, X.den M p.entry.id]) :: sv', ((n0 : Nat), y) :: zs, ?_, ?_,
        ⟨⟨_, _, rfl, (RelWith_dsl L).2 hn0', hyrel⟩, hh'⟩, ((sd.requester kv, .external xr), n0) :: xs', ?_,
        ⟨⟨rfl, xr, o, rfl, ho, hpend⟩, hq⟩⟩
      · simp only [List.map_cons, hslot]
        exact ⟨hfb, rfl, hS''⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨rfl, hw⟩
      · simp only [List.map_cons, List.zipIdx_cons]
        exact hp'.cons _

/-- A start's requests split into the external ones and the service's own. -/
theorem splitItems_made {e : Ty} (K : RequestKeys L e) {dE nE : Nat} (hE : L.find? (.dsl .request [e]) = some (dE, nE))
    {st : Interning} {LS : List (Slot [L.sort (.dsl .request [e])])} (hS : SlotsValid st.tab LS) :
    Made st (splitItems K LS st) fun X SP => SlotsValid X SP.1 ∧ SlotsValid X SP.2 ∧ ∀ M sv (reqs : List (RequestV T e)),
      SlotsDen X M LS sv → Holds2 (EBag L (.dsl .request [e])) reqs sv →
      ∃ sv1 sv2, SlotsDen X M SP.1 sv1 ∧ Holds2 (EBag L (.dsl .request [e])) (reqs.filter (·.isExternal)) sv1 ∧
        SlotsDen X M SP.2 sv2 ∧ Holds2 (EBag L (.dsl .request [e])) (reqs.filter (!·.isExternal)) sv2 := by
  by_cases ho : K.owns.isEmpty
  · simp only [splitItems, ho, ↓reduceIte]
    refine Made.pure' fun X hX => ⟨hS.le hX, slotsValid_nil, fun M sv reqs hSd hh => ?_⟩
    have hall : ∀ x ∈ reqs, x.isExternal = true := by
      intro x hx
      obtain ⟨vs, -, z, -, hz⟩ := forall2_mem_left hh _ hx
      exact external_of_rel (by rw [← K.howns]; exact List.isEmpty_iff.1 ho) hz
    have h1 : reqs.filter (·.isExternal) = reqs := List.filter_eq_self.2 hall
    have h2 : reqs.filter (!·.isExternal) = [] := List.filter_eq_nil_iff.2 fun x hx => by simp [hall x hx]
    exact ⟨sv, [], hSd, (congrArg (fun l : List (RequestV T e) => Holds2 (EBag L (.dsl .request [e])) l sv) h1).mpr hh,
      trivial, (congrArg (fun l : List (RequestV T e) => Holds2 (EBag L (.dsl .request [e])) l []) h2).mpr trivial⟩
  · simp only [splitItems, ho, Bool.false_eq_true, ↓reduceIte]
    refine Made.bind' (gateOwn_made (T := T) K hE false hS) fun S1 st1 h1 hS1 => ?_
    refine Made.bind' (gateOwn_made (T := T) K hE true (hS.le h1)) fun S2 st2 h2 hS2 =>
      Made.pure' fun X hX => ⟨(hS1 X (h2.trans hX)).1, (hS2 X hX).1, fun M sv reqs hSd hh => ?_⟩
    obtain ⟨sv1, hd1, hh1⟩ := gate_den (hS1 X (h2.trans hX)).2 hSd hh
    obtain ⟨sv2, hd2, hh2⟩ := gate_den (hS2 X hX).2 hSd hh
    have e1 : (reqs.filter fun x => false == !x.isExternal) = reqs.filter (·.isExternal) := by
      congr 1; funext x; cases x.isExternal <;> rfl
    have e2 : (reqs.filter fun x => true == !x.isExternal) = reqs.filter (!·.isExternal) := by
      congr 1; funext x; cases x.isExternal <;> rfl
    exact ⟨sv1, sv2, hd1, (congrArg (fun l : List (RequestV T e) => Holds2 (EBag L (.dsl .request [e])) l sv1) e1).mp hh1,
      hd2, (congrArg (fun l : List (RequestV T e) => Holds2 (EBag L (.dsl .request [e])) l sv2) e2).mp hh2⟩

/-- A start's requests, split: the external ones and the service's own, each in its slots. -/
theorem startSplit_made {e : Ty} (K : RequestKeys L e) {dE nE : Nat} (hE : L.find? (.dsl .request [e]) = some (dE, nE))
    {m : MachineV T d e} (me : MachineEnv L m) (w : StartSlot L m) {st : Interning} (hf : w.flag.Valid st.tab)
    (hr : w.requests.Valid st.tab) :
    Made st (startSplit L K me w st) fun X SP => SlotsValid X SP.1 ∧ SlotsValid X SP.2 ∧ ∀ M (b : Bool)
      (xs : List (RequestV T e)), X.den M w.flag.id = .bool b →
      (b = true → RelV L (.list (.dsl .request [e])) xs (X.den M w.requests.id)) →
      ∃ sv1 sv2, SlotsDen X M SP.1 sv1 ∧ Holds2 (EBag L (.dsl .request [e])) ((if b then xs else []).filter (·.isExternal)) sv1 ∧
        SlotsDen X M SP.2 sv2 ∧ Holds2 (EBag L (.dsl .request [e])) ((if b then xs else []).filter (!·.isExternal)) sv2 := by
  simp only [startSplit]
  refine Made.bind' (startItems_made me.requests.h w hf hr) fun S st1 h1 hS => ?_
  refine (splitItems_made (T := T) K hE (hS _ (TermTable.Le.refl _)).1).mono fun X SP hX h => ⟨h.1, h.2.1, fun M b xs hb hx => ?_⟩
  have l1 : st1.tab.Le X := (splitItems_made (T := T) K hE (hS _ (TermTable.Le.refl _)).1).le.trans hX
  obtain ⟨sv, hSd, hh⟩ := (hS X l1).2 M b xs hb hx
  exact h.2.2 M sv _ hSd hh

/-- A count of a start's requests whose kind `keep` picks, read from slots holding exactly those requests, counts
them for each item the start's slot holds. -/
theorem countOk_of_sizes {X : TermTable} {M : SolverModel} {m : MachineV T d e} (w : StartSlot L m) {c : Tm .int}
    (keep : RequestV T e → Bool) {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T e)) (W : α → Nat)
    (hW : ∀ a, W a = ((F a).filter keep).length)
    (hsz : ∀ (b : Bool) (xs : List (RequestV T e)), X.den M w.flag.id = .bool b →
      (b = true → RelV L (.list (.dsl .request [e])) xs (X.den M w.requests.id)) →
      X.den M c.id = .int ((if b then xs else []).filter keep).length) :
    CountOk X M L m κ F W w c := by
  refine ⟨fun hb => by simpa using hsz false [] hb (fun h => nomatch h), fun a hb ha => ?_⟩
  obtain ⟨zk, z, hz, -, hl⟩ := ha
  simp only [List.cons.injEq, and_true] at hz
  rw [hsz true (F a) hb fun _ => hz.2 ▸ hl, hW]
  rfl

theorem startExternals_made {v : ServiceV T} {lf : LayoutFacts v} (senv : StepEnv L lf) {m : MachineV T d v.event}
    (me : MachineEnv L m) (w : StartSlot L m) {st : Interning} (hf : w.flag.Valid st.tab) (hr : w.requests.Valid st.tab) :
    Made st ((do sizeT (← startSplit L senv.requests me w).1 : B (Tm .int)) st) fun X c => c.Valid X ∧
      ∀ M {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T v.event)),
        CountOk X M L m κ F (fun a => (Step.externalRequests (sentList m κ F a)).length) w c := by
  refine Made.bind' (startSplit_made senv.requests senv.hE me w hf hr) fun SP st1 h1 hSP => ?_
  refine (sizeT_made (hSP _ (TermTable.Le.refl _)).1).mono fun X c hX hc => ⟨hc.1, fun M α κ F => ?_⟩
  have l1 : st1.tab.Le X := (sizeT_made (hSP _ (TermTable.Le.refl _)).1).le.trans hX
  refine countOk_of_sizes w (·.isExternal) κ F _ (fun a => by rw [Step.externalRequests, sentList, List.filter_map, List.length_map]; rfl)
    fun b xs hb hx => ?_
  obtain ⟨sv1, -, hS1, hh1, -⟩ := (hSP X l1).2.2 M b xs hb hx
  rw [hc.2 M sv1 hS1, ← holds2_length hh1]; rfl

theorem startOwns_made {v : ServiceV T} {lf : LayoutFacts v} (senv : StepEnv L lf) {m : MachineV T d v.event}
    (me : MachineEnv L m) (w : StartSlot L m) {st : Interning} (hf : w.flag.Valid st.tab) (hr : w.requests.Valid st.tab) :
    Made st ((do sizeT (← startSplit L senv.requests me w).2 : B (Tm .int)) st) fun X c => c.Valid X ∧
      ∀ M {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T v.event)),
        CountOk X M L m κ F (fun a => (Step.queuedOf (sentList m κ F a)).length) w c := by
  refine Made.bind' (startSplit_made senv.requests senv.hE me w hf hr) fun SP st1 h1 hSP => ?_
  refine (sizeT_made (hSP _ (TermTable.Le.refl _)).2.1).mono fun X c hX hc => ⟨hc.1, fun M α κ F => ?_⟩
  have l1 : st1.tab.Le X := (sizeT_made (hSP _ (TermTable.Le.refl _)).2.1).le.trans hX
  refine countOk_of_sizes w (!·.isExternal) κ F _ (fun a => by rw [Step.length_queuedOf, sentList, List.filter_map, List.length_map]; rfl)
    fun b xs hb hx => ?_
  obtain ⟨sv1, sv2, -, -, hS2, hh2⟩ := (hSP X l1).2.2 M b xs hb hx
  rw [hc.2 M sv2 hS2, ← holds2_length hh2]; rfl

theorem external_of_list (ho : L.ownsOf e = []) {xs : List (RequestV T e)} {z : Val}
    (h : RelV L (.list (.dsl .request [e])) xs z) : ∀ x ∈ xs, x.isExternal = true := by
  obtain ⟨_, _, _, _, -, -, -, -, hh⟩ := (RelWith_list L).1 h
  intro x hx
  obtain ⟨vs, -, z, -, hz⟩ := forall2_mem_left hh _ hx
  exact external_of_rel ho hz

/-- The starts' count of external requests. -/
theorem reqCount_made {v : ServiceV T} {lf : LayoutFacts v} (senv : StepEnv L lf) {m : MachineV T d v.event}
    (me : MachineEnv L m) (ws : List (StartSlot L m)) {st : Interning}
    (hws : ∀ w ∈ ws, w.flag.Valid st.tab ∧ w.requests.Valid st.tab) :
    Made st (reqCount L senv.requests me ws st) fun X r => r.Valid X ∧ ∀ M {α : Type} (κ : α → m.key.den0 T)
      (F : α → List (RequestV T v.event)) svX (E : List α), SlotsDen X M (ws.map StartSlot.slot) svX →
      Holds2 (EList (L := L) m κ F) E svX →
      X.den M r.id = .int (E.map fun a => (Step.externalRequests (sentList m κ F a)).length).sum := by
  simp only [reqCount]
  refine Made.bind' (Made.mapM ws fun w hw st' h' =>
    startExternals_made senv me w ((hws w hw).1.le h') ((hws w hw).2.le h')) fun cs st1 h1 hcs => ?_
  have hsum := B.sumT_made fun c hc => by
      obtain ⟨_, -, hw⟩ := forall2_mem_right (hcs _ (TermTable.Le.refl st1.tab)) c hc; exact hw.1
  refine hsum.mono fun X r hX hr => ⟨hr.1, fun M α κ F svX E hS hE => ?_⟩
  rw [hr.2 M, count_sum m κ F _ ws cs svX E hS hE (forall2_imp (fun _ _ h => h.2 M κ F) (hcs X (hsum.le.trans hX)))]

/-- Without own requests in the layout, the starts queue none. -/
theorem queued_zero (K : RequestKeys L e) (ho : K.owns.isEmpty = true) {m : MachineV T d e} {α : Type}
    {κ : α → m.key.den0 T} {F : α → List (RequestV T e)} {svX : List (Bool × List Val)} {E : List α}
    (hE : Holds2 (EList (L := L) m κ F) E svX) : (E.map fun a => (Step.queuedOf (sentList m κ F a)).length).sum = 0 := by
  refine sum_map_zero _ E fun a ha => ?_
  obtain ⟨vs, -, zk, z, -, -, hl⟩ := forall2_mem_left hE a ha
  have hall := external_of_list (by rw [← K.howns]; exact List.isEmpty_iff.1 ho) hl
  rw [Step.length_queuedOf, sentList, List.filter_map, List.length_map, List.length_eq_zero_iff]
  exact List.filter_eq_nil_iff.2 fun x hx => by simp [hall x hx]

/-- The starts' count of the service's own requests. -/
theorem ownCount_made {v : ServiceV T} {lf : LayoutFacts v} (senv : StepEnv L lf) {m : MachineV T d v.event}
    (me : MachineEnv L m) (ws : List (StartSlot L m)) {st : Interning}
    (hws : ∀ w ∈ ws, w.flag.Valid st.tab ∧ w.requests.Valid st.tab) :
    Made st (ownCount L senv.requests me ws st) fun X r => r.Valid X ∧ ∀ M {α : Type} (κ : α → m.key.den0 T)
      (F : α → List (RequestV T v.event)) svX (E : List α), SlotsDen X M (ws.map StartSlot.slot) svX →
      Holds2 (EList (L := L) m κ F) E svX →
      X.den M r.id = .int (E.map fun a => (Step.queuedOf (sentList m κ F a)).length).sum := by
  unfold ownCount
  split
  · rename_i ho
    exact (B.int_made 0).mono fun X r _ hr => ⟨hr.1, fun M α κ F svX E _ hE => by
      rw [hr.2 M, queued_zero senv.requests ho hE]; rfl⟩
  · refine Made.bind' (Made.mapM ws fun w hw st' h' =>
      startOwns_made senv me w ((hws w hw).1.le h') ((hws w hw).2.le h')) fun cs st1 h1 hcs => ?_
    have hsum := B.sumT_made fun c hc => by
      obtain ⟨_, -, hw⟩ := forall2_mem_right (hcs _ (TermTable.Le.refl st1.tab)) c hc; exact hw.1
    refine hsum.mono fun X r hX hr => ⟨hr.1, fun M α κ F svX E hS hE => ?_⟩
    rw [hr.2 M, count_sum m κ F _ ws cs svX E hS hE (forall2_imp (fun _ _ h => h.2 M κ F) (hcs X (hsum.le.trans hX)))]

section
variable {P : List (AnySite T)} (hP : SitesUnique P) {v : ServiceV T} {lf : LayoutFacts v} (hshs : ∀ sh ∈ lf.shapes, sh.InSites P)
  {ds : List (String × (ExternalDeclaredV T))} (senv : StepEnv L lf) (m : MachineV T d v.event) {os : Owners L v.event ds} {js : List (Option Nat)}
  (hjs : shapeIdxs lf.shapes os ⟨[m.key], .machine m.name m.key⟩ = js) (me : MachineEnv L m)
include hP hshs hjs

/-- A start's new pending entries: none when its flag is off, else its item's external requests numbered from the
base `nb` builds. -/
theorem startNews_made (w : StartSlot L m) {nb : B (Tm .int)} {NB : TermTable → Tm .int → Prop} {st : Interning}
    (hpd : senv.pdflt.Valid st.tab) (hf : w.flag.Valid st.tab) (hk : w.key.Valid st.tab) (hr : w.requests.Valid st.tab)
    (hnb : ∀ st' : Interning, st.tab.Le st'.tab → Made st' (nb st') fun X r => r.Valid X ∧ NB X r) :
    Made st ((do pure (← externalSlots L T senv.requests senv.dE senv.dP me.keyTuple.d (Layout.dtOf_eq senv.hE)
        (Layout.dtOf_eq senv.hPE) senv.pdflt js [⟨_, w.key⟩] (← startSplit L senv.requests me w).1 (← nb)).1 :
        B (List (PendingSlot L T))) st) fun X ps => SlotsValid X (ps.map PendingSlot.slot) ∧ ∀ M,
      (X.den M w.flag.id = .bool false → NewsAt X M L lf ds ps []) ∧
      ∀ {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T v.event)) (a : α) (n0 : Nat),
        X.den M w.flag.id = .bool true → EList (L := L) m κ F a [X.den M w.key.id, X.den M w.requests.id] →
        (∀ x ∈ F a, x.Reach P ∧ ShapedFrom lf.shapes ds (.machine m.name ⟨m.key, κ a⟩) x) →
        (∀ rn, NB X rn → X.den M rn.id = .int n0) →
        NewsAt X M L lf ds ps ((Step.externalRequests (sentList m κ F a)).zipIdx n0) := by
  refine Made.bind' (startSplit_made senv.requests senv.hE me w hf hr) fun SP st1 h1 hSP => ?_
  refine Made.bind' (hnb st1 h1) fun rn st2 h2 hrn => ?_
  have hS1 := (hSP _ h2).1
  have hes := externalSlots_made (dk := me.keyTuple.d) senv.requests hP (.machine m.name m.key) hshs hjs senv.hE senv.hPE senv.pdflt
    [⟨_, w.key⟩] SP.1 (hpd.le (h1.trans h2)) (by simpa [TermTable.AllValid] using hk.le (h1.trans h2)) hS1
    (hrn _ (TermTable.Le.refl _)).1
  refine Made.bind' hes fun r st3 h3 hr3 => Made.pure' fun X hX => ?_
  have l2 : st2.tab.Le X := h3.trans hX
  obtain ⟨hv, -, hrel⟩ := hr3 X hX
  refine ⟨hv, fun M => ⟨fun hb => ?_, fun κ F a n0 hb ha hsent hN => ?_⟩⟩
  · obtain ⟨sv1, -, hd1, hh1, -⟩ := (hSP X (h2.trans l2)).2.2 M false [] hb (fun h => nomatch h)
    have := (hrel M (.reaction "") sv1 [] 0 hd1 hh1
      (by simp) (by simp) (by simp) (by simp) (by simp)).2
    simpa [NewsRel] using this
  · obtain ⟨zk, z, hz, hkz, hl⟩ := ha
    simp only [List.cons.injEq, and_true] at hz
    obtain ⟨sv1, -, hd1, hh1, -⟩ := (hSP X (h2.trans l2)).2.2 M true (F a) hb (fun _ => hz.2 ▸ hl)
    have hreq : Step.externalRequests (sentList m κ F a) =
        ((F a).filter (·.isExternal)).map (Requester.machine m.name ⟨m.key, κ a⟩, ·) := by
      simp only [Step.externalRequests, sentList, List.filter_map]; rfl
    rw [hreq]
    refine (hrel M _ sv1 _ n0 hd1 hh1 (fun x hx => (hsent x (List.mem_filter.1 hx).1).1)
      (fun x hx => (hsent x (List.mem_filter.1 hx).1).2) (fun x hx => by simpa using (List.mem_filter.1 hx).2)
      (fun _ => ⟨(κ a, ()), rfl, ?_⟩) (fun _ => hN rn (hrn X l2).2)).2
    rw [show X.dens M [(⟨_, w.key⟩ : Σ s, Tm s)] = [zk] by simp [TermTable.dens, hz.1]]
    exact machineKey_rel m (κ a) hkz me.keyTuple.h

omit hP hshs hjs in
/-- A start's own requests: none when its flag is off, else its item's own requests placed from the base `qb`
builds. -/
theorem startOwnSlots_made (w : StartSlot L m) {qb : B (Tm .int)} {NQ : TermTable → Tm .int → Prop} {st : Interning}
    (hf : w.flag.Valid st.tab) (hr : w.requests.Valid st.tab)
    (hqb : ∀ st' : Interning, st.tab.Le st'.tab → Made st' (qb st') fun X r => r.Valid X ∧ NQ X r) :
    Made st ((do pure (← ownSlots (← startSplit L senv.requests me w).2 (← qb)).1 : B (List (OwnSlot L v.event))) st)
      fun X os => SlotsValid X (os.map OwnSlot.slot) ∧ ∀ M,
      (X.den M w.flag.id = .bool false → OwnAt (T := T) X M L os []) ∧
      ∀ {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T v.event)) (a : α) (q0 : Nat),
        X.den M w.flag.id = .bool true → EList (L := L) m κ F a [X.den M w.key.id, X.den M w.requests.id] →
        (∀ rq, NQ X rq → X.den M rq.id = .int q0) →
        OwnAt X M L os (((Step.queuedOf (sentList m κ F a)).map RequestV.own).zipIdx q0) := by
  refine Made.bind' (startSplit_made senv.requests senv.hE me w hf hr) fun SP st1 h1 hSP => ?_
  refine Made.bind' (hqb st1 h1) fun rq st2 h2 hrq => ?_
  refine Made.bind' (ownSlots_made (T := T) SP.2 (hSP _ h2).2.1 (hrq _ (TermTable.Le.refl _)).1) fun r st3 h3 hr3 =>
    Made.pure' fun X hX => ?_
  have l2 : st2.tab.Le X := h3.trans hX
  obtain ⟨hv, -, hrel⟩ := hr3 X hX
  refine ⟨hv, fun M => ⟨fun hb => ?_, fun κ F a q0 hb ha hQ => ?_⟩⟩
  · obtain ⟨-, sv2, -, -, hd2, hh2⟩ := (hSP X (h2.trans l2)).2.2 M false [] hb (fun h => nomatch h)
    exact (hrel M sv2 [] 0 hd2 hh2 (by simp)).2
  · obtain ⟨zk, z, hz, -, hl⟩ := ha
    simp only [List.cons.injEq, and_true] at hz
    obtain ⟨-, sv2, -, -, hd2, hh2⟩ := (hSP X (h2.trans l2)).2.2 M true (F a) hb (fun _ => hz.2 ▸ hl)
    have hqd : (Step.queuedOf (sentList m κ F a)).map RequestV.own = (F a).filter (!·.isExternal) := by
      rw [Step.queuedOf_request]
      simp only [sentList, List.filter_map, List.map_map]
      exact List.map_id'' (fun _ => rfl) _
    rw [hqd]
    exact (hrel M sv2 _ q0 hd2 hh2 (fun _ => hQ rq (hrq X l2).2)).2

/-- The starts' new pending entries and own requests, item by item in the order the start slots hold them. -/
theorem startParts_made {nb qb : StartSlot L m → B (Tm .int)} {NB NQ : StartSlot L m → TermTable → Tm .int → Prop}
    (ws : List (StartSlot L m)) {st : Interning} (hpd : senv.pdflt.Valid st.tab)
    (hws : ∀ w ∈ ws, w.flag.Valid st.tab ∧ w.key.Valid st.tab ∧ w.requests.Valid st.tab)
    (hnb : ∀ w ∈ ws, ∀ st' : Interning, st.tab.Le st'.tab → Made st' (nb w st') fun X r => r.Valid X ∧ NB w X r)
    (hqb : ∀ w ∈ ws, ∀ st' : Interning, st.tab.Le st'.tab → Made st' (qb w st') fun X r => r.Valid X ∧ NQ w X r) :
    Made st (startParts L senv me js nb qb ws st) fun X r => SlotsValid X (r.1.map PendingSlot.slot) ∧
      SlotsValid X (r.2.map OwnSlot.slot) ∧ ∀ M {α : Type} (κ : α → m.key.den0 T)
      (F : α → List (RequestV T v.event)) (na qa : α → Nat) svX (E : List α),
      SlotsDen X M (ws.map StartSlot.slot) svX → Holds2 (EList (L := L) m κ F) E svX →
      (∀ a ∈ E, ∀ x ∈ F a, x.Reach P ∧ ShapedFrom lf.shapes ds (.machine m.name ⟨m.key, κ a⟩) x) →
      (∀ w ∈ ws, ∀ a, X.den M w.flag.id = .bool true →
        EList (L := L) m κ F a [X.den M w.key.id, X.den M w.requests.id] →
        (∀ rn, NB w X rn → X.den M rn.id = .int (na a)) ∧ (∀ rq, NQ w X rq → X.den M rq.id = .int (qa a))) →
      NewsAt X M L lf ds r.1 (E.flatMap fun a => (Step.externalRequests (sentList m κ F a)).zipIdx (na a)) ∧
        OwnAt X M L r.2 (E.flatMap fun a => ((Step.queuedOf (sentList m κ F a)).map RequestV.own).zipIdx (qa a)) := by
  simp only [startParts]
  refine Made.bind' (Made.flatMapM ws fun w hw st' h' =>
    startNews_made hP hshs senv (m := m) hjs me w (NB := NB w) (hpd.le h') ((hws w hw).1.le h') ((hws w hw).2.1.le h')
      ((hws w hw).2.2.le h') fun st'' h'' => hnb w hw st'' (h'.trans h'')) fun ps st1 h1 hps => ?_
  refine Made.bind' (Made.flatMapM ws fun w hw st' h' =>
    startOwnSlots_made senv (m := m) me w (NQ := NQ w) ((hws w hw).1.le (h1.trans h')) ((hws w hw).2.2.le (h1.trans h'))
      fun st'' h'' => hqb w hw st'' (h1.trans (h'.trans h''))) fun os st2 h2 hos => Made.pure' fun X hX => ?_
  obtain ⟨yss, hy, rfl⟩ := hps X (h2.trans hX)
  obtain ⟨zss, hz, rfl⟩ := hos X hX
  refine ⟨?_, ?_, fun M α κ F na qa svX E hX' hE hsent hb => ?_⟩
  · intro sl hsl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hsl
    obtain ⟨ys, hys, hp⟩ := List.mem_flatten.1 hp
    obtain ⟨w, -, hr⟩ := forall2_mem_right hy ys hys
    exact hr.1 _ (List.mem_map_of_mem hp)
  · intro sl hsl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hsl
    obtain ⟨zs, hzs, hp⟩ := List.mem_flatten.1 hp
    obtain ⟨w, -, hr⟩ := forall2_mem_right hz zs hzs
    exact hr.1 _ (List.mem_map_of_mem hp)
  clear hps hos
  induction ws generalizing yss zss svX E with
  | nil =>
    cases yss with
    | cons _ _ => exact hy.elim
    | nil =>
    cases zss with
    | cons _ _ => exact hz.elim
    | nil =>
    cases svX with
    | cons _ _ => exact hX'.elim
    | nil =>
    cases E with
    | cons _ _ => exact hE.elim
    | nil => exact ⟨⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩,
        ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], by simp⟩⟩
  | cons w ws ih =>
    match yss, zss, svX, hy, hz, hX' with
    | ys :: yss, zs :: zss, (b, vs) :: svX, ⟨hy1, hy⟩, ⟨hz1, hz⟩, ⟨hf, hvs, hX'⟩ =>
    have ihw := fun E hE hsent => ih (fun w hw => hws w (by simp [hw])) (fun w hw => hnb w (by simp [hw]))
      (fun w hw => hqb w (by simp [hw])) yss hy zss hz svX E hX' hE hsent (fun w hw => hb w (by simp [hw]))
    simp only [List.flatten_cons]
    cases b with
    | false =>
      obtain ⟨n1, o1⟩ := ihw E (by simpa [Holds2, occupied] using hE) hsent
      exact ⟨newsAt_append ((hy1.2 M).1 hf) n1, ownAt_append ((hz1.2 M).1 hf) o1⟩
    | true =>
      match E, hE with
      | a :: E, ⟨ha, hE⟩ =>
        obtain ⟨n1, o1⟩ := ihw E hE fun a' ha' => hsent a' (List.mem_cons_of_mem _ ha')
        have hw : EList (L := L) m κ F a [X.den M w.key.id, X.den M w.requests.id] := by
          rw [show [X.den M w.key.id, X.den M w.requests.id] = vs from hvs]; exact ha
        obtain ⟨hN, hQ⟩ := hb w List.mem_cons_self a hf hw
        simp only [List.flatMap_cons]
        exact ⟨newsAt_append ((hy1.2 M).2 κ F a (na a) hf hw (hsent a List.mem_cons_self) hN) n1,
          ownAt_append ((hz1.2 M).2 κ F a (qa a) hf hw hQ) o1⟩

end

/-- The start slots `starts` hold, in some order, the items `items` sorted by key; `reqs` are the items' requests in
that order. With `once`, at most one item starts requests. -/
def StartSlots (X : TermTable) (M : SolverModel) (L : Layout) (once : Bool) (m : MachineV T d e)
    (starts : List (StartSlot L m)) (reqs : List (Requester T × RequestV T e)) : Prop :=
  ∃ (α : Type) (κ : α → m.key.den0 T) (F : α → List (RequestV T e)) (E items : List α)
    (svX : List (Bool × List Val)), SlotsDen X M (starts.map StartSlot.slot) svX ∧
    Holds2 (EList (L := L) m κ F) E svX ∧ E.Perm items ∧ items.Pairwise (fun a b => Ty.cmp m.key (κ a) (κ b) = .lt) ∧
    (once = true → items.Pairwise fun a b => F a = [] ∨ F b = []) ∧ reqs = items.flatMap (sentList m κ F)

def StartsRel (X : TermTable) (M : SolverModel) (L : Layout) (once : Bool) :
    (ms : List (MachineV T d e)) → PerMachine (fun m => List (StartSlot L m)) ms →
    PerMachine (fun _ => List (Requester T × RequestV T e)) ms → Prop
  | [], .nil, .nil => True
  | m :: ms, .cons st sts, .cons reqs reqss => StartSlots X M L once m st reqs ∧ StartsRel X M L once ms sts reqss

/-- Where the machines' condition holds, their start slots hold the requests the machines' step sends. -/
theorem machines_starts {v : ServiceV T} {hd : v.data.termCoded = true} {he : v.event.termCoded = true}
    {X0 : TermTable} {data : Tm (L.sort v.data)} {now : Tm .int} {ev : Tm (L.sort v.event)} :
    (ms : List (MachineV T v.data v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs : PerMachine (fun m => Tm (L.sort m.table)) ms) → (∀ m ∈ ms, m.key.orderable T = true) →
    (∀ p ∈ mes.toSigma, p.2.Ok X0) → {st : Interning} → X0.Le st.tab → (∀ p ∈ xs.toSigma, p.2.Valid st.tab) →
    data.Valid st.tab → now.Valid st.tab → ev.Valid st.tab →
    Made st (encodeMachines L hd he ms mes xs data now ev st) fun X r =>
      ∀ M (dat : v.data.den0 T) (tnow : Int) (evv : v.event.den0 T) (sms : Step.Machines ms),
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree evv) (X.den M ev.id) →
        MachinesRel X M L ms xs sms → X.Holds M r.2 →
        ∃ reqss, StartsRel X M L false ms (r.1.map (·.starts)) reqss ∧
          reqss.toList.flatten = (sms.toSigma.map fun sm => (Step.machineStep dat tnow evv sm.1 sm.2).2).flatten
  | [], .nil, .nil, _, _, st, _, _, _, _, _ => by
    simp only [encodeMachines]
    exact Made.bind' tt_made fun t st1 h1 ht => Made.pure' fun X hX => fun M dat tnow evv sms _ _ _ _ _ => by
      cases sms; exact ⟨.nil, trivial, rfl⟩
  | m :: ms, .cons me mes, .cons x xs, hor, hme, st, h0, hxs, hdv, hnv, hev => by
    simp only [encodeMachines]
    have ho := hor m (by simp)
    have hm1 := encodeMachine_made m ho (hme ⟨m, me⟩ (by simp)) (hd := hd) (he := he) h0
      (hxs ⟨m, x⟩ (by simp)) hdv hnv hev
    refine Made.bind' hm1 fun ac st1 h1 hac => ?_
    obtain ⟨a, c⟩ := ac
    have hr := machines_starts (hd := hd) (he := he) ms mes xs (fun m' hm => hor m' (by simp [hm]))
      (fun p hp => hme p (by simp [hp])) (h0.trans h1) (fun p hp => (hxs p (by simp [hp])).le h1) (hdv.le h1)
      (hnv.le h1) (hev.le h1)
    have hr' := Made.and hr (encodeMachines_made (hd := hd) (he := he) ms mes xs (fun m' hm => hor m' (by simp [hm]))
      (fun p hp => hme p (by simp [hp])) (h0.trans h1) (fun p hp => (hxs p (by simp [hp])).le h1) (hdv.le h1)
      (hnv.le h1) (hev.le h1))
    refine Made.bind' hr' fun asc st2 h2 has => ?_
    obtain ⟨as, cs⟩ := asc
    refine Made.bind' (B.andT_holds ((hac _ (TermTable.Le.refl _)).2.2.1.le h2) (has _ (TermTable.Le.refl _)).2.2.2.1)
      fun c' st3 h3 hc' => Made.pure' fun X hX => fun M dat tnow evv sms hdat hnw hevr hms hc => ?_
    have hA := hac X (h2.trans (h3.trans hX))
    have hR := has X (h3.trans hX)
    cases sms with
    | cons insts sms =>
    obtain ⟨⟨tbl, htbl, hsm⟩, hrest⟩ := hms
    subst hsm
    obtain ⟨hc1, hc2⟩ := ((hc' X hX).2 M).1 hc
    obtain ⟨svX, E, hX', hh, hEp⟩ := ((hA.2.2.2 M dat tnow evv tbl hdat hnw hevr htbl).2 hc1).2
    obtain ⟨reqss, hst, hfl⟩ := hR.1 M dat tnow evv sms hdat hnw hevr hrest hc2
    refine ⟨.cons (Step.machineStep dat tnow evv m (instancesIn m tbl)).2 reqss, ⟨⟨m.key.den0 T, id,
      startedOf m (instancesOf m tbl) dat tnow evv, E, _, svX, hX', hh, hEp,
      sortBy_dedup_lt (comparable_of_orderable _ ho) (m.instances.fn (dat, ())), (fun h => by cases h),
      machineStep_requests m (Ty.isKeyable_of_orderable _ ho) (instancesIn m tbl) dat tnow evv⟩, hst⟩, ?_⟩
    simp [hfl]

theorem ranked_perm (m : MachineV T d e) {α β : Type} (κ : α → m.key.den0 T) {E items : List α} (hEp : E.Perm items)
    (hks : items.Pairwise fun a b => Ty.cmp m.key (κ a) (κ b) = .lt) (H : α → List β) (n0 : Nat) :
    (E.flatMap fun a => (H a).zipIdx (n0 + (E.map fun b => if Ty.cmp m.key (κ b) (κ a) = .lt then (H b).length
      else 0).sum)).Perm ((items.flatMap H).zipIdx n0) := by
  haveI : Std.OrientedCmp (fun a b : α => Ty.cmp m.key (κ a) (κ b)) :=
    ⟨fun {_ _} => Std.OrientedCmp.eq_swap (cmp := Ty.cmp m.key)⟩
  rw [zipIdx_ranked (fun a b : α => Ty.cmp m.key (κ a) (κ b)) H items hks n0]
  have hr : ∀ a, (E.map fun b => if Ty.cmp m.key (κ b) (κ a) = .lt then (H b).length else 0).sum =
      (items.map fun b => if Ty.cmp m.key (κ b) (κ a) = .lt then (H b).length else 0).sum :=
    fun a => (hEp.map _).sum_nat
  simp only [hr]
  exact List.Perm.flatMap_right _ hEp

theorem externalRequests_flatMap {α : Type} (G : α → List (Requester T × RequestV T e)) (l : List α) :
    Step.externalRequests (l.flatMap G) = l.flatMap fun a => Step.externalRequests (G a) := by
  simp [Step.externalRequests, List.filter_flatMap]

theorem queuedOf_flatMap {α : Type} (G : α → List (Requester T × RequestV T e)) (l : List α) :
    (Step.queuedOf (l.flatMap G)).map RequestV.own = l.flatMap fun a => (Step.queuedOf (G a)).map RequestV.own := by
  simp only [Step.queuedOf, List.filterMap_flatMap, List.map_flatMap]

theorem length_flatMap' {α β : Type} (H : α → List β) (l : List α) : (l.flatMap H).length = (l.map fun a => (H a).length).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem forall2_fst {α β : Type} {R : α → (α × β) → Prop} : {xs : List α} → {ps : List (α × β)} →
    Forall2 (fun x p => p.1 = x ∧ R x p) xs ps → ps.map (·.1) = xs
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨⟨h, _⟩, hs⟩ => by rw [List.map_cons, h, forall2_fst hs]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem slotsValid_of_mem {ss : List SmtSort} {X : TermTable} {α : Type} {f : α → Slot ss} {xs : List α}
    (h : SlotsValid X (xs.map f)) {x : α} (hx : x ∈ xs) : (f x).1.Valid X ∧ (f x).2.Valid X :=
  h _ (List.mem_map_of_mem hx)

theorem slotsValid_append_map {ss : List SmtSort} {X : TermTable} {α : Type} {f : α → Slot ss} {xs ys : List α}
    (h : SlotsValid X (xs.map f)) (h' : SlotsValid X (ys.map f)) : SlotsValid X ((xs ++ ys).map f) := by
  rw [List.map_append]
  intro sl hsl
  rcases List.mem_append.1 hsl with hsl | hsl
  · exact h sl hsl
  · exact h' sl hsl

/-- The next own request's place after the starts': `q` moved past the starts' own requests, read by the rest `K` of
the run. -/
theorem ownNext_bind {v : ServiceV T} {lf : LayoutFacts v} (senv : StepEnv L lf) {m : MachineV T d v.event}
    (me : MachineEnv L m) (ws : List (StartSlot L m)) {q : Tm .int} {st : Interning} (hq : q.Valid st.tab)
    (hws : ∀ w ∈ ws, w.flag.Valid st.tab ∧ w.requests.Valid st.tab) {β : Type} {K : Tm .int → B β}
    {Q : TermTable → β → Prop}
    (hK : ∀ q' st', st.tab.Le st'.tab → (∀ X, st'.tab.Le X → q'.Valid X ∧ ∀ M {α : Type} (κ : α → m.key.den0 T)
      (F : α → List (RequestV T v.event)) svX (E : List α) (q0 : Nat), SlotsDen X M (ws.map StartSlot.slot) svX →
      Holds2 (EList (L := L) m κ F) E svX → X.den M q.id = .int q0 →
      X.den M q'.id = .int ((q0 + (E.map fun a => (Step.queuedOf (sentList m κ F a)).length).sum : Nat) : Int)) →
      Made st' (K q' st') Q) :
    Made st ((if senv.requests.owns.isEmpty then (pure q >>= K) else
      (ownCount L senv.requests me ws >>= fun c => B.add q c >>= K)) st) Q := by
  split
  · rename_i ho
    exact hK q st (TermTable.Le.refl _) fun X hX => ⟨hq.le hX, fun M α κ F svX E q0 _ hE hq0 => by
      rw [queued_zero senv.requests ho hE]; simpa using hq0⟩
  · refine Made.bind' (ownCount_made senv me ws hws) fun c st1 h1 hc => ?_
    refine Made.bind' (B.add_made (hq.le h1) (hc _ (TermTable.Le.refl _)).1) fun q' st2 h2 hq' =>
      hK q' st2 (h1.trans h2) fun X hX => ⟨(hq' X hX).1, fun M α κ F svX E q0 hS hE hq0 => ?_⟩
    rw [(hq' X hX).2 M, hq0, (hc X (h2.trans hX)).2 M κ F svX E hS hE]
    simp [Val.toInt]

/-- The start slots' new pending entries and own requests, numbered from `n` and `q`: the external and own requests
the machines start, in machine order and within a machine by key. -/
theorem encodeStarts_made {P : List (AnySite T)} (hP : SitesUnique P) {v : ServiceV T} {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds)
    (senv : StepEnv L lf) :
    (ms : List (MachineV T d v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (sts : PerMachine (fun m => List (StartSlot L m)) ms) → {st : Interning} → senv.pdflt.Valid st.tab →
    (∀ p ∈ sts.toSigma, SlotsValid st.tab (p.2.map StartSlot.slot)) → {n q : Tm .int} → n.Valid st.tab →
    q.Valid st.tab →
    Made st (encodeStarts L lf os senv ms mes sts n q st) fun X r =>
      SlotsValid X (r.1.map PendingSlot.slot) ∧ r.2.1.Valid X ∧ SlotsValid X (r.2.2.1.map OwnSlot.slot) ∧
      r.2.2.2.Valid X ∧ ∀ M (reqss : PerMachine (fun _ => List (Requester T × RequestV T v.event)) ms),
        StartsRel X M L false ms sts reqss →
        (∀ x ∈ reqss.toList.flatten, x.2.Reach P) → (∀ x ∈ reqss.toList.flatten, ShapedFrom lf.shapes ds x.1 x.2) →
        ∀ n0 q0 : Nat, X.den M n.id = .int n0 → X.den M q.id = .int q0 →
        X.den M r.2.1.id = .int ((n0 + (Step.externalRequests reqss.toList.flatten).length : Nat) : Int) ∧
          NewsRel X M L lf ds r.1 (Step.externalRequests reqss.toList.flatten) n0 ∧
          X.den M r.2.2.2.id = .int ((q0 + (Step.queuedOf reqss.toList.flatten).length : Nat) : Int) ∧
          OwnRel X M L r.2.2.1 (Step.queuedOf reqss.toList.flatten) q0
  | [], .nil, .nil, st, _, _, n, q, hn, hq => by
    simp only [encodeStarts]
    refine Made.pure' fun X hX => ⟨fun _ h => (nomatch h), hn.le hX, fun _ h => (nomatch h), hq.le hX,
      fun M reqss _ _ _ n0 q0 hn0 hq0 => ?_⟩
    cases reqss
    exact ⟨by simpa using hn0, ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩,
      by simpa using hq0, ownRel_nil q0⟩
  | m :: ms, .cons me mes, .cons ws sts, st, hpd, hsts, n, q, hn, hq => by
    have hws0 : SlotsValid st.tab (ws.map StartSlot.slot) := hsts ⟨m, ws⟩ (by simp)
    have hws : ∀ {X : TermTable}, st.tab.Le X → ∀ w ∈ ws, w.flag.Valid X ∧ w.key.Valid X ∧ w.requests.Valid X :=
      fun hle w hw => have h := slotsValid_of_mem (hws0.le hle) hw; ⟨h.1, h.2.1, h.2.2.1⟩
    have hord := me.checks.order_ok
    simp only [encodeStarts]
    have hcR : ∀ st' : Interning, st.tab.Le st'.tab →
        Made st' ((ws.mapM (fun s => do pure (s, ← sizeT (← startSplit L senv.requests me s).1)) :
          B (List (StartSlot L m × Tm .int))) st')
          fun X cs => Forall2 (fun s (p : StartSlot L m × Tm .int) => p.1 = s ∧ p.2.Valid X ∧ ∀ M {α : Type}
            (κ : α → m.key.den0 T) (F : α → List (RequestV T v.event)),
            CountOk X M L m κ F (fun a => (Step.externalRequests (sentList m κ F a)).length) s p.2) ws cs :=
      fun st' h' => Made.mapM ws fun w hw st'' h'' => by
        have hw' := hws (h'.trans h'') w hw
        have e : (do pure (w, ← sizeT (← startSplit L senv.requests me w).1) : B _) =
            ((do sizeT (← startSplit L senv.requests me w).1 : B (Tm .int)) >>= fun c => pure (w, c)) := by
          simp only [bind_assoc]
        rw [e]
        exact Made.bind' (startExternals_made senv me w hw'.1 hw'.2.2) fun c _ _ hc =>
          Made.pure' fun X hX => ⟨rfl, (hc X hX).1, fun M α κ F => (hc X hX).2 M κ F⟩
    have hcO : ∀ st' : Interning, st.tab.Le st'.tab →
        Made st' ((ws.mapM (fun s => do pure (s, ← sizeT (← startSplit L senv.requests me s).2)) :
          B (List (StartSlot L m × Tm .int))) st')
          fun X cs => Forall2 (fun s (p : StartSlot L m × Tm .int) => p.1 = s ∧ p.2.Valid X ∧ ∀ M {α : Type}
            (κ : α → m.key.den0 T) (F : α → List (RequestV T v.event)),
            CountOk X M L m κ F (fun a => (Step.queuedOf (sentList m κ F a)).length) s p.2) ws cs :=
      fun st' h' => Made.mapM ws fun w hw st'' h'' => by
        have hw' := hws (h'.trans h'') w hw
        have e : (do pure (w, ← sizeT (← startSplit L senv.requests me w).2) : B _) =
            ((do sizeT (← startSplit L senv.requests me w).2 : B (Tm .int)) >>= fun c => pure (w, c)) := by
          simp only [bind_assoc]
        rw [e]
        exact Made.bind' (startOwns_made senv me w hw'.1 hw'.2.2) fun c _ _ hc =>
          Made.pure' fun X hX => ⟨rfl, (hc X hX).1, fun M α κ F => (hc X hX).2 M κ F⟩
    refine Made.bind' (hcR st (TermTable.Le.refl _)) fun cR st1 h1 hcR1 => ?_
    refine Made.bind' (hcO st1 h1) fun cO st2 h2 hcO2 => ?_
    have hfR := forall2_fst (hcR1 _ (TermTable.Le.refl _))
    have hfO := forall2_fst (hcO2 _ (TermTable.Le.refl _))
    have hvR : ∀ {X : TermTable}, st1.tab.Le X → ∀ p ∈ cR, p.1.key.Valid X ∧ p.2.Valid X := fun hle p hp => by
      obtain ⟨w, hw, rfl, hv, -⟩ := forall2_mem_right (hcR1 _ hle) p hp
      exact ⟨(hws (h1.trans hle) _ hw).2.1, hv⟩
    have hvO : ∀ {X : TermTable}, st2.tab.Le X → ∀ p ∈ cO, p.1.key.Valid X ∧ p.2.Valid X := fun hle p hp => by
      obtain ⟨w, hw, rfl, hv, -⟩ := forall2_mem_right (hcO2 _ hle) p hp
      exact ⟨(hws (h1.trans (h2.trans hle)) _ hw).2.1, hv⟩
    have l01 := h1.trans h2
    refine Made.bind' (startParts_made hP hshs senv (m := m) rfl me ws (hpd.le l01) (fun w hw => hws l01 w hw)
      (fun w hw st' h' => rankBase_made m hord (hn.le (l01.trans h')) (hvR (h2.trans h')) ((hws (l01.trans h') w hw).2.1))
      (fun w hw st' h' => rankBase_made m hord (hq.le (l01.trans h')) (hvO h') ((hws (l01.trans h') w hw).2.1)))
      fun SO st3 h3 hSO => ?_
    have l03 := l01.trans h3
    refine ownNext_bind senv me ws (hq.le l03) (fun w hw => ⟨(hws l03 w hw).1, (hws l03 w hw).2.2⟩)
      fun q' st4 h4 hq' => ?_
    have l04 := l03.trans h4
    refine Made.bind' (reqCount_made senv me ws fun w hw => ⟨(hws l04 w hw).1, (hws l04 w hw).2.2⟩)
      fun rc st5 h5 hrc => ?_
    refine Made.bind' (B.add_made (hn.le (l04.trans h5)) (hrc _ (TermTable.Le.refl _)).1) fun n1 st6 h6 hn1 => ?_
    have l06 := l04.trans (h5.trans h6)
    refine Made.bind' (encodeStarts_made hP hshs os senv ms mes sts (hpd.le l06)
      (fun p hp => (hsts p (by simp [hp])).le l06) (hn1 _ (TermTable.Le.refl _)).1
      ((hq' _ (TermTable.Le.refl _)).1.le (h5.trans h6))) fun r st7 h7 hr => ?_
    obtain ⟨rest, n', orest, q''⟩ := r
    refine Made.pure' fun X hX => ?_
    have l7 : st7.tab.Le X := hX
    have l6 : st6.tab.Le X := h7.trans l7
    have l5 : st5.tab.Le X := h6.trans l6
    have l4 : st4.tab.Le X := h5.trans l5
    have l3 : st3.tab.Le X := h4.trans l4
    have l2 : st2.tab.Le X := h3.trans l3
    obtain ⟨hSO1, hSO2, hSO⟩ := hSO X l3
    obtain ⟨hr1, hr2, hr3, hr4, hr⟩ := hr X l7
    refine ⟨slotsValid_append_map hSO1 hr1, hr2, slotsValid_append_map hSO2 hr3, hr4,
      fun M reqss hst hreach hshaped n0 q0 hn0 hq0 => ?_⟩
    cases reqss with
    | cons reqs reqss =>
    obtain ⟨hst1, hrest⟩ := hst
    obtain ⟨α, κ, F, E, items, svX, hX', hh, hEp, hks, -, rfl⟩ := hst1
    let H : α → List (Requester T × RequestV T v.event) := fun a => Step.externalRequests (sentList m κ F a)
    let Q : α → List (RequestV T v.event) := fun a => (Step.queuedOf (sentList m κ F a)).map RequestV.own
    have hmemE : ∀ a ∈ E, a ∈ items := fun a ha => hEp.mem_iff.1 ha
    have hsent : ∀ a ∈ E, ∀ x ∈ F a, x.Reach P ∧ ShapedFrom lf.shapes ds (.machine m.name ⟨m.key, κ a⟩) x := by
      intro a ha x hx
      have hmem : (Requester.machine m.name ⟨m.key, κ a⟩, x) ∈ items.flatMap (sentList m κ F) :=
        List.mem_flatMap.2 ⟨a, hmemE a ha, List.mem_map.2 ⟨x, hx, rfl⟩⟩
      exact ⟨hreach _ (by rw [PerMachine.toList_cons, List.flatten_cons]; exact List.mem_append_left _ hmem),
        hshaped _ (by rw [PerMachine.toList_cons, List.flatten_cons]; exact List.mem_append_left _ hmem)⟩
    let rk : (α → Nat) → α → Nat := fun W a =>
      (E.map fun b => if Ty.cmp m.key (κ b) (κ a) = .lt then W b else 0).sum
    have hcR' : ∀ p ∈ cR, CountOk X M L m κ F (fun a => (H a).length) p.1 p.2 := fun p hp => by
      obtain ⟨w, -, rfl, -, hc⟩ := forall2_mem_right (hcR1 X (h2.trans l2)) p hp
      exact hc M κ F
    have hcO' : ∀ p ∈ cO, CountOk X M L m κ F (fun a => (Q a).length) p.1 p.2 := fun p hp => by
      obtain ⟨w, -, rfl, -, hc⟩ := forall2_mem_right (hcO2 X l2) p hp
      simpa [Q] using hc M κ F
    have hXR : SlotsDen X M ((cR.map (·.1)).map StartSlot.slot) svX := by rw [hfR]; exact hX'
    have hXO : SlotsDen X M ((cO.map (·.1)).map StartSlot.slot) svX := by rw [hfO]; exact hX'
    obtain ⟨hnews, hown⟩ := hSO M κ F (fun a => n0 + rk (fun a => (H a).length) a)
      (fun a => q0 + rk (fun a => (Q a).length) a) svX E hX' hh hsent fun w _ a _ ha => by
        obtain ⟨zk, z, hz, hk, -⟩ := ha
        simp only [List.cons.injEq, and_true] at hz
        have hk' : RelV L m.key (Ty.up _ m.key_isStructureFree (κ a)) (X.den M w.key.id) := hz.1 ▸ hk
        refine ⟨fun rn hNB => ?_, fun rq hNQ => ?_⟩
        · rw [hNB M (κ a) hk' κ F _ svX E hXR hh hcR', hn0]; push_cast; rfl
        · rw [hNQ M (κ a) hk' κ F _ svX E hXO hh hcO', hq0]; push_cast; rfl
    have hN := newsAt_perm hnews (ranked_perm m κ hEp hks H n0)
    have hO := ownAt_perm hown (ranked_perm m κ hEp hks Q q0)
    rw [← externalRequests_flatMap] at hN
    rw [← queuedOf_flatMap] at hO
    have hlenR : (E.map fun a => (Step.externalRequests (sentList m κ F a)).length).sum =
        (Step.externalRequests (items.flatMap (sentList m κ F))).length := by
      rw [(hEp.map _).sum_nat, externalRequests_flatMap, length_flatMap']
    have hlenO : (E.map fun a => (Step.queuedOf (sentList m κ F a)).length).sum =
        (Step.queuedOf (items.flatMap (sentList m κ F))).length := by
      rw [(hEp.map _).sum_nat, ← List.length_map (f := RequestV.own), queuedOf_flatMap, length_flatMap']
      simp
    have hn' : X.den M n1.id = .int ((n0 + (Step.externalRequests (items.flatMap (sentList m κ F))).length : Nat) : Int) := by
      rw [(hn1 X l6).2 M, hn0, (hrc X l5).2 M κ F svX E hX' hh, hlenR]; simp [Val.toInt]
    have hq1 : X.den M q'.id = .int ((q0 + (Step.queuedOf (items.flatMap (sentList m κ F))).length : Nat) : Int) := by
      rw [(hq' X l4).2 M κ F svX E q0 hX' hh hq0, hlenO]
    obtain ⟨hn2, hnews2, hq2, ho2⟩ := hr M reqss hrest (fun x h => hreach x (by simp [h]))
      (fun x h => hshaped x (by simp [h])) _ _ hn' hq1
    have hfl : ∀ reqs reqs' : List (Requester T × RequestV T v.event),
        Step.externalRequests (reqs ++ reqs') = Step.externalRequests reqs ++ Step.externalRequests reqs' ∧
        Step.queuedOf (reqs ++ reqs') = Step.queuedOf reqs ++ Step.queuedOf reqs' := fun _ _ => by
      simp [Step.externalRequests, Step.queuedOf, List.filter_append, List.filterMap_append]
    rw [PerMachine.toList_cons, List.flatten_cons, (hfl _ _).1, (hfl _ _).2]
    refine ⟨?_, newsRel_append hN hnews2, ?_, ownRel_append hO ho2⟩
    · rw [hn2, List.length_append]; congr 2; omega
    · rw [hq2, List.length_append]; congr 2; omega

end

section
variable {L : Layout} {M : SolverModel} {e : Ty}

theorem zipIdx_snd {α : Type} : (l : List α) → (n : Nat) → (l.zipIdx n).map (·.2) = List.range' n l.length
  | [], _ => rfl
  | _ :: l, n => by simp [List.zipIdx_cons, zipIdx_snd l (n + 1), List.range'_succ]

end

/-- The pending table after the step: the new entries moved into the free slots. The condition is exact for the
entries fitting; where it holds, the table holds the old entries and one written entry per new request. -/
theorem encodePending_made {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {ds : List (String × (ExternalDeclaredV T))}
    (senv : StepEnv L lf) {pending : Tm (L.sort (pendingTable T))} {news : List (PendingSlot L T)} {st : Interning}
    (hp : pending.Valid st.tab) (hn : SlotsValid st.tab (news.map PendingSlot.slot)) :
    Made st (encodePending L senv pending news st) fun X r => r.1.Valid X ∧ r.2.Valid X ∧
      ∀ M (ps0 : List (Step.Pending T v.event)) (reqs : List (Requester T × RequestV T v.event)) sv
        (zs : List ((Ty.dsl .fresh []).den lf.table × (pendingEntry T).den lf.table))
        (xs : List ((Requester T × RequestV T v.event) × Nat)) (n0 : Nat),
        PendingRel L lf (X.den M pending.id) ps0 → SlotsDen X M (news.map PendingSlot.slot) sv →
        (∀ p ∈ sv, p.2.length = 2) → Holds2 (ETab (T := lf.table) L (.dsl .fresh []) (pendingEntry T)) zs sv →
        xs.Perm (reqs.zipIdx n0) → Forall2 (WritesEntry lf ds) xs zs →
        (X.Holds M r.2 ↔ ps0.length + reqs.length ≤ L.count (pendingTable T)) ∧
        (X.Holds M r.2 → (∀ p ∈ ps0, p.id < n0) → (ps0.map (·.id)).Nodup →
          ∃ ps, Forall2 (Step.Writes ds) (reqs.zipIdx n0) ps ∧ PendingRel L lf (X.den M r.1.id) (ps0 ++ ps)) := by
  simp only [encodePending]
  have h1 := senv.hT
  have hdt := collD_dtOf h1
  refine Made.bind' (slotsOf_made hp) fun U st1 h1' hU => ?_
  refine Made.bind' (moveAll_made (ETab (T := lf.table) L (.dsl .fresh []) (pendingEntry T)) _ _ (hn.le h1')
    (hU _ (TermTable.Le.refl _)).1) fun mv st2 h2 hmv => ?_
  refine Made.bind' (slotsTerm_made (hmv _ (TermTable.Le.refl _)).1) fun t st3 h3 ht => Made.pure' fun X hX => ?_
  obtain ⟨-, hmv2, hmove, hexact⟩ := hmv X (h3.trans hX)
  obtain ⟨-, -, hUd⟩ := hU X (h2.trans (h3.trans hX))
  refine ⟨(ht X hX).1, hmv2, fun M ps0 reqs sv zs xs n0 hpend hS hw hh hxs hq => ?_⟩
  obtain ⟨tbl, htbl, hlist⟩ := hpend
  obtain ⟨d', n', dt', sv0, hc0, hl, hv, hw0, ys0, hp0, hh0⟩ := (RelWith_table L).1 htbl
  obtain ⟨rfl, rfl, rfl⟩ := Layout.coll?_det (collD_coll h1) hc0
  have hT := hUd M sv0 (by rw [hv, hdt]) hl hw0
  have hc : L.count (pendingTable T) = senv.nT := by simp [Layout.count, (collD_ok h1).1]
  refine ⟨?_, fun hcH hbelow hnd => ?_⟩
  · rw [hexact M sv sv0 hS hw hT hw0, ← holds2_length hh, ← holds2_length hh0, ← forall2_length hq, hxs.length_eq,
      List.length_zipIdx, hp0.length_eq, hl, ← hlist.length_eq, pendingList, List.length_map, hc]
    omega
  obtain ⟨tv', zs', hS', hl', hw', hperm, hh'⟩ := hmove M sv zs sv0 ys0 hS hw hh hT hw0 hh0 hcH
  obtain ⟨zs'', hzp, hq'⟩ := forall2_perm hxs (forall2_flip hq)
  have hq'' := forall2_flip hq'
  refine ⟨zs''.map fun y => pendingOf lf.shapes y.1 (lf.entry y.2),
    forall2_map_right (R := fun a y => Step.Writes ds a (pendingOf lf.shapes y.1 (lf.entry y.2))) _ (fun _ _ h => h)
      (forall2_imp (fun _ _ h => h.2) hq''), ?_⟩
  let key : (Ty.dsl .fresh []).den lf.table × (pendingEntry T).den lf.table → Nat := fun y => y.1
  have hkeysNew : zs.map key = xs.map (·.2) := (forall2_map_eq (·.2) key (fun _ _ h => h.1.symm) hq).symm
  have hkeysOld : (ys0.map key).Perm (ps0.map (·.id)) := by
    refine List.Perm.trans ?_ (hlist.map _)
    simp only [pendingList, List.map_map]
    have : ((·.id) ∘ fun y : (Ty.dsl .fresh []).den lf.table × (pendingEntry T).den lf.table =>
      pendingOf lf.shapes y.1 (lf.entry y.2)) = key := funext fun y => pendingOf_id _ _ _
    rw [this]
    exact hp0.map _
  have hnew : (zs.map key).Perm (List.range' n0 reqs.length) := by
    rw [hkeysNew, ← zipIdx_snd]
    exact hxs.map _
  have hkeys : (zs'.map key).Nodup := by
    refine (hperm.map _).nodup_iff.2 ?_
    rw [List.map_append, List.nodup_append]
    refine ⟨(hnew.nodup_iff).2 List.nodup_range', (hkeysOld.nodup_iff).2 hnd, ?_⟩
    intro a ha b hb
    have h1 := List.mem_range'_1.1 (hnew.mem_iff.1 ha)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hkeysOld.mem_iff.1 hb)
    have := hbelow p hp
    omega
  let tbl' : PendingVal lf := ⟨zs', by
    refine List.Pairwise.imp ?_ (List.pairwise_map.1 hkeys)
    intro a b hab
    have h1 : ¬ (a.1 : Nat) = b.1 := hab
    refine ⟨?_, ?_⟩
    · change (@BEq.beq Nat _ a.1 b.1) = false
      exact beq_false_of_ne h1
    · change (@BEq.beq Nat _ b.1 a.1) = false
      exact beq_false_of_ne (Ne.symm h1)⟩
  refine ⟨tbl', (table_mk (x := tbl') h1 (ht X hX).1 ((ht X hX).2 M tv' hS') (by rw [hl', hl]) hw'
    (List.Perm.refl _) hh').2, ?_⟩
  simp only [pendingList]
  refine (hperm.map _).trans ?_
  rw [List.map_append]
  refine (List.perm_append_comm).trans (List.Perm.append ((hp0.map _).trans hlist) ?_)
  exact (hzp.map _).symm

section
variable (L : Layout) {e : Ty}

def belowT {L : Layout} (S : List (PendingSlot L T)) (n : Tm .int) : B (Tm .bool) := do
  B.allT (← S.mapM fun s => do B.or (← B.not s.flag) (← B.lt s.id n))

def pendingBelowT {v : ServiceV T} (lf : LayoutFacts v) (pending : Tm (L.sort (pendingTable T))) (nextId : Tm .int) :
    EncM (Tm .bool) := do
  let (_, n, dt) ← (ExceptT.mk (pure (collD L lf.table (pendingTable T) [.dsl .fresh [], pendingEntry T])) : EncM _)
  belowT (← pendingSlotsOf L T (L.dtOf (pendingTable T)) dt n pending) nextId


/-- The condition that every occupied slot's id is below `n`. -/
theorem belowT_made {L : Layout} {T' : TypeTable} {w : Ty} {n : Tm .int} {st : Interning} (hn : n.Valid st.tab)
    {S : List (PendingSlot L T)} (hS : SlotsValid st.tab (S.map PendingSlot.slot)) :
    Made st (belowT S n st) fun X r => r.Valid X ∧ ∀ M (n0 : Nat) sv (ys : List ((Ty.dsl .fresh []).den T' × w.den T')),
      X.den M n.id = .int (n0 : Int) → SlotsDen X M (S.map PendingSlot.slot) sv →
      Holds2 (ETab (T := T') L (.dsl .fresh []) w) ys sv → (X.Holds M r ↔ ∀ y ∈ ys, @LT.lt Nat _ y.1 n0) := by
  simp only [belowT]
  refine Made.bind' (Made.mapM (R := fun (s : PendingSlot L T) X (c : Tm .bool) => c.Valid X ∧ ∀ M,
      X.den M c.id = .bool (!(X.den M s.flag.id).toBool || decide ((X.den M s.id.id).toInt < (X.den M n.id).toInt))) S
    fun s hs st' h' => ?_) fun cs st1 h1 hcs => ?_
  · have hv := hS _ (List.mem_map_of_mem hs)
    refine Made.bind' (B.not_made (hv.1.le h')) fun a st2 h2 ha => ?_
    refine Made.bind' (B.lt_made (hv.2.1.le (h'.trans h2)) (hn.le (h'.trans h2))) fun b st3 h3 hb => ?_
    refine (B.or_made (ha _ h3).1 (hb _ (TermTable.Le.refl _)).1).mono fun X c hX hc => ⟨hc.1, fun M => ?_⟩
    have l3 := (B.or_made (ha _ h3).1 (hb _ (TermTable.Le.refl _)).1).le.trans hX
    rw [hc.2 M, (ha X (h3.trans l3)).2 M, (hb X l3).2 M]
    rfl
  refine (B.allT_made fun c hc => ?_).mono fun X r hX hr => ⟨hr.1, fun M n0 sv ys hn0 hSd hy => ?_⟩
  · obtain ⟨_, -, h⟩ := forall2_mem_right (hcs _ (TermTable.Le.refl _)) c hc; exact h.1
  have hcs' := hcs X ((B.allT_made fun c hc => by
    obtain ⟨_, -, h⟩ := forall2_mem_right (hcs _ (TermTable.Le.refl _)) c hc; exact h.1).le.trans hX)
  rw [hr.2 M]
  clear hr hcs hS hX
  induction S generalizing cs sv ys with
  | nil =>
    cases cs with
    | cons _ _ => exact hcs'.elim
    | nil =>
    cases sv with
    | cons _ _ => exact hSd.elim
    | nil => cases ys with
      | nil => simp
      | cons _ _ => exact hy.elim
  | cons s S ih =>
    match cs, sv, hcs', hSd with
    | c :: cs, (b, vs) :: sv, ⟨hc, hcs'⟩, ⟨hf, hx, hSd⟩ =>
    have hc' : X.Holds M c ↔ (b = true → (X.den M s.id.id).toInt < n0) := by
      simp only [TermTable.Holds, hc.2 M, hf, hn0, Val.toBool, Val.toInt]
      cases b <;> simp
    have ih' := ih cs sv
    rw [List.forall_mem_cons]
    cases b with
    | false =>
      refine (and_iff_right_of_imp ?_).trans (ih' ys hSd (by simpa [Holds2, occupied] using hy) hcs')
      intro _; exact hc'.2 fun h => nomatch h
    | true =>
      match ys, hy with
      | y :: ys, ⟨⟨zk, zv, hvs, hk, _⟩, hy⟩ =>
        have ha : X.den M s.id.id = zk := by
          have := hx.trans hvs; simp only [SlotItems.dens, List.cons.injEq] at this; exact this.1
        have hk : zk = .int (Int.ofNat y.1) := (RelWith_dsl L).1 hk
        have e1 : X.Holds M c ↔ @LT.lt Nat _ y.1 n0 := by
          rw [hc', ha, hk]; simp only [Val.toInt, forall_const]; exact Int.ofNat_lt
        exact (and_congr e1 (ih' ys hSd hy hcs')).trans (List.forall_mem_cons (p := fun (y : Ty.den T' (Ty.dsl Dsl.fresh []) × Ty.den T' w) => @LT.lt Nat _ y.1 n0)).symm

/-- The condition that every pending entry's id is below `nextId`. -/
theorem pendingBelowT_made {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {pending : Tm (L.sort (pendingTable T))}
    {nextId : Tm .int} {st : Interning} (hp : pending.Valid st.tab) (hn : nextId.Valid st.tab) :
    MadeOk st ((pendingBelowT L lf pending nextId).run st) fun X t => t.Valid X ∧ ∀ M
      (ps0 : List (Step.Pending T v.event)) (n0 : Nat), PendingRel L lf (X.den M pending.id) ps0 →
      X.den M nextId.id = .int (n0 : Int) → (X.Holds M t ↔ ∀ p ∈ ps0, p.id < n0) := by
  unfold pendingBelowT
  refine MadeOk.bind (P := fun _ (a : Nat × Nat × Nat) =>
    collD L lf.table (pendingTable T) [.dsl .fresh [], pendingEntry T] = .ok a)
    ⟨TermTable.Le.refl _, fun T hT a ha => ha⟩ fun a st1 h1 ha => ?_
  obtain ⟨d, n, dt⟩ := a
  have hc := ha _ (TermTable.Le.refl _)
  refine MadeOk.bind (MadeOk.ofB (pendingSlotsOf_made L T (n := n) (dt := dt) (hp.le h1))) fun S st2 h2 hS => ?_
  refine MadeOk.ofB ((belowT_made (T' := lf.table) (w := pendingEntry T) (hn.le (h1.trans h2))
    (hS _ (TermTable.Le.refl _)).1).mono fun X t hX ht => ⟨ht.1, fun M ps0 n0 hpend hn0 => ?_⟩)
  have hS' := hS X ((belowT_made (T' := lf.table) (w := pendingEntry T) (hn.le (h1.trans h2))
    (hS _ (TermTable.Le.refl _)).1).le.trans hX)
  obtain ⟨tbl, htbl, hlist⟩ := hpend
  obtain ⟨d', n', dt', sv0, hc0, hl, hv, hw0, ys0, hp0, hh0⟩ := (RelWith_table L).1 htbl
  obtain ⟨rfl, rfl, rfl⟩ := Layout.coll?_det (collD_coll hc) hc0
  rw [ht.2 M n0 sv0 ys0 hn0 (hS'.2 M sv0 (by rw [hv, collD_dtOf hc]) hl hw0) hh0]
  simp only [← hlist.mem_iff, pendingList, List.mem_map]
  constructor
  · rintro h _ ⟨y, hy, rfl⟩
    exact lt_of_eq_of_lt (pendingOf_id _ _ _) (h y (hp0.mem_iff.2 hy))
  · intro h y hy
    exact lt_of_eq_of_lt (pendingOf_id lf.shapes y.1 _).symm (h _ ⟨y, hp0.mem_iff.1 hy, rfl⟩)

end

end Tazuna.Smt
