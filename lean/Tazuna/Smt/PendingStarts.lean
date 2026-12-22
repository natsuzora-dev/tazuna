import Tazuna.Smt.StepEnv
import Tazuna.Smt.Own
import Tazuna.Smt.EncodeExact
import Tazuna.Semantics.Start

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure PendingSlot (L : Layout) (T : TypeTable) where
  flag : Tm .bool
  id : Tm .int
  entry : Tm (L.sort (pendingEntry T))

def PendingSlot.slot {L : Layout} (s : PendingSlot L T) :
    Slot [L.sort (.dsl .fresh []), L.sort (pendingEntry T)] := (s.flag, s.id, s.entry, ())

/-- The pending slots `S`, each flag also requiring `f`. -/
def gatePending {L : Layout} {t : TermTable} (f : TmIn t .bool)
    (S : SlotsBy (PendingSlot.slot (L := L) (T := T)) t) : Grown t (SlotsBy (PendingSlot.slot (L := L) (T := T))) :=
  G.gate PendingSlot.slot (fun s g => { s with flag := g }) (fun _ _ => rfl) f S

theorem gatePending_keeps {L : Layout} {t : TermTable} (f : TmIn t .bool)
    (S : SlotsBy (PendingSlot.slot (L := L) (T := T)) t) :
    (gatePending f S).Keeps fun X r => Gated X f.tm (S.val.map PendingSlot.slot) (r.val.map PendingSlot.slot) :=
  G.gate_keeps _ _ _ f S

/-- The slot `i` of the pending table `w`: its flag, its request's id and its entry. -/
def pendingSlotV (M : SolverModel) (d dt i : Nat) (w : Val) : Val × Val × Val :=
  (M.sel dt 0 0 (M.sel d 0 i w), M.sel dt 0 1 (M.sel d 0 i w), M.sel dt 0 2 (M.sel d 0 i w))

/-- The slot `i` of the pending table `s`. -/
def pendingSlotAt (L : Layout) (T : TypeTable) (d dt i : Nat) {t : TermTable} (s : TmIn t (.dt d)) :
    Grown t (In (SlotOf (PendingSlot.slot (L := L) (T := T)))) :=
  (G.sel (s := .dt dt) d 0 i s).bind fun _ x =>
  (G.sel (s := .bool) dt 0 0 x).bind fun h2 f =>
  (G.sel (s := L.sort (.dsl .fresh [])) dt 0 1 (x.lift h2)).bind fun h3 id =>
  (G.sel (s := L.sort (pendingEntry T)) dt 0 2 (x.lift (h2.trans h3))).bind fun h4 e =>
  .pure ⟨⟨f.tm, id.tm, e.tm⟩, f.valid.le (h3.trans h4), id.valid.le h4, e.valid, trivial⟩

theorem pendingSlotAt_keeps (L : Layout) (T : TypeTable) {d dt : Nat} (i : Nat) {t : TermTable} (s : TmIn t (.dt d)) :
    (pendingSlotAt L T d dt i s).Keeps fun X p => ∀ M,
      (X.den M p.val.flag.id, X.den M p.val.id.id, X.den M p.val.entry.id) = pendingSlotV M d dt i (X.den M s.id) := by
  unfold pendingSlotAt
  refine Grown.Keeps.bind (G.sel_keeps _) fun h1 x hx => ?_
  refine Grown.Keeps.bind (G.sel_keeps _) fun h2 f hf => ?_
  refine Grown.Keeps.bind (G.sel_keeps _) fun h3 id hid => ?_
  refine Grown.Keeps.bind (G.sel_keeps _) fun h4 e he X hX M => ?_
  have e1 := hx X (by le_chain) M
  have e2 := hf X (by le_chain) M
  have e3 := hid X (by le_chain) M
  have e4 := he X hX M
  simp only [TmIn.lift_id, e1] at e2 e3 e4
  simp only [Grown.pure, pendingSlotV, TmIn.tm, e2, e3, e4]

/-- What a run of requests adds to a step: the new pending entries and own requests, and the id and place after them. -/
structure SendsIn (L : Layout) (T : TypeTable) (e : Ty) (t : TermTable) where
  news : SlotsBy (PendingSlot.slot (L := L) (T := T)) t
  nextId : TmIn t .int
  owns : OwnsIn L e t
  queued : TmIn t .int

/-- Nothing sent: the id and place as they were. -/
def SendsIn.none {L : Layout} {e : Ty} {t : TermTable} (n q : TmIn t .int) : SendsIn L T e t :=
  ⟨⟨[], slotsValid_nil⟩, n, ⟨[], slotsValid_nil⟩, q⟩

/-- What `a` sent, then `b`, numbered from where `a` ended. -/
def SendsIn.append {L : Layout} {e : Ty} {t u : TermTable} (a : SendsIn L T e t) (h : t.Le u) (b : SendsIn L T e u) :
    SendsIn L T e u :=
  ⟨slotsAppend a.news h b.news, b.nextId, slotsAppend a.owns h b.owns, b.queued⟩

@[inline] def SendsIn.lift {L : Layout} {e : Ty} {t u : TermTable} (s : SendsIn L T e t) (h : t.Le u) : SendsIn L T e u :=
  ⟨s.news.lift h, s.nextId.lift h, s.owns.lift h, s.queued.lift h⟩

/-- A machine's start slots in `t`. -/
abbrev StartsIn (L : Layout) {d e : Ty} (m : MachineV T d e) := SlotsBy (StartSlot.slot (L := L) (m := m))

section
variable (L : Layout) {d e : Ty}

/-- The pending entries of the external requests in `S`, numbered from `n`, and the number after them. `js` gives each
request constructor its entry's shape, and `keyT` the fields of the requester's key, of datatype `dk`. -/
def externalSlots {v : ServiceV T} {lf : LayoutFacts v} (senv : StepEnv L lf) (dk : Nat) (js : List (Option Nat)) :
    {t : TermTable} → TmIn t (L.sort (pendingEntry T)) → ArgsIn t →
    (S : List (Slot [L.sort (.dsl .request [v.event])])) → SlotsValid t S → TmIn t .int →
    Grown t (fun u => SlotsBy (PendingSlot.slot (L := L) (T := T)) u × TmIn u .int)
  | _, _, _, [], _, n => .pure (⟨[], slotsValid_nil⟩, n)
  | _, dflt, keyT, (f, x, ()) :: S, hS, n =>
    have hv := slotsValid_cons.1 hS
    (entryT L senv.dE senv.dP dk (dflt.cast (by rw [← Layout.dtOf_eq senv.hPE]; rfl)) keyT
      (TmIn.cast (by rw [← Layout.dtOf_eq senv.hE]) ⟨x.id, hv.1.2.1⟩) (senv.requests.externals.zip js)).bind
      fun h1 en =>
    (G.nextT (n.lift h1) ⟨f.id, hv.1.1.le h1⟩).bind fun h2 n' =>
    have l2 := h1.trans h2
    (externalSlots senv dk js (dflt.lift l2) (keyT.lift l2) S (hv.2.le l2) n').bind fun h3 r =>
    have l3 := l2.trans h3
    have hs : SmtSort.dt senv.dP = L.sort (pendingEntry T) := by rw [← Layout.dtOf_eq senv.hPE]; rfl
    .pure (⟨⟨f, n.tm, en.tm.cast hs⟩ :: r.1.val,
      slotsValid_cons.2 ⟨⟨hv.1.1.le l3, n.valid.le l3, (en.valid.le (h2.trans h3)).cast hs, trivial⟩, r.1.valid⟩⟩, r.2)

/-- A start's external requests, and the service's own. -/
def splitStart (K : RequestKeys L e) {m : MachineV T d e} (me : MachineEnv L m) {t : TermTable} (w : StartIn L m t) :
    Grown t (fun u => RequestsIn L e u × RequestsIn L e u) :=
  (startItems me.requests.dt me.requests.n w).bind fun _ S => splitItems K S

/-- How many requests each start holds: the service's own with `own`, else the external ones. -/
def startCounts (K : RequestKeys L e) (own : Bool) {m : MachineV T d e} (me : MachineEnv L m) {t : TermTable}
    (ws : StartsIn L m t) : Grown t (TmsIn .int) :=
  G.mapT TmIn.plain ws.val fun h _ hw =>
    (splitStart L K me (slotMem ws h hw)).bind fun _ SP => G.sizeT (if own then SP.2 else SP.1)

/-- The number after the starts' own requests, `cs` of each: `q` where the layout has none. -/
def ownNext (K : RequestKeys L e) {t : TermTable} (q : TmIn t .int) (cs : TmsIn .int t) : Grown t (TmIn · .int) :=
  if K.owns.isEmpty then .pure q else (G.sumT cs).bind fun h c => G.add (q.lift h) c

/-- The starts' new pending entries, each start's numbered from what `nb` builds. -/
def startNews {v : ServiceV T} {lf : LayoutFacts v} (senv : StepEnv L lf) {m : MachineV T d v.event}
    (me : MachineEnv L m) (js : List (Option Nat)) {t : TermTable} (dflt : TmIn t (L.sort (pendingEntry T)))
    (ws : StartsIn L m t) (nb : {u : TermTable} → t.Le u → StartIn L m u → Grown u (TmIn · .int)) :
    Grown t (SlotsBy (PendingSlot.slot (L := L) (T := T))) :=
  (G.mapT (fun s => s) ws.val fun h _ hw =>
    (splitStart L senv.requests me (slotMem ws h hw)).bind fun h1 SP =>
    (nb (h.trans h1) (slotMem ws (h.trans h1) hw)).bind fun h2 n =>
    have l := h.trans (h1.trans h2)
    (externalSlots L senv me.keyTuple.d js (dflt.lift l) (.cons (StartIn.key (slotMem ws l hw)) .nil) SP.1.val
      (SP.1.valid.le h2) n).bind fun _ p => .pure p.1).bind fun _ ps => .pure (slotsFlat ps)

/-- The starts' own requests, each start's placed from what `qb` builds. -/
def startOwns (K : RequestKeys L e) {m : MachineV T d e} (me : MachineEnv L m) {t : TermTable}
    (ws : StartsIn L m t) (qb : {u : TermTable} → t.Le u → StartIn L m u → Grown u (TmIn · .int)) :
    Grown t (OwnsIn L e) :=
  (G.mapT (fun s => s) ws.val fun h _ hw =>
    (splitStart L K me (slotMem ws h hw)).bind fun h1 SP =>
    (qb (h.trans h1) (slotMem ws (h.trans h1) hw)).bind fun h2 q =>
    (ownSlots SP.2.val (SP.2.valid.le h2) q).bind fun _ p => .pure p.1).bind fun _ ps => .pure (slotsFlat ps)

/-- What one machine's starts send: within the machine by key, numbered from `n` and `q`. -/
def machineSends {v : ServiceV T} {lf : LayoutFacts v} (senv : StepEnv L lf) {m : MachineV T d v.event}
    (me : MachineEnv L m) (js : List (Option Nat)) {t : TermTable} (dflt : TmIn t (L.sort (pendingEntry T)))
    (ws : StartsIn L m t) (n q : TmIn t .int) : Grown t (SendsIn L T v.event) :=
  (startCounts L senv.requests false me ws).bind fun h1 cR =>
  (startCounts L senv.requests true me (ws.lift h1)).bind fun h2 cO =>
  have l2 := h1.trans h2
  have hw := List.forall_mem_map.1 (ws.valid.le l2)
  let ext : CountsIn L m _ := ⟨ws.val.zip cR.val, zip_valid hw (cR.lift h2).valid⟩
  let own : CountsIn L m _ := ⟨ws.val.zip cO.val, zip_valid hw cO.valid⟩
  (startNews L senv me js (dflt.lift l2) (ws.lift l2) fun h w =>
    rankBase me.checks (n.lift (l2.trans h)) (ext.lift h) w.key).bind fun h3 ps =>
  (startOwns L senv.requests me (ws.lift (l2.trans h3)) fun h w =>
    rankBase me.checks (q.lift (l2.trans (h3.trans h))) (own.lift (h3.trans h)) w.key).bind fun h4 os =>
  have l4 := l2.trans (h3.trans h4)
  (ownNext L senv.requests (q.lift l4) (cO.lift (h3.trans h4))).bind fun h5 q' =>
  (G.sumT (cR.lift (h2.trans (h3.trans (h4.trans h5))))).bind fun h6 c =>
  (G.add (n.lift (l4.trans (h5.trans h6))) c).bind fun h7 n' =>
  .pure ⟨ps.lift (h4.trans (h5.trans (h6.trans h7))), n', os.lift (h5.trans (h6.trans h7)), q'.lift (h6.trans h7)⟩

/-- What the machines' starts send, in machine order. -/
def encodeStarts {v : ServiceV T} (lf : LayoutFacts v) {ds : List (String × (ExternalDeclaredV T))}
    (os : Owners L v.event ds) (senv : StepEnv L lf) :
    (ms : List (MachineV T d v.event)) → PerMachine (MachineEnv L) ms →
    (sts : PerMachine (fun m => List (StartSlot L m)) ms) → {t : TermTable} →
    (∀ p ∈ sts.toSigma, SlotsValid t (p.2.map StartSlot.slot)) → TmIn t (L.sort (pendingEntry T)) → (n q : TmIn t .int) →
    Grown t (SendsIn L T v.event)
  | [], .nil, .nil, _, _, _, n, q => .pure (.none n q)
  | m :: ms, .cons me mes, .cons st sts, _, h, dflt, n, q =>
    (machineSends L senv me (shapeIdxs lf.shapes os ⟨[m.key], .machine m.name m.key⟩) dflt ⟨st, h ⟨m, st⟩ (by simp)⟩
      n q).bind fun h1 a =>
    (encodeStarts lf os senv ms mes sts (fun p hp => (h p (by simp [hp])).le h1) (dflt.lift h1) a.nextId a.queued).bind
      fun h2 b => .pure (a.append h2 b)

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

/-- The requests of one side: the service's own with `own`, else the external ones. -/
abbrev sideOf (own : Bool) (reqs : List (RequestV T e)) : List (RequestV T e) := reqs.filter fun x => own == !x.isExternal

/-- The external requests among those of one requester are its external side. -/
theorem externalRequests_from (r : Requester T) (xs : List (RequestV T e)) :
    Step.externalRequests (xs.map (r, ·)) = (sideOf false xs).map (r, ·) := by
  simp only [Step.externalRequests, List.filter_map]
  congr 2; funext x; cases h : x.isExternal <;> simp [h]

/-- The own requests among those of one requester are its own side. -/
theorem queuedOf_from (r : Requester T) (xs : List (RequestV T e)) :
    (Step.queuedOf (xs.map (r, ·))).map RequestV.own = sideOf true xs := by
  rw [Step.queuedOf_request]
  simp only [List.filter_map, List.map_map]
  refine (List.map_id'' (fun _ => rfl) _).trans ?_
  congr 1; funext x; cases h : x.isExternal <;> simp [h]

theorem externalRequests_append (a b : List (Requester T × RequestV T e)) :
    Step.externalRequests (a ++ b) = Step.externalRequests a ++ Step.externalRequests b := by simp [Step.externalRequests]

theorem queuedOf_append (a b : List (Requester T × RequestV T e)) :
    Step.queuedOf (a ++ b) = Step.queuedOf a ++ Step.queuedOf b := by simp [Step.queuedOf]

/-- What a run sent for `reqs`, numbered from `n0` and `q0`: their external requests' entries and their own requests,
and the id and place after them. -/
def SentAt (X : TermTable) (M : SolverModel) {v : ServiceV T} (lf : LayoutFacts v)
    (ds : List (String × (ExternalDeclaredV T))) {t : TermTable} (r : SendsIn L T v.event t)
    (reqs : List (Requester T × RequestV T v.event)) (n0 q0 : Nat) : Prop :=
  X.den M r.nextId.id = .int ((n0 + (Step.externalRequests reqs).length : Nat) : Int) ∧
    NewsRel X M L lf ds r.news.val (Step.externalRequests reqs) n0 ∧
    X.den M r.queued.id = .int ((q0 + (Step.queuedOf reqs).length : Nat) : Int) ∧
    OwnRel X M L r.owns.val (Step.queuedOf reqs) q0

section
variable {X : TermTable} {v : ServiceV T} {lf : LayoutFacts v} {ds : List (String × (ExternalDeclaredV T))}

theorem newsAt_nil : NewsAt X M L lf ds [] [] :=
  ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩

/-- What one requester sent: its external requests' entries and its own requests. -/
theorem SentAt.of_sides {t : TermTable} {s : SendsIn L T v.event t} {r : Requester T} {reqs : List (RequestV T v.event)}
    {n0 q0 : Nat}
    (hn : X.den M s.nextId.id = .int ((n0 + (sideOf false reqs).length : Nat) : Int) ∧
      NewsRel X M L lf ds s.news.val ((sideOf false reqs).map (r, ·)) n0)
    (hq : X.den M s.queued.id = .int ((q0 + (sideOf true reqs).length : Nat) : Int) ∧
      OwnAt X M L s.owns.val ((sideOf true reqs).zipIdx q0)) : SentAt X M lf ds s (reqs.map (r, ·)) n0 q0 := by
  have e : (Step.queuedOf (reqs.map (r, ·))).length = (sideOf true reqs).length := by
    rw [← queuedOf_from r, List.length_map]
  unfold SentAt OwnRel
  rw [externalRequests_from, queuedOf_from, e, List.length_map]
  exact ⟨hn.1, hn.2, hq.1, hq.2⟩

theorem SentAt.none {t : TermTable} {n q : TmIn t .int} {n0 q0 : Nat} (hn : X.den M n.id = .int n0)
    (hq : X.den M q.id = .int q0) : SentAt X M lf ds (.none (L := L) n q) [] n0 q0 :=
  ⟨hn, newsAt_nil, hq, ownRel_nil q0⟩

theorem SentAt.append {t u : TermTable} {a : SendsIn L T v.event t} {h : t.Le u} {b : SendsIn L T v.event u}
    {reqs reqs' : List (Requester T × RequestV T v.event)} {n0 q0 : Nat} (ha : SentAt X M lf ds a reqs n0 q0)
    (hb : ∀ n1 q1 : Nat, X.den M a.nextId.id = .int n1 → X.den M a.queued.id = .int q1 →
      SentAt X M lf ds b reqs' n1 q1) : SentAt X M lf ds (a.append h b) (reqs ++ reqs') n0 q0 := by
  obtain ⟨n1, w1, q1, o1⟩ := ha
  obtain ⟨n2, w2, q2, o2⟩ := hb _ _ n1 q1
  unfold SentAt
  rw [externalRequests_append, queuedOf_append, List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc]
  exact ⟨n2, newsRel_append w1 w2, q2, ownRel_append o1 o2⟩

end

theorem externalSlots_keeps {v : ServiceV T} {lf : LayoutFacts v} (senv : StepEnv L lf) {P : List (AnySite T)}
    (hP : SitesUnique P) {ks : List Ty} (sd : RequesterShape ks)
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) {ds : List (String × (ExternalDeclaredV T))}
    {os : Owners L v.event ds} {js : List (Option Nat)} (hjs : shapeIdxs lf.shapes os ⟨ks, sd⟩ = js) (dk : Nat) :
    {t : TermTable} → (dflt : TmIn t (L.sort (pendingEntry T))) → (keyT : ArgsIn t) →
    (S : List (Slot [L.sort (.dsl .request [v.event])])) → (hS : SlotsValid t S) → (n : TmIn t .int) →
    (externalSlots L senv dk js dflt keyT S hS n).Keeps fun X r =>
      ∀ M (snd : Requester T) sv (reqs : List (RequestV T v.event)) (n0 : Nat),
      SlotsDen X M S sv → Holds2 (EBag L (.dsl .request [v.event])) reqs sv → (∀ x ∈ reqs, x.Reach P) →
      (∀ x ∈ reqs, ShapedFrom lf.shapes ds snd x) → (∀ x ∈ reqs, x.isExternal = true) →
      (reqs ≠ [] → ∃ kv, sd.requester kv = snd ∧ RelStructureFree L (.tuple ks) kv (.ctor dk 0 (X.dens M keyT.args))) →
      (reqs ≠ [] → X.den M n.id = .int n0) →
      (X.den M n.id = .int n0 → X.den M r.2.id = .int ((n0 + reqs.length : Nat) : Int)) ∧
        NewsRel X M L lf ds r.1.val (reqs.map (snd, ·)) n0
  | _, _, _, [], _, n => fun X _ M snd sv reqs n0 hS hh _ _ _ _ _ => by
    cases sv with
    | cons _ _ => exact hS.elim
    | nil =>
      cases reqs with
      | nil => exact ⟨fun h => by show X.den M n.id = _; simpa using h, newsAt_nil⟩
      | cons _ _ => exact hh.elim
  | _, dflt, keyT, (f, x, ()) :: S, hS, n => by
    rw [externalSlots]
    refine .bind (entryT_keeps _ _ _ _ _ _ _) fun h1 en hen => .bind (G.nextT_keeps _ _) fun h2 n' hn' =>
      .bind (externalSlots_keeps senv hP sd hshs hjs dk _ _ S _ _) fun h3 rest hrest X hX => ?_
    have l3 := (Grown.le _).trans hX
    intro M snd sv reqs n0 hSd hh hreach hat hrq hK hn0
    have hr := hrest X l3 M snd
    have hnd := hn' X (h3.trans l3) M n0
    have hpe := hen X (h2.trans (h3.trans l3)) M
    match sv, reqs, hSd, hh with
    | (false, vs) :: sv, reqs, ⟨hfb, hxv, hSd'⟩, hh =>
      obtain ⟨h1', sv', zs, hS'', hw, hh', xs', hp', hq⟩ := hr sv reqs n0 hSd' (by simpa [Holds2, occupied] using hh)
        hreach hat hrq hK (fun hne => hnd false hfb (hn0 hne))
      refine ⟨fun e => h1' (hnd false hfb e), (false, [X.den M n.id, X.den M en.id]) :: sv', zs, ?_, ?_,
        by simpa [Holds2, occupied] using hh', xs', hp', hq⟩
      · exact ⟨hfb, by simp only [SlotItems.dens, Tm.cast_id]; rfl, hS''⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨rfl, hw⟩
    | (true, vs) :: sv, x' :: reqs, ⟨hfb, hxv, hSd'⟩, ⟨⟨z, hz, hxz⟩, hh⟩ =>
      have hn0' := hn0 (by simp)
      obtain ⟨h1', sv', zs, hS'', hw, hh', xs', hp', hq⟩ := hr sv reqs (n0 + 1) hSd' hh
        (fun y hy => hreach y (by simp [hy])) (fun y hy => hat y (by simp [hy])) (fun y hy => hrq y (by simp [hy]))
        (fun _ => hK (by simp)) (fun _ => hnd true hfb hn0')
      rw [hz] at hxv
      have hxz' : X.den M x.id = z := by simpa [SlotItems.dens] using hxv
      obtain ⟨kv, rfl, hkv⟩ := hK (by simp)
      obtain ⟨xr, o, rfl, ho, y, hyrel, hpend⟩ := entry_rel (X := X) (M := M) hP lf sd hshs hjs senv.hE senv.hPE kv hkv
        (hreach x' (by simp)) (hat x' (by simp)) (hrq x' (by simp))
        (reqT := x.cast (by rw [← Layout.dtOf_eq senv.hE]))
        (by rw [Tm.cast_id, hxz']; exact hxz) n0 (w := X.den M en.id)
        (fun vals i key j he hj => hpe vals i key j (by rw [Tm.cast_id] at he; exact he)
          (by rw [senv.requests.hexternals]; exact hj))
      refine ⟨fun _ => (h1' (hnd true hfb hn0')).trans (by simp; omega),
        (true, [X.den M n.id, X.den M en.id]) :: sv', ((n0 : Nat), y) :: zs, ?_, ?_,
        ⟨⟨_, _, rfl, (RelWith_dsl L).2 hn0', hyrel⟩, hh'⟩, ((sd.requester kv, .external xr), n0) :: xs', ?_,
        ⟨⟨rfl, xr, o, rfl, ho, hpend⟩, hq⟩⟩
      · exact ⟨hfb, by simp only [SlotItems.dens, Tm.cast_id]; rfl, hS''⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨rfl, hw⟩
      · simp only [List.map_cons, List.zipIdx_cons]
        exact hp'.cons _

theorem external_of_list (ho : L.ownsOf e = []) {xs : List (RequestV T e)} {z : Val}
    (h : RelV L (.list (.dsl .request [e])) xs z) : ∀ x ∈ xs, x.isExternal = true := by
  obtain ⟨_, _, _, _, -, -, -, -, hh⟩ := (RelWith_list L).1 h
  intro x hx
  obtain ⟨vs, -, z, -, hz⟩ := forall2_mem_left hh _ hx
  exact external_of_rel ho hz

/-- Slots split into the external requests and the service's own. -/
theorem splitItems_keeps (K : RequestKeys L e) {dE nE : Nat} (hE : L.find? (.dsl .request [e]) = some (dE, nE))
    {t : TermTable} (S : RequestsIn L e t) : (splitItems K S).Keeps fun X SP => ∀ M sv (reqs : List (RequestV T e)),
      SlotsDen X M S.val sv → Holds2 (EBag L (.dsl .request [e])) reqs sv → ∀ own : Bool,
      ∃ sv', SlotsDen X M (if own then SP.2 else SP.1).val sv' ∧ Holds2 (EBag L (.dsl .request [e])) (sideOf own reqs) sv' := by
  unfold splitItems
  split
  · rename_i ho
    refine fun X _ M sv reqs hSd hh own => ?_
    have hall : ∀ x ∈ reqs, x.isExternal = true := by
      intro x hx
      obtain ⟨vs, -, z, -, hz⟩ := forall2_mem_left hh _ hx
      exact external_of_rel (by rw [← K.howns]; exact List.isEmpty_iff.1 ho) hz
    cases own with
    | false =>
      have h1 : sideOf false reqs = reqs := List.filter_eq_self.2 fun x hx => by simp [hall x hx]
      exact ⟨sv, hSd, (congrArg (fun l => Holds2 (EBag L (.dsl .request [e])) l sv) h1).mpr hh⟩
    | true =>
      have h2 : sideOf true reqs = [] := List.filter_eq_nil_iff.2 fun x hx => by simp [hall x hx]
      exact ⟨[], trivial, (congrArg (fun l => Holds2 (EBag L (.dsl .request [e])) l []) h2).mpr trivial⟩
  · refine .bind (gateOwn_keeps (T := T) K hE false S) fun h1 A hA => .bind (gateOwn_keeps (T := T) K hE true _)
      fun h2 B hB X hX M sv reqs hSd hh own => ?_
    have l2 := (Grown.le _).trans hX
    cases own with
    | false => exact gate_den (hA X (h2.trans l2)) hSd hh
    | true => exact gate_den (hB X l2) hSd hh

section
variable {m : MachineV T d e}

/-- The slots `S` hold the requests of one side that the start `w` sends: none where its flag is off. -/
def SplitAt (X : TermTable) (L : Layout) {m : MachineV T d e} (own : Bool) (w : StartSlot L m)
    (S : List (Slot [L.sort (.dsl .request [e])])) : Prop :=
  ∀ M (b : Bool) (xs : List (RequestV T e)), X.den M w.flag.id = .bool b →
    (b = true → RelV L (.list (.dsl .request [e])) xs (X.den M w.requests.id)) →
    ∃ sv, SlotsDen X M S sv ∧ Holds2 (EBag L (.dsl .request [e])) (sideOf own (if b then xs else [])) sv

theorem splitStart_keeps (K : RequestKeys L e) {dE nE : Nat} (hE : L.find? (.dsl .request [e]) = some (dE, nE))
    (me : MachineEnv L m) {t : TermTable} (w : StartIn L m t) :
    (splitStart L K me w).Keeps fun X SP => ∀ own : Bool, SplitAt X L own w.val (if own then SP.2 else SP.1).val :=
  .bind (startItems_keeps me.requests.h w) fun _ S hS => fun X hX own M b xs hb hx => by
    obtain ⟨sv, hSd, hh⟩ := hS X ((Grown.le _).trans hX) M b xs hb hx
    exact splitItems_keeps K hE S X hX M sv _ hSd hh own

/-- The starts' counts of one side's requests. -/
theorem startCounts_keeps (K : RequestKeys L e) {dE nE : Nat} (hE : L.find? (.dsl .request [e]) = some (dE, nE))
    (own : Bool) (me : MachineEnv L m) {t : TermTable} (ws : StartsIn L m t) :
    (startCounts L K own me ws).Keeps fun X cs => ∀ M {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T e)),
      Forall2 (CountOk X M L m κ F fun a => (sideOf own (F a)).length) ws.val cs.val :=
  (G.mapT_keeps (R := fun w X (c : Tm .int) => ∀ M {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T e)),
    CountOk X M L m κ F (fun a => (sideOf own (F a)).length) w c) _ _ fun w hw _ h => .bind (splitStart_keeps K hE me _)
      fun h1 SP hSP X hX M α κ F => by
        have hsz : ∀ (b : Bool) (xs : List (RequestV T e)), X.den M w.flag.id = .bool b →
            (b = true → RelV L (.list (.dsl .request [e])) xs (X.den M w.requests.id)) →
            X.den M (TmIn.plain (G.sizeT (if own then SP.2 else SP.1)).val).val.id =
              .int (sideOf own (if b then xs else [])).length := fun b xs hb hx => by
          obtain ⟨sv, hS, hh⟩ := hSP X ((Grown.le _).trans hX) own M b xs hb hx
          exact (G.sizeT_keeps _ X hX M sv hS).trans
            (congrArg (fun n : Nat => Val.int n) (holds2_length hh).symm)
        refine ⟨fun hb => by simpa using hsz false [] hb (fun h => nomatch h), fun a hb ha => ?_⟩
        obtain ⟨zk, z, hz, -, hl⟩ := ha
        simp only [List.cons.injEq, and_true] at hz
        exact hsz true (F a) hb fun _ => hz.2 ▸ hl).mono
    fun _ _ h M _ κ F => forall2_imp (fun _ _ h => h M κ F) h

/-- Without own requests in the layout, the starts queue none. -/
theorem queued_zero (K : RequestKeys L e) (ho : K.owns.isEmpty = true) {α : Type}
    {κ : α → m.key.den0 T} {F : α → List (RequestV T e)} {svX : List (Bool × List Val)} {E : List α}
    (hE : Holds2 (EList (L := L) m κ F) E svX) : (E.map fun a => (sideOf true (F a)).length).sum = 0 := by
  refine sum_map_zero _ E fun a ha => ?_
  obtain ⟨vs, -, zk, z, -, -, hl⟩ := forall2_mem_left hE a ha
  have hall := external_of_list (by rw [← K.howns]; exact List.isEmpty_iff.1 ho) hl
  exact List.length_eq_zero_iff.2 (List.filter_eq_nil_iff.2 fun x hx => by simp [hall x hx])

theorem ownNext_keeps (K : RequestKeys L e) {t : TermTable} (q : TmIn t .int) (cs : TmsIn .int t) :
    (ownNext L K q cs).Keeps fun X r => ∀ M {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T e)) (E : List α)
      (ws : List (StartSlot L m)) sv (q0 : Nat), SlotsDen X M (ws.map StartSlot.slot) sv →
      Holds2 (EList (L := L) m κ F) E sv → Forall2 (CountOk X M L m κ F fun a => (sideOf true (F a)).length) ws cs.val →
      X.den M q.id = .int q0 →
      X.den M r.id = .int ((q0 + (E.map fun a => (sideOf true (F a)).length).sum : Nat) : Int) := by
  unfold ownNext
  split
  · rename_i ho
    intro X _ M α κ F E ws sv q0 _ hE _ hq
    rw [queued_zero K ho hE]; exact hq
  · refine .bind (G.sumT_keeps _) fun h c hc X hX M α κ F E ws sv q0 hS hE hcs hq => ?_
    rw [G.add_keeps _ _ X hX M, TmIn.lift_id, hq, hc X ((Grown.le _).trans hX) M, count_sum m κ F _ ws cs.val sv E hS hE hcs]
    simp [Val.toInt]

/-- Lists built start by start stand for the items' lists, item by item in the order the start slots hold them. -/
theorem starts_flatten {X : TermTable} {α β γ : Type} {κ : α → m.key.den0 T} {F : α → List (RequestV T e)}
    {At : List β → List γ → Prop} (hnil : At [] []) (happ : ∀ {S S' xs xs'}, At S xs → At S' xs' → At (S ++ S') (xs ++ xs'))
    (H : α → List γ) : (ws : List (StartSlot L m)) → (yss : List (List β)) → (sv : List (Bool × List Val)) → (E : List α) →
    SlotsDen X M (ws.map StartSlot.slot) sv → Holds2 (EList (L := L) m κ F) E sv →
    Forall2 (fun w ys => (X.den M w.flag.id = .bool false → At ys []) ∧ ∀ a ∈ E, X.den M w.flag.id = .bool true →
      EList (L := L) m κ F a [X.den M w.key.id, X.den M w.requests.id] → At ys (H a)) ws yss →
    At yss.flatten (E.flatMap H)
  | [], [], [], [], _, _, _ => hnil
  | w :: ws, ys :: yss, (false, vs) :: sv, E, ⟨hf, _, hS⟩, hE, ⟨hy, hr⟩ =>
    happ (hy.1 hf) (starts_flatten hnil happ H ws yss sv E hS (by simpa [Holds2, occupied] using hE) hr)
  | w :: ws, ys :: yss, (true, vs) :: sv, a :: E, ⟨hf, hvs, hS⟩, ⟨ha, hE⟩, ⟨hy, hr⟩ =>
    happ (hy.2 a List.mem_cons_self hf (by rw [show [X.den M w.key.id, X.den M w.requests.id] = vs from hvs]; exact ha))
      (starts_flatten hnil happ H ws yss sv E hS hE (forall2_imp (fun _ _ h => ⟨h.1, fun a ha => h.2 a (.tail _ ha)⟩) hr))

/-- The starts' own requests, each start's placed from the base `qb` builds. -/
theorem startOwns_keeps (K : RequestKeys L e) {dE nE : Nat} (hE : L.find? (.dsl .request [e]) = some (dE, nE))
    (me : MachineEnv L m) {t : TermTable} (ws : StartsIn L m t)
    {qb : {u : TermTable} → t.Le u → StartIn L m u → Grown u (TmIn · .int)} {NQ : StartSlot L m → TermTable → Nat → Prop}
    (hqb : ∀ {u : TermTable} (h : t.Le u) w, (qb h w).Keeps fun X r => NQ w.val X r.id) :
    (startOwns L K me ws qb).Keeps fun X os => ∀ M {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T e))
      (qa : α → Nat) sv (E : List α), SlotsDen X M (ws.val.map StartSlot.slot) sv → Holds2 (EList (L := L) m κ F) E sv →
      (∀ w ∈ ws.val, ∀ a ∈ E, EList (L := L) m κ F a [X.den M w.key.id, X.den M w.requests.id] →
        ∀ rq, NQ w X rq → X.den M rq = .int (qa a)) →
      OwnAt X M L os.val (E.flatMap fun a => ((Step.queuedOf (sentList m κ F a)).map RequestV.own).zipIdx (qa a)) := by
  refine .bind (G.mapT_keeps (R := fun w X (os : List (OwnSlot L e)) => ∀ M (b : Bool) (xs : List (RequestV T e)) (q0 : Nat),
      X.den M w.flag.id = .bool b → (b = true → RelV L (.list (.dsl .request [e])) xs (X.den M w.requests.id)) →
      (b = true → ∀ rq, NQ w X rq → X.den M rq = .int q0) →
      OwnAt X M L os ((sideOf true (if b then xs else [])).zipIdx q0)) _ _ fun w hw _ h => ?_) fun _ os hos X hX => ?_
  · refine .bind (splitStart_keeps K hE me _) fun h1 SP hSP => .bind (hqb _ _) fun h2 q hq =>
      .bind (ownSlots_keeps (T := T) _ _ _) fun h3 r hr X l3 M b xs q0 hb hx hN => ?_
    have l2 := h3.trans l3
    obtain ⟨sv, hd, hh⟩ := hSP X (h2.trans l2) true M b xs hb hx
    refine (hr X l3 M sv _ q0 hd hh fun hne => ?_).2
    cases b with
    | false => exact (hne rfl).elim
    | true => exact hN rfl _ (hq X l2)
  · intro M α κ F qa sv E hS hE' hN
    refine starts_flatten (At := OwnAt X M L) (ownRel_nil 0) ownAt_append _ ws.val os.val sv E hS hE' ?_
    refine forall2_imp_mem (fun w hw os _ h => ⟨fun hb => ?_, fun a ha hb hl => ?_⟩) (hos X ((Grown.le _).trans hX))
    · exact h M false [] 0 hb (fun h => nomatch h) (fun h => nomatch h)
    · rw [queuedOf_from]
      have hN := hN w hw a ha hl
      obtain ⟨zk, z, hz, -, hl⟩ := hl
      simp only [List.cons.injEq, and_true] at hz
      exact h M true (F a) (qa a) hb (fun _ => hz.2 ▸ hl) fun _ => hN

end

section
variable {P : List (AnySite T)} (hP : SitesUnique P) {v : ServiceV T} {lf : LayoutFacts v} (hshs : ∀ sh ∈ lf.shapes, sh.InSites P)
  {ds : List (String × (ExternalDeclaredV T))} (senv : StepEnv L lf) {m : MachineV T d v.event} {os : Owners L v.event ds} {js : List (Option Nat)}
  (hjs : shapeIdxs lf.shapes os ⟨[m.key], .machine m.name m.key⟩ = js) (me : MachineEnv L m)
include hP hshs hjs

/-- The starts' new pending entries, each start's numbered from the base `nb` builds. -/
theorem startNews_keeps {t : TermTable} (dflt : TmIn t (L.sort (pendingEntry T))) (ws : StartsIn L m t)
    {nb : {u : TermTable} → t.Le u → StartIn L m u → Grown u (TmIn · .int)} {NB : StartSlot L m → TermTable → Nat → Prop}
    (hnb : ∀ {u : TermTable} (h : t.Le u) w, (nb h w).Keeps fun X r => NB w.val X r.id) :
    (startNews L senv me js dflt ws nb).Keeps fun X ps => ∀ M {α : Type} (κ : α → m.key.den0 T)
      (F : α → List (RequestV T v.event)) (na : α → Nat) sv (E : List α), SlotsDen X M (ws.val.map StartSlot.slot) sv →
      Holds2 (EList (L := L) m κ F) E sv →
      (∀ a ∈ E, ∀ x ∈ F a, x.Reach P ∧ ShapedFrom lf.shapes ds (.machine m.name ⟨m.key, κ a⟩) x) →
      (∀ w ∈ ws.val, ∀ a ∈ E, EList (L := L) m κ F a [X.den M w.key.id, X.den M w.requests.id] →
        ∀ rn, NB w X rn → X.den M rn = .int (na a)) →
      NewsAt X M L lf ds ps.val (E.flatMap fun a => (Step.externalRequests (sentList m κ F a)).zipIdx (na a)) := by
  refine .bind (G.mapT_keeps (R := fun w X (ps : List (PendingSlot L T)) => ∀ M,
      (X.den M w.flag.id = .bool false → NewsAt X M L lf ds ps []) ∧
      ∀ {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T v.event)) (a : α) (n0 : Nat),
        X.den M w.flag.id = .bool true → EList (L := L) m κ F a [X.den M w.key.id, X.den M w.requests.id] →
        (∀ x ∈ F a, x.Reach P ∧ ShapedFrom lf.shapes ds (.machine m.name ⟨m.key, κ a⟩) x) →
        (∀ rn, NB w X rn → X.den M rn = .int n0) →
        NewsAt X M L lf ds ps ((Step.externalRequests (sentList m κ F a)).zipIdx n0)) _ _ fun w hw _ h => ?_)
    fun _ ps hps X hX => ?_
  · refine .bind (splitStart_keeps senv.requests senv.hE me _) fun h1 SP hSP => .bind (hnb _ _) fun h2 n hn =>
      .bind (externalSlots_keeps senv hP (.machine m.name m.key) hshs hjs _ _ _ _ _ _) fun h3 r hr X l3 M => ?_
    have l2 := h3.trans l3
    refine ⟨fun hb => ?_, fun κ F a n0 hb ha hsent hN => ?_⟩
    · obtain ⟨sv, hd, hh⟩ := hSP X (h2.trans l2) false M false [] hb (fun h => nomatch h)
      exact (hr X l3 M (.reaction "") sv [] 0 hd hh (by simp) (by simp) (by simp) (by simp) (by simp)).2
    · obtain ⟨zk, z, hz, hkz, hl⟩ := ha
      simp only [List.cons.injEq, and_true] at hz
      obtain ⟨sv, hd, hh⟩ := hSP X (h2.trans l2) false M true (F a) hb (fun _ => hz.2 ▸ hl)
      rw [externalRequests_from]
      refine (hr X l3 M _ sv _ n0 hd hh (fun x hx => (hsent x (List.mem_filter.1 hx).1).1)
        (fun x hx => (hsent x (List.mem_filter.1 hx).1).2) (fun x hx => by simpa using (List.mem_filter.1 hx).2)
        (fun _ => ⟨(κ a, ()), rfl, ?_⟩) (fun _ => hN _ (hn X l2))).2
      rw [show X.dens M (ArgsIn.cons _ ArgsIn.nil).args = [zk] from (by show [X.den M w.key.id] = [zk]; rw [hz.1])]
      exact machineKey_rel m (κ a) hkz me.keyTuple.h
  · intro M α κ F na sv E hS hE hsent hN
    refine starts_flatten (At := NewsAt X M L lf ds) newsAt_nil newsAt_append _ ws.val ps.val sv E hS hE ?_
    exact forall2_imp_mem (fun w hw ps _ h => ⟨(h M).1, fun a ha hb hl => (h M).2 κ F a (na a) hb hl (hsent a ha) (hN w hw a ha hl)⟩)
      (hps X ((Grown.le _).trans hX))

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
theorem machines_starts {v : ServiceV T} {X0 : TermTable} : (ms : List (MachineV T v.data v.event)) →
    (mes : PerMachine (MachineEnv L) ms) → (hme : ∀ p ∈ mes.toSigma, p.2.Ok X0) → {t : TermTable} → (h0 : X0.Le t) →
    (xs : TablesIn L ms t) → (data : TmIn t (L.sort v.data)) → (now : TmIn t .int) → (ev : TmIn t (L.sort v.event)) →
    (∀ m ∈ ms, m.key.orderable T = true) →
    (encodeMachines ms mes hme h0 xs data now ev).Keeps fun X r =>
      ∀ M (dat : v.data.den0 T) (tnow : Int) (evv : v.event.den0 T) (sms : Step.Machines ms),
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree evv) (X.den M ev.id) →
        MachinesRel X M L ms xs.val sms → X.Holds M r.2.tm →
        ∃ reqss, StartsRel X M L false ms (r.1.val.map (·.starts)) reqss ∧
          reqss.toList.flatten = (sms.toSigma.map fun sm => (Step.machineStep dat tnow evv sm.1 sm.2).2).flatten
  | [], .nil, _, _, _, ⟨.nil, _⟩, _, _, _, _ => by
    unfold encodeMachines
    refine .bind (G.lit_holds true) fun h1 c hc X hX => ?_
    intro M dat tnow evv sms _ _ _ _ _
    cases sms; exact ⟨.nil, trivial, rfl⟩
  | m :: ms, .cons me mes, hme, _, h0, ⟨.cons x xs, hxs⟩, data, now, ev, hor => by
    unfold encodeMachines
    have ho := hor m (by simp)
    refine .bind (encodeMachine_keeps ho _ _ _ _ _ _) fun h1 a ha => ?_
    refine .bind (machines_starts ms mes _ _ _ _ _ _ fun m' hm => hor m' (by simp [hm])) fun h2 as has => ?_
    refine .bind (G.andT_holds _ _) fun h3 c hc X hX => ?_
    intro M dat tnow evv sms hdat hnw hevr hms hcH
    cases sms with
    | cons insts sms =>
    obtain ⟨⟨tbl, htbl, hsm⟩, hrest⟩ := hms
    subst hsm
    obtain ⟨hc1, hc2⟩ := (hc X hX M).1 hcH
    obtain ⟨svX, E, hX', hh, hEp⟩ := ((ha X (h2.trans (h3.trans hX)) M dat tnow evv tbl hdat hnw hevr htbl).2 hc1).2
    obtain ⟨reqss, hst, hfl⟩ := has X (h3.trans hX) M dat tnow evv sms hdat hnw hevr hrest hc2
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

theorem slotsValid_append_map {ss : List SmtSort} {X : TermTable} {α : Type} {f : α → Slot ss} {xs ys : List α}
    (h : SlotsValid X (xs.map f)) (h' : SlotsValid X (ys.map f)) : SlotsValid X ((xs ++ ys).map f) := by
  rw [List.map_append]
  intro sl hsl
  rcases List.mem_append.1 hsl with hsl | hsl
  · exact h sl hsl
  · exact h' sl hsl

/-- The items' external and own requests, side by side and in the items' order. -/
theorem sent_lengths (m : MachineV T d e) {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T e)) {E items : List α}
    (hEp : E.Perm items) :
    (E.map fun a => (sideOf false (F a)).length).sum = (Step.externalRequests (items.flatMap (sentList m κ F))).length ∧
    (E.map fun a => (sideOf true (F a)).length).sum = (Step.queuedOf (items.flatMap (sentList m κ F))).length := by
  constructor
  · rw [(hEp.map _).sum_nat, externalRequests_flatMap, length_flatMap']
    simp only [externalRequests_from, List.length_map]
  · rw [(hEp.map _).sum_nat, ← List.length_map (f := RequestV.own), queuedOf_flatMap, length_flatMap']
    simp only [queuedOf_from]

/-- What the machine's start slots send is what the items they hold send, by key. -/
theorem machineSends_keeps {P : List (AnySite T)} (hP : SitesUnique P) {v : ServiceV T} {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) {ds : List (String × (ExternalDeclaredV T))} (senv : StepEnv L lf)
    {m : MachineV T d v.event} {os : Owners L v.event ds} {js : List (Option Nat)}
    (hjs : shapeIdxs lf.shapes os ⟨[m.key], .machine m.name m.key⟩ = js) (me : MachineEnv L m) {t : TermTable}
    (dflt : TmIn t (L.sort (pendingEntry T))) (ws : StartsIn L m t) (n q : TmIn t .int) :
    (machineSends L senv me js dflt ws n q).Keeps fun X r => ∀ M (reqs : List (Requester T × RequestV T v.event)),
      StartSlots X M L false m ws.val reqs → (∀ x ∈ reqs, x.2.Reach P) → (∀ x ∈ reqs, ShapedFrom lf.shapes ds x.1 x.2) →
      ∀ n0 q0 : Nat, X.den M n.id = .int n0 → X.den M q.id = .int q0 → SentAt X M lf ds r reqs n0 q0 := by
  unfold machineSends
  refine .bind (startCounts_keeps senv.requests senv.hE false me ws) fun h1 cR hcR => ?_
  refine .bind (startCounts_keeps senv.requests senv.hE true me _) fun h2 cO hcO => ?_
  refine .bind (startNews_keeps hP hshs senv hjs me _ _ (NB := fun w X r => ∀ M k0,
    RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k0) (X.den M w.key.id) → ∀ {α : Type} (κ : α → m.key.den0 T)
      (F : α → List (RequestV T v.event)) (W : α → Nat) sv E,
      SlotsDen X M (((ws.val.zip cR.val).map (·.1)).map StartSlot.slot) sv → Holds2 (EList (L := L) m κ F) E sv →
      (∀ p ∈ ws.val.zip cR.val, CountOk X M L m κ F W p.1 p.2) →
      X.den M r = .int ((X.den M n.id).toInt + ((E.map fun b => if Ty.cmp m.key (κ b) k0 = .lt then W b else 0).sum : Nat)))
    fun _ _ => rankBase_keeps _ _ _ _) fun h3 ps hps => ?_
  refine .bind (startOwns_keeps senv.requests senv.hE me _ (NQ := fun w X r => ∀ M k0,
    RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k0) (X.den M w.key.id) → ∀ {α : Type} (κ : α → m.key.den0 T)
      (F : α → List (RequestV T v.event)) (W : α → Nat) sv E,
      SlotsDen X M (((ws.val.zip cO.val).map (·.1)).map StartSlot.slot) sv → Holds2 (EList (L := L) m κ F) E sv →
      (∀ p ∈ ws.val.zip cO.val, CountOk X M L m κ F W p.1 p.2) →
      X.den M r = .int ((X.den M q.id).toInt + ((E.map fun b => if Ty.cmp m.key (κ b) k0 = .lt then W b else 0).sum : Nat)))
    fun _ _ => rankBase_keeps _ _ _ _) fun h4 os hos => ?_
  refine .bind (ownNext_keeps (m := m) _ _ _) fun h5 q' hq' => .bind (G.sumT_keeps _) fun h6 c hc =>
    .bind (G.add_keeps _ _) fun h7 n' hn' X hX M reqs hst hreach hshaped n0 q0 hn0 hq0 => ?_
  have l7 := (Grown.le _).trans hX
  have l6 := h7.trans l7
  have l5 := h6.trans l6
  have l4 := h5.trans l5
  have l3 := h4.trans l4
  have l2 := h3.trans l3
  obtain ⟨α, κ, F, E, items, sv, hS, hE, hEp, hks, -, rfl⟩ := hst
  have hsent : ∀ a ∈ E, ∀ x ∈ F a, x.Reach P ∧ ShapedFrom lf.shapes ds (.machine m.name ⟨m.key, κ a⟩) x := by
    intro a ha x hx
    have hmem : (Requester.machine m.name ⟨m.key, κ a⟩, x) ∈ items.flatMap (sentList m κ F) :=
      List.mem_flatMap.2 ⟨a, hEp.mem_iff.1 ha, List.mem_map.2 ⟨x, hx, rfl⟩⟩
    exact ⟨hreach _ hmem, hshaped _ hmem⟩
  have hR := hcR X (h2.trans l2) M κ F
  have hO := hcO X l2 M κ F
  have eR : (fun a => (sideOf false (F a)).length) = fun a => (Step.externalRequests (sentList m κ F a)).length := by
    funext a; rw [externalRequests_from, List.length_map]
  have eO : (fun a => (sideOf true (F a)).length) = fun a => ((Step.queuedOf (sentList m κ F a)).map RequestV.own).length := by
    funext a; rw [queuedOf_from]
  have hz : ∀ {cs : List (Tm .int)} {W}, Forall2 (CountOk X M L m κ F W) ws.val cs →
      (ws.val.zip cs).map (·.1) = ws.val ∧ ∀ p ∈ ws.val.zip cs, CountOk X M L m κ F W p.1 p.2 := fun h =>
    ⟨List.map_fst_zip (by rw [forall2_length h]; exact Nat.le_refl _), forall2_zip h⟩
  have hN := newsAt_perm (hps X l3 M κ F _ sv E hS hE hsent fun w _ a _ ha rn hNB => by
    obtain ⟨zk, z, hzk, hk, -⟩ := ha
    simp only [List.cons.injEq, and_true] at hzk
    refine (hNB M (κ a) (hzk.1 ▸ hk) κ F _ sv E (by rw [(hz hR).1]; exact hS) hE (hz (eR ▸ hR)).2).trans ?_
    rw [hn0]; exact (congrArg Val.int (Int.natCast_add _ _)).symm)
    (ranked_perm m κ hEp hks (fun a => Step.externalRequests (sentList m κ F a)) n0)
  have hOw := ownAt_perm (hos X l4 M κ F _ sv E hS hE fun w _ a _ ha rq hNQ => by
    obtain ⟨zk, z, hzk, hk, -⟩ := ha
    simp only [List.cons.injEq, and_true] at hzk
    refine (hNQ M (κ a) (hzk.1 ▸ hk) κ F _ sv E (by rw [(hz hO).1]; exact hS) hE (hz (eO ▸ hO)).2).trans ?_
    rw [hq0]; exact (congrArg Val.int (Int.natCast_add _ _)).symm)
    (ranked_perm m κ hEp hks (fun a => (Step.queuedOf (sentList m κ F a)).map RequestV.own) q0)
  have hlen := sent_lengths m κ F hEp
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (hn' X l7 M).trans ?_
    have hs := count_sum m κ F _ ws.val cR.val sv E hS hE hR
    rw [TmIn.lift_id, hn0, hc X l6 M, ← hlen.1]
    exact (congrArg (fun z : Int => Val.int (n0 + z)) hs).trans (by simp)
  · unfold NewsRel; rw [externalRequests_flatMap]; exact hN
  · rw [← hlen.2]; exact hq' X l5 M κ F E ws.val sv q0 hS hE hO hq0
  · unfold OwnRel; rw [queuedOf_flatMap]; exact hOw

/-- The machines' starts send what the machines send, in machine order and within a machine by key. -/
theorem encodeStarts_keeps {P : List (AnySite T)} (hP : SitesUnique P) {v : ServiceV T} {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds)
    (senv : StepEnv L lf) :
    (ms : List (MachineV T d v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (sts : PerMachine (fun m => List (StartSlot L m)) ms) → {t : TermTable} →
    (h : ∀ p ∈ sts.toSigma, SlotsValid t (p.2.map StartSlot.slot)) → (dflt : TmIn t (L.sort (pendingEntry T))) →
    (n q : TmIn t .int) → (encodeStarts L lf os senv ms mes sts h dflt n q).Keeps fun X r =>
      ∀ M (reqss : PerMachine (fun _ => List (Requester T × RequestV T v.event)) ms),
        StartsRel X M L false ms sts reqss →
        (∀ x ∈ reqss.toList.flatten, x.2.Reach P) → (∀ x ∈ reqss.toList.flatten, ShapedFrom lf.shapes ds x.1 x.2) →
        ∀ n0 q0 : Nat, X.den M n.id = .int n0 → X.den M q.id = .int q0 → SentAt X M lf ds r reqss.toList.flatten n0 q0
  | [], .nil, .nil, _, _, _, n, q => fun X _ M reqss _ _ _ n0 q0 hn0 hq0 => by
    cases reqss; exact .none hn0 hq0
  | m :: ms, .cons me mes, .cons ws sts, _, h, dflt, n, q => by
    rw [encodeStarts]
    refine .bind (machineSends_keeps hP hshs senv rfl me _ _ _ _) fun h1 a ha =>
      .bind (encodeStarts_keeps hP hshs os senv ms mes sts _ _ _ _) fun h2 b hb X hX M reqss hst hreach hshaped n0 q0 hn0 hq0 => ?_
    have l2 := (Grown.le _).trans hX
    cases reqss with
    | cons reqs reqss =>
    rw [PerMachine.toList_cons, List.flatten_cons] at hreach hshaped ⊢
    exact .append (ha X (h2.trans l2) M reqs hst.1 (fun x h => hreach x (List.mem_append_left _ h))
      (fun x h => hshaped x (List.mem_append_left _ h)) n0 q0 hn0 hq0) fun n1 q1 hn1 hq1 =>
        hb X l2 M reqss hst.2 (fun x h => hreach x (List.mem_append_right _ h))
          (fun x h => hshaped x (List.mem_append_right _ h)) n1 q1 hn1 hq1

end

section
variable {L : Layout} {M : SolverModel} {e : Ty}

theorem zipIdx_snd {α : Type} : (l : List α) → (n : Nat) → (l.zipIdx n).map (·.2) = List.range' n l.length
  | [], _ => rfl
  | _ :: l, n => by simp [List.zipIdx_cons, zipIdx_snd l (n + 1), List.range'_succ]

end

/-- The pending table after the step, in place: the new entries moved into the free slots, and the condition that
they fit. -/
def encodePending (L : Layout) {v : ServiceV T} {lf : LayoutFacts v} (senv : StepEnv L lf) {t : TermTable}
    (pending : TmIn t (L.sort (pendingTable T))) (news : SlotsIn t [L.sort (.dsl .fresh []), L.sort (pendingEntry T)]) :
    Grown t (fun u => TmIn u (L.sort (pendingTable T)) × TmIn u .bool) :=
  (B.grown _ (slotsOf_made (d := L.dtOf (pendingTable T)) (dt := senv.dtT) (n := senv.nT)
    (ss := [L.sort (.dsl .fresh []), L.sort (pendingEntry T)]) pending.valid)).bind fun h1 U =>
  (B.grown _ (moveAll_made (ETab (T := lf.table) L (.dsl .fresh []) (pendingEntry T)) senv.dT senv.dtT
    (news.valid.le h1) (U.holds _ (.refl _)).1)).bind fun _ mv =>
  have hmv : SlotsValid _ mv.val.1 ∧ mv.val.2.Valid _ := ⟨(mv.holds _ (.refl _)).1, (mv.holds _ (.refl _)).2.1⟩
  (B.grown _ (slotsTerm_made (d := L.dtOf (pendingTable T)) (dt := senv.dtT) hmv.1)).bind fun h3 r =>
  .pure (⟨r.val.id, (r.holds _ (.refl _)).1⟩, ⟨mv.val.2.id, hmv.2.le h3⟩)

/-- The pending table after the step: the condition is exact for the new entries fitting; where it holds, the table
holds the old entries and one written entry per new request. -/
theorem encodePending_keeps {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {ds : List (String × (ExternalDeclaredV T))}
    (senv : StepEnv L lf) {t : TermTable} (pending : TmIn t (L.sort (pendingTable T)))
    (news : SlotsIn t [L.sort (.dsl .fresh []), L.sort (pendingEntry T)]) :
    (encodePending L senv pending news).Keeps fun X r =>
      ∀ M (ps0 : List (Step.Pending T v.event)) (reqs : List (Requester T × RequestV T v.event)) sv
        (zs : List ((Ty.dsl .fresh []).den lf.table × (pendingEntry T).den lf.table))
        (xs : List ((Requester T × RequestV T v.event) × Nat)) (n0 : Nat),
        PendingRel L lf (X.den M pending.id) ps0 → SlotsDen X M news.val sv →
        (∀ p ∈ sv, p.2.length = 2) → Holds2 (ETab (T := lf.table) L (.dsl .fresh []) (pendingEntry T)) zs sv →
        xs.Perm (reqs.zipIdx n0) → Forall2 (WritesEntry lf ds) xs zs →
        (X.Holds M r.2.tm ↔ ps0.length + reqs.length ≤ L.count (pendingTable T)) ∧
        (X.Holds M r.2.tm → (∀ p ∈ ps0, p.id < n0) → (ps0.map (·.id)).Nodup →
          ∃ ps, Forall2 (Step.Writes ds) (reqs.zipIdx n0) ps ∧ PendingRel L lf (X.den M r.1.id) (ps0 ++ ps)) := by
  unfold encodePending
  have h1 := senv.hT
  have hdt := collD_dtOf h1
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t1} h1' U hU => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t2} h2 mv hmv => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t3} h3 r ht => fun X hX => ?_
  dsimp only [Grown.pure]
  simp only [TmIn.tm_mk]
  obtain ⟨-, hmv2, hmove, hexact⟩ := hmv X (h3.trans hX)
  obtain ⟨-, -, hUd⟩ := hU X (h2.trans (h3.trans hX))
  intro M ps0 reqs sv zs xs n0 hpend hS hw hh hxs hq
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

/-- That every pending entry's id is below `nextId`. -/
def pendingBelowT {t : TermTable} (pending : TmIn t (L.sort (pendingTable T))) (nextId : TmIn t .int) :
    Option (Grown t (TmIn · .bool)) :=
  (L.coll? (pendingTable T) [.dsl .fresh [], pendingEntry T]).map fun (_, n, dt) =>
    itemsCheck (L.dtOf (pendingTable T)) dt n [L.sort (pendingEntry T)]
      (fun {u} h x => (x.build (.refl u)).bind fun h1 y => (AtomCheck.names nextId).atom (h.trans h1) y) (.refl t)
      (.of pending)

theorem pendingBelowT_keeps {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {t : TermTable}
    {pending : TmIn t (L.sort (pendingTable T))} {nextId : TmIn t .int} {b : Grown t (TmIn · .bool)}
    (hb : pendingBelowT L pending nextId = some b) : b.Keeps fun X c => ∀ M (ps0 : List (Step.Pending T v.event)) (n0 : Nat),
      PendingRel L lf (X.den M pending.id) ps0 → X.den M nextId.id = .int (n0 : Int) →
      (X.Holds M c.tm ↔ ∀ p ∈ ps0, p.id < n0) := by
  simp only [pendingBelowT, Option.map_eq_some_iff] at hb
  obtain ⟨⟨d, n, dt⟩, hc, rfl⟩ := hb
  refine (itemsCheck_keeps (α := (Ty.dsl .fresh []).den lf.table × (pendingEntry T).den lf.table)
    (E := fun y => RelV L (.dsl .fresh []) y.1) (R := fun M y => @LT.lt Nat _ y.1 (nextId.bound M)) (.refl t)
    (Read.gives_of _) fun h y => ?_).mono fun X hX hr M ps0 n0 hpend hn0 => ?_
  · refine Grown.Keeps.bind (Read.gives_of y (.refl _)) fun h1 y' hy' => ?_
    refine (namesAtom_keeps nextId _ y').mono fun X hX hr M a ha => hr M a.1 ?_
    have l1 := (Grown.le _).trans hX
    rw [hy' X l1 M trivial, ← y.den_at (h1.trans l1) M]
    exact (RelWith_dsl L).1 ha
  have l0 := (Grown.le _).trans hX
  obtain ⟨tbl, htbl, hlist⟩ := hpend
  obtain ⟨d', n', dt', sv0, hc0, hl, hv, hw0, ys0, hp0, hh0⟩ := (RelWith_table L).1 htbl
  obtain ⟨rfl, rfl, rfl⟩ := Layout.coll?_det hc hc0
  rw [hr M sv0 ys0 ((pending.den_at l0 M).symm.trans (by rw [hv, Layout.dtOf_eq (Layout.coll?_eq.1 hc).1])) hl hw0
    (forall2_imp (fun y vs ⟨zk, zv, hz, hk, _⟩ z hz' => by subst hz; cases hz'; exact hk) hh0),
    nextId.bound_eq l0 hn0]
  simp only [← hlist.mem_iff, pendingList, List.mem_map]
  constructor
  · rintro h _ ⟨y, hy, rfl⟩
    exact lt_of_eq_of_lt (pendingOf_id _ _ _) (h y (hp0.mem_iff.2 hy))
  · intro h y hy
    exact lt_of_eq_of_lt (pendingOf_id lf.shapes y.1 _).symm (h _ ⟨y, hp0.mem_iff.1 hy, rfl⟩)

end

end Tazuna.Smt
