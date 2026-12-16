import Tazuna.Smt.StepEnv
import Tazuna.Smt.Own
import Tazuna.Smt.EncodeExact
import Tazuna.Semantics.Start

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

section
variable {v : ServiceV T}

abbrev startedBy (s : State v) (data : v.data.den0 T) (ev : v.event.den0 T) :
    List (Requester T × RequestV T v.event) :=
  s.machines.toSigma.flatMap fun sm => (Step.machineStep data s.now ev sm.1 sm.2).2

end

structure PendingSlot (L : Layout) (T : List TypeDecl) where
  flag : Term .bool
  id : Term .int
  entry : Term (L.sort (pendingEntry T))

def PendingSlot.slot {L : Layout} (s : PendingSlot L T) :
    Slot [L.sort (.dsl .fresh []), L.sort (pendingEntry T)] := (s.flag, s.id, s.entry, ())

def gatePending {L : Layout} (f : Term .bool) (S : List (PendingSlot L T)) :
    List (PendingSlot L T) :=
  S.map fun s => { s with flag := Term.share (.and f s.flag) }

def pendingSlotAt (L : Layout) (T : List TypeDecl) (d dt i : Nat) (s : Term (.dt d)) :
    PendingSlot L T :=
  let x : Term (.dt dt) := .sel d 0 i s.share
  ⟨.sel dt 0 0 x, .sel dt 0 1 x, .sel dt 0 2 x⟩

def pendingSlotsOf (L : Layout) (T : List TypeDecl) (d dt n : Nat) (s : Term (.dt d)) :
    List (PendingSlot L T) :=
  (List.range n).map fun i => pendingSlotAt L T d dt i s

theorem pendingSlotsOf_slot (L : Layout) (T : List TypeDecl) (d dt n : Nat) (s : Term (.dt d)) :
    (pendingSlotsOf L T d dt n s).map PendingSlot.slot =
      slotsOf d dt n [L.sort (.dsl .fresh []), L.sort (pendingEntry T)] s := by
  simp only [pendingSlotsOf, slotsOf, List.map_map]
  exact List.map_congr_left fun i _ => by simp [pendingSlotAt, PendingSlot.slot, SlotItems.sels]

theorem pendingSlot_at (L : Layout) (T : List TypeDecl) {d dt n i : Nat} (hi : i < n)
    (s : Term (.dt d)) :
    (slotsOf d dt n [L.sort (.dsl .fresh []), L.sort (pendingEntry T)] s)[i]? = some (pendingSlotAt L T d dt i s).slot := by
  rw [← pendingSlotsOf_slot, List.getElem?_map]; simp [pendingSlotsOf, hi]

section
variable (L : Layout) {d e : Ty}

def pendingSlot (T : List TypeDecl) (K : RequestKeys L e) (dE dP dk : Nat) (hE : L.dtOf (.dsl .request [e]) = dE)
    (hP : L.dtOf (pendingEntry T) = dP) (dflt : Term (L.sort (pendingEntry T))) (js : List (Option Nat))
    (keyT : List (Σ s, Term s)) (f : Term .bool) (id : Term .int) (req : Term (L.sort (.dsl .request [e]))) :
    PendingSlot L T :=
  ⟨f, Term.share id, (Term.share (entryT L dE dP dk (dflt.cast (by subst hP; rfl)) keyT
    ((Term.share req).cast (by subst hE; rfl)) 0 (K.externals.zip js))).cast (by subst hP; rfl)⟩

def externalSlots (T : List TypeDecl) (K : RequestKeys L e) (dE dP dk : Nat) (hE : L.dtOf (.dsl .request [e]) = dE)
    (hP : L.dtOf (pendingEntry T) = dP) (dflt : Term (L.sort (pendingEntry T))) (js : List (Option Nat))
    (keyT : List (Σ s, Term s)) : List (Slot [L.sort (.dsl .request [e])]) → Term .int → List (PendingSlot L T) × Term .int
  | [], n => ([], n)
  | (f, x, ()) :: S, n =>
    let rest := externalSlots T K dE dP dk hE hP dflt js keyT S (Term.share (.add n (.ite f (.int 1) (.int 0))))
    (pendingSlot L T K dE dP dk hE hP dflt js keyT f n x :: rest.1, rest.2)

abbrev startSplit (K : RequestKeys L e) {m : MachineV T d e} (me : MachineEnv L m)
    (s : StartSlot L m) : List (Slot [L.sort (.dsl .request [e])]) × List (Slot [L.sort (.dsl .request [e])]) :=
  splitItems K
    (startItems me.requests.dt me.requests.n s)

def startParts {v : ServiceV T} (senv : StepEnv L v) {m : MachineV T d v.event} (me : MachineEnv L m)
    (js : List (Option Nat)) (nb qb : StartSlot L m → Term .int) (st : List (StartSlot L m)) :
    List (PendingSlot L T) × List (OwnSlot L v.event) :=
  (st.flatMap fun s => (externalSlots L T senv.requests senv.dE senv.dP me.keyTuple.d (Layout.dtOf_eq senv.hE) (Layout.dtOf_eq senv.hPE) senv.pdflt js
    [⟨_, Term.share s.key⟩] (startSplit L senv.requests me s).1 (nb s)).1,
    st.flatMap fun s => (ownSlots (startSplit L senv.requests me s).2 (qb s)).1)

def reqCount (K : RequestKeys L e) {m : MachineV T d e} (me : MachineEnv L m)
    (st : List (StartSlot L m)) : Term .int :=
  sumT (st.map fun s => Term.share (sizeT (startSplit L K me s).1))

def ownCount (K : RequestKeys L e) {m : MachineV T d e} (me : MachineEnv L m)
    (st : List (StartSlot L m)) : Term .int :=
  if K.owns.isEmpty then .int 0 else sumT (st.map fun s => Term.share (sizeT (startSplit L K me s).2))

def encodeStarts {v : ServiceV T} (lf : LayoutFacts v) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds)
    (senv : StepEnv L v) :
    (ms : List (MachineV T d v.event)) → PerMachine (MachineEnv L) ms → PerMachine (fun m => List (StartSlot L m)) ms → (n q : Term .int) →
    Except EncodeGap (List (PendingSlot L T) × Term .int × List (OwnSlot L v.event) × Term .int)
  | [], .nil, .nil, n, q => pure ([], n, [], q)
  | m :: ms, .cons me mes, .cons st sts, n, q => do
    let js := shapeIdxs lf.shapes os ⟨[m.key], .machine m.name m.key⟩
    let ord ← need (lacks T m.key) (ordOf? L T m.key)
    let cR := st.map fun s => (s, Term.share (sizeT (startSplit L senv.requests me s).1))
    let cO := st.map fun s => (s, Term.share (sizeT (startSplit L senv.requests me s).2))
    let SO := startParts L senv me js (rankBase ord n cR) (rankBase ord q cO) st
    let q' := if senv.requests.owns.isEmpty then q else Term.add q (ownCount L senv.requests me st)
    let (rest, n', orest, q'') ← encodeStarts lf os senv ms mes sts (.add n (reqCount L senv.requests me st)) q'
    pure (SO.1 ++ rest, n', SO.2 ++ orest, q'')

def encodePending (v : ServiceV T) (pending : Term (L.sort (pendingTable T))) (news : List (PendingSlot L T)) :
    Except EncodeGap (Term (L.sort (pendingTable T)) × Term .bool) := do
  let (dx, n, dt) ← collD L (layoutTable v) (pendingTable T) [.dsl .fresh [], pendingEntry T]
  let (S, c) := moveAll dx dt (slotsOf (L.dtOf (pendingTable T)) dt n [L.sort (.dsl .fresh []), L.sort (pendingEntry T)] pending) (news.map PendingSlot.slot)
  pure (slotsTerm (L.dtOf (pendingTable T)) dt S, c)

/-- `encodePending` with the service's layout table `lt` built once. -/
def encodePendingIn (lt : List TypeDecl) (pending : Term (L.sort (pendingTable T))) (news : List (PendingSlot L T)) :
    Except EncodeGap (Term (L.sort (pendingTable T)) × Term .bool) := do
  let (dx, n, dt) ← collD L lt (pendingTable T) [.dsl .fresh [], pendingEntry T]
  let (S, c) := moveAll dx dt (slotsOf (L.dtOf (pendingTable T)) dt n [L.sort (.dsl .fresh []), L.sort (pendingEntry T)] pending) (news.map PendingSlot.slot)
  pure (slotsTerm (L.dtOf (pendingTable T)) dt S, c)

theorem encodePendingIn_eq {v : ServiceV T} {lt : List TypeDecl} (h : lt = layoutTable v)
    (pending : Term (L.sort (pendingTable T))) (news : List (PendingSlot L T)) :
    encodePendingIn L lt pending news = encodePending L v pending news := by
  subst h; rfl

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

def WritesEntry {v : ServiceV T} (lf : LayoutFacts v) (ds : List (String × (ExternalDeclaredV T)))
    (x : (Requester T × RequestV T v.event) × Nat)
    (y : (Ty.dsl .fresh []).den (layoutTable v) × (pendingEntry T).den (layoutTable v)) : Prop :=
  y.1 = x.2 ∧ Step.Writes ds x (pendingOf lf.shapes y.1 (lf.entry y.2))

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

theorem holds2_append {α : Type} {E : α → List Val → Prop} {ys zs : List α} {sv tv : List (Bool × List Val)}
    (h1 : Holds2 E ys sv) (h2 : Holds2 E zs tv) : Holds2 E (ys ++ zs) (sv ++ tv) := by
  unfold Holds2 at *
  rw [occupied_append]
  exact forall2_append h1 h2

def NewsAt (M : SolverModel) (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) (ds : List (String × (ExternalDeclaredV T)))
    (news : List (PendingSlot L T)) (xs : List ((Requester T × RequestV T v.event) × Nat)) : Prop :=
  ∃ sv zs, SlotsDen M (news.map PendingSlot.slot) sv ∧ (∀ p ∈ sv, p.2.length = 2) ∧
    Holds2 (ETab (T := layoutTable v) L (.dsl .fresh []) (pendingEntry T)) zs sv ∧
    ∃ ys, ys.Perm xs ∧ Forall2 (WritesEntry lf ds) ys zs

abbrev NewsRel (M : SolverModel) (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) (ds : List (String × (ExternalDeclaredV T)))
    (news : List (PendingSlot L T)) (reqs : List (Requester T × RequestV T v.event)) (n0 : Nat) : Prop :=
  NewsAt M L lf ds news (reqs.zipIdx n0)

theorem newsAt_append {v : ServiceV T} {lf : LayoutFacts v} {ds : List (String × (ExternalDeclaredV T))} {S S' : List (PendingSlot L T)}
    {xs xs' : List ((Requester T × RequestV T v.event) × Nat)} (h : NewsAt M L lf ds S xs) (h' : NewsAt M L lf ds S' xs') :
    NewsAt M L lf ds (S ++ S') (xs ++ xs') := by
  obtain ⟨sv, zs, hS, hw, hh, ys, hp, hq⟩ := h
  obtain ⟨sv', zs', hS', hw', hh', ys', hp', hq'⟩ := h'
  refine ⟨sv ++ sv', zs ++ zs', by rw [List.map_append]; exact slotsDen_append hS hS', ?_, holds2_append hh hh',
    ys ++ ys', hp.append hp', forall2_append hq hq'⟩
  intro p hp; rcases List.mem_append.1 hp with hp | hp
  · exact hw p hp
  · exact hw' p hp

theorem newsAt_perm {v : ServiceV T} {lf : LayoutFacts v} {ds : List (String × (ExternalDeclaredV T))} {S : List (PendingSlot L T)}
    {xs xs' : List ((Requester T × RequestV T v.event) × Nat)} (h : NewsAt M L lf ds S xs) (hp : xs.Perm xs') :
    NewsAt M L lf ds S xs' := by
  obtain ⟨sv, zs, hS, hw, hh, ys, hy, hq⟩ := h
  exact ⟨sv, zs, hS, hw, hh, ys, hy.trans hp, hq⟩

theorem newsRel_append {v : ServiceV T} {lf : LayoutFacts v} {ds : List (String × (ExternalDeclaredV T))} {S S' : List (PendingSlot L T)}
    {reqs reqs' : List (Requester T × RequestV T v.event)} {n0 : Nat} (h : NewsRel M L lf ds S reqs n0)
    (h' : NewsRel M L lf ds S' reqs' (n0 + reqs.length)) : NewsRel M L lf ds (S ++ S') (reqs ++ reqs') n0 := by
  unfold NewsRel; rw [List.zipIdx_append]; exact newsAt_append h h'

theorem externalSlots_rel {v : ServiceV T} {lf : LayoutFacts v} (K : RequestKeys L v.event) {P : List (AnySite T)} (hP : SitesUnique P) {ks : List Ty} (sd : RequesterShape ks) (snd : Requester T)
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) {ds : List (String × (ExternalDeclaredV T))}
    {os : Owners L v.event ds} {js : List (Option Nat)} (hjs : shapeIdxs lf.shapes os ⟨ks, sd⟩ = js)
    {dE nE dP nP dk : Nat} (hE : L.find? (.dsl .request [v.event]) = some (dE, nE))
    (hPE : L.find? (pendingEntry T) = some (dP, nP)) (dflt : Term (L.sort (pendingEntry T))) (keyT : List (Σ s, Term s)) :
    (S : List (Slot [L.sort (.dsl .request [v.event])])) → (sv : List (Bool × List Val)) → (reqs : List (RequestV T v.event)) →
    SlotsDen M S sv → Holds2 (EBag L (.dsl .request [v.event])) reqs sv → (∀ x ∈ reqs, x.Reach P) →
    (∀ x ∈ reqs, ShapedFrom lf.shapes ds snd x) → (∀ x ∈ reqs, x.isExternal = true) →
    (reqs ≠ [] → ∃ kv, sd.requester kv = snd ∧ RelStructureFree L (.tuple ks) kv (.ctor dk 0 (keyT.map (·.2.denote M)))) →
    {n : Term .int} → {n0 : Nat} →
    n.denote M = .int n0 →
    (externalSlots L T K dE dP dk (Layout.dtOf_eq hE) (Layout.dtOf_eq hPE) dflt js keyT S n).2.denote M = .int ((n0 + reqs.length : Nat) : Int) ∧
      NewsRel M L lf ds (externalSlots L T K dE dP dk (Layout.dtOf_eq hE) (Layout.dtOf_eq hPE) dflt js keyT S n).1 (reqs.map (snd, ·)) n0
  | [], [], reqs, _, hh, _, _, _, _, n, n0, hn => by
    cases reqs with
    | nil => exact ⟨by simpa [externalSlots] using hn, [], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩
    | cons _ _ => exact hh.elim
  | (f, t, ()) :: S, (b, vs) :: sv, reqs, ⟨hf, hx, hS⟩, hh, hr, hat, hrq, hK, n, n0, hn => by
    have hl : (SlotItems.denotes M (pendingSlot L T K dE dP dk (Layout.dtOf_eq hE) (Layout.dtOf_eq hPE) dflt js keyT f n t).slot.2).length = 2 := by
      simp [pendingSlot, PendingSlot.slot, SlotItems.denotes]
    cases b with
    | false =>
      have hn' : (Term.share (.add n (.ite f (.int 1) (.int 0)))).denote M = .int n0 := by
        simp [Term.denote_share, Term.denote, hn, hf, Val.toInt, Val.toBool]
      obtain ⟨h1, sv', zs, hS', hw, hh', xs', hp, hq⟩ :=
        externalSlots_rel K hP sd snd hshs hjs hE hPE dflt keyT S sv reqs hS (by simpa [Holds2, occupied] using hh) hr hat hrq
          hK hn'
      refine ⟨h1, (false, _) :: sv', zs, ⟨hf, rfl, hS'⟩, ?_, by simpa [Holds2, occupied] using hh', xs', hp, hq⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hl, hw⟩
    | true =>
      match reqs, hh with
      | x :: reqs, ⟨⟨z, hz, hxz⟩, hh⟩ =>
        have hn' : (Term.share (.add n (.ite f (.int 1) (.int 0)))).denote M = .int ((n0 + 1 : Nat) : Int) := by
          simp [Term.denote_share, Term.denote, hn, hf, Val.toInt, Val.toBool]
        obtain ⟨h1, sv', zs, hS', hw, hh', xs', hp, hq⟩ :=
          externalSlots_rel K hP sd snd hshs hjs hE hPE dflt keyT S sv reqs hS hh (fun y hy => hr y (by simp [hy]))
            (fun y hy => hat y (by simp [hy])) (fun y hy => hrq y (by simp [hy])) (fun _ => hK (by simp)) hn'
        rw [hz] at hx
        have ht : t.denote M = z := by simpa [Term.denotes] using hx
        obtain ⟨kv, rfl, hkv⟩ := hK (by simp)
        obtain ⟨xr, o, rfl, ho, y, hyrel, hpend⟩ := entry_rel (M := M) hP lf sd hshs hjs hE hPE kv hkv
          (hr x (by simp)) (hat x (by simp)) (hrq x (by simp)) (reqT := (Term.share t).cast (by rw [← Layout.dtOf_eq hE]))
          (by rw [Term.denote_cast, Term.denote_share, ht]; exact hxz) n0 (dflt.cast (by rw [← Layout.dtOf_eq hPE]; rfl))
        refine ⟨by show (externalSlots L T K dE dP dk (Layout.dtOf_eq hE) (Layout.dtOf_eq hPE) dflt js keyT S _).2.denote M = _; rw [h1]; simp; omega, (true, _) :: sv',
          ((n0 : Nat), y) :: zs, ⟨hf, rfl, hS'⟩, ?_, ⟨⟨_, _, rfl, by simp only [pendingSlot, Term.denote_share]; exact (RelWith_dsl L).2 hn, ?_⟩, hh'⟩,
          ((sd.requester kv, .external xr), n0) :: xs', ?_, ⟨⟨rfl, xr, o, rfl, ho, hpend⟩, hq⟩⟩
        · simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨hl, hw⟩
        · simp only [pendingSlot, Term.denote_share, Term.denote_cast]
          rw [K.hexternals]
          exact hyrel
        · simp only [List.map_cons, List.zipIdx_cons]
          exact hp.cons _
  | [], _ :: _, _, h, _, _, _, _, _, _, _, _ | _ :: _, [], _, h, _, _, _, _, _, _, _, _ => h.elim

theorem free_of_nil {α : Type} {E : α → List Val → Prop} : {sv : List (Bool × List Val)} → Holds2 E [] sv →
    ∀ p ∈ sv, p.1 = false
  | [], _, _, hp => nomatch hp
  | (b, _) :: sv, h, p, hp => by
    cases b with
    | true => exact h.elim
    | false =>
      rcases List.mem_cons.1 hp with rfl | hp
      · rfl
      · exact free_of_nil (by simpa [Holds2, occupied] using h) p hp

theorem externalSlots_free {v : ServiceV T} {lf : LayoutFacts v} {ds : List (String × (ExternalDeclaredV T))} (K : RequestKeys L v.event)
    (dE dP dk : Nat)
    (hE : L.dtOf (.dsl .request [v.event]) = dE) (hP : L.dtOf (pendingEntry T) = dP) (dflt : Term (L.sort (pendingEntry T)))
    (js : List (Option Nat)) (keyT : List (Σ s, Term s)) :
    (S : List (Slot [L.sort (.dsl .request [v.event])])) → (sv : List (Bool × List Val)) → SlotsDen M S sv →
    (∀ p ∈ sv, p.1 = false) → (n : Term .int) → NewsAt M L lf ds (externalSlots L T K dE dP dk hE hP dflt js keyT S n).1 []
  | [], [], _, _, _ => ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩
  | (f, t, ()) :: S, (b, vs) :: sv, ⟨hf, _, hS⟩, hfree, n => by
    obtain rfl : b = false := hfree _ List.mem_cons_self
    obtain ⟨sv', zs, hS', hw, hh, ys, hp, hq⟩ :=
      externalSlots_free K dE dP dk hE hP dflt js keyT S sv hS (fun p hp => hfree p (List.mem_cons_of_mem _ hp))
        (Term.share (.add n (.ite f (.int 1) (.int 0))))
    refine ⟨(false, _) :: sv', zs, ⟨hf, rfl, hS'⟩, ?_, by simpa [Holds2, occupied] using hh, ys, hp, hq⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by simp [pendingSlot, SlotItems.denotes], hw⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

theorem ownSlots_free : (S : List (Slot [L.sort (.dsl .request [e])])) → (sv : List (Bool × List Val)) → SlotsDen M S sv →
    (∀ p ∈ sv, p.1 = false) → (q : Term .int) → OwnAt (T := T) (e := e) M L (ownSlots S q).1 []
  | [], [], _, _, _ => ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], by simp⟩
  | (f, t, ()) :: S, (b, vs) :: sv, ⟨hf, _, hS⟩, hfree, q => by
    obtain rfl : b = false := hfree _ List.mem_cons_self
    obtain ⟨sv', zs, hS', hw, hh, hp⟩ :=
      ownSlots_free S sv hS (fun p hp => hfree p (List.mem_cons_of_mem _ hp)) (Term.share (.add q (.ite f (.int 1) (.int 0))))
    refine ⟨(false, _) :: sv', zs, ⟨hf, rfl, hS'⟩, ?_, by simpa [Holds2, occupied] using hh, hp⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨rfl, hw⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

theorem split_view (K : RequestKeys L e) {dE nE : Nat} (hE : L.find? (.dsl .request [e]) = some (dE, nE))
    {LS : List (Slot [L.sort (.dsl .request [e])])}
    {sv : List (Bool × List Val)} {reqs : List (RequestV T e)} (hS : SlotsDen M LS sv)
    (hh : Holds2 (EBag L (.dsl .request [e])) reqs sv) :
    let SP := splitItems K LS
    ∃ sv1 sv2, SlotsDen M SP.1 sv1 ∧ Holds2 (EBag L (.dsl .request [e])) (reqs.filter (·.isExternal) : List (RequestV T e)) sv1 ∧
      SlotsDen M SP.2 sv2 ∧ Holds2 (EBag L (.dsl .request [e])) (reqs.filter (!·.isExternal) : List (RequestV T e)) sv2 := by
  intro SP
  obtain ⟨_, rfl, _, rfl, _, rfl⟩ := K
  by_cases ho : (L.ownsOf e).isEmpty
  · have hall : ∀ x ∈ reqs, x.isExternal = true := by
      intro x hx
      obtain ⟨vs, -, z, -, hz⟩ := forall2_mem_left hh _ hx
      exact external_of_rel (List.isEmpty_iff.1 ho) hz
    have h1 : reqs.filter (·.isExternal) = reqs := List.filter_eq_self.2 hall
    have h2 : reqs.filter (!·.isExternal) = [] := List.filter_eq_nil_iff.2 fun x hx => by simp [hall x hx]
    simp only [SP, splitItems, ho, ↓reduceIte]
    exact ⟨sv, [], hS, (congrArg (fun l : List (RequestV T e) => Holds2 (EBag L (.dsl .request [e])) l sv) h1).mpr hh,
      trivial, (congrArg (fun l : List (RequestV T e) => Holds2 (EBag L (.dsl .request [e])) l []) h2).mpr trivial⟩
  · simp only [SP, splitItems, ho, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨sv1, hS1, hh1⟩ := gateOwn_rel (M := M) _ hE false LS sv reqs hS hh
    obtain ⟨sv2, hS2, hh2⟩ := gateOwn_rel (M := M) _ hE true LS sv reqs hS hh
    have e1 : (reqs.filter fun x => false == !x.isExternal) = reqs.filter (·.isExternal) := by
      congr 1; funext x; cases x.isExternal <;> rfl
    have e2 : (reqs.filter fun x => true == !x.isExternal) = reqs.filter (!·.isExternal) := by
      congr 1; funext x; cases x.isExternal <;> rfl
    exact ⟨sv1, sv2, hS1, (congrArg (fun l : List (RequestV T e) => Holds2 (EBag L (.dsl .request [e])) l sv1) e1).mp hh1,
      hS2, (congrArg (fun l : List (RequestV T e) => Holds2 (EBag L (.dsl .request [e])) l sv2) e2).mp hh2⟩

theorem list_parts {v : ServiceV T} {lf : LayoutFacts v} (K : RequestKeys L v.event) {P : List (AnySite T)} (hP : SitesUnique P) {ks : List Ty} (sd : RequesterShape ks) (snd : Requester T)
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) {ds : List (String × (ExternalDeclaredV T))}
    {os : Owners L v.event ds} {js : List (Option Nat)} (hjs : shapeIdxs lf.shapes os ⟨ks, sd⟩ = js)
    {dE nE dP nP dk : Nat} (hE : L.find? (.dsl .request [v.event]) = some (dE, nE))
    (hPE : L.find? (pendingEntry T) = some (dP, nP)) (dflt : Term (L.sort (pendingEntry T))) (keyT : List (Σ s, Term s))
    {LS : List (Slot [L.sort (.dsl .request [v.event])])} {sv : List (Bool × List Val)} {reqs : List (RequestV T v.event)}
    (hS : SlotsDen M LS sv)
    (hh : Holds2 (EBag L (.dsl .request [v.event])) reqs sv) (hr : ∀ x ∈ reqs, x.Reach P)
    (hat : ∀ x ∈ reqs, ShapedFrom lf.shapes ds snd x)
    (hK : reqs ≠ [] → ∃ kv, sd.requester kv = snd ∧ RelStructureFree L (.tuple ks) kv (.ctor dk 0 (keyT.map (·.2.denote M))))
    {n q : Term .int} {n0 q0 : Nat} (hn : n.denote M = .int n0) (hq : q.denote M = .int q0) :
    let SP := splitItems K LS
    let R := externalSlots L T K dE dP dk (Layout.dtOf_eq hE) (Layout.dtOf_eq hPE) dflt js keyT SP.1 n
    let O := ownSlots SP.2 q
    let reqs' := reqs.map (snd, ·)
    R.2.denote M = .int ((n0 + (Step.externalRequests reqs').length : Nat) : Int) ∧ NewsRel M L lf ds R.1 (Step.externalRequests reqs') n0 ∧
      O.2.denote M = .int ((q0 + (Step.queuedOf reqs').length : Nat) : Int) ∧ OwnRel M L O.1 (Step.queuedOf reqs') q0 := by
  intro SP R O reqs'
  have hreq : Step.externalRequests reqs' = (reqs.filter (·.isExternal)).map (snd, ·) := by
    simp only [Step.externalRequests, reqs', List.filter_map]; rfl
  have hqd : (Step.queuedOf reqs').map RequestV.own = reqs.filter (!·.isExternal) := by
    rw [Step.queuedOf_request]
    simp only [reqs', List.filter_map, List.map_map]
    exact List.map_id'' (fun _ => rfl) _
  obtain ⟨sv1, sv2, hS1, hh1, hS2, hh2⟩ := split_view K hE hS hh
  rw [hreq]
  obtain ⟨r1, r2⟩ := externalSlots_rel K hP sd snd hshs hjs hE hPE dflt keyT _ sv1 _ hS1 hh1
    (fun x hx => hr x (List.mem_filter.1 hx).1) (fun x hx => hat x (List.mem_filter.1 hx).1)
    (fun x hx => (List.mem_filter.1 hx).2) (fun h => hK fun he => h (by simp [he])) hn
  obtain ⟨o1, o2⟩ := ownSlots_rel _ sv2 _ hS2
    ((congrArg (fun l : List (RequestV T v.event) => Holds2 (EBag L (.dsl .request [v.event])) l sv2) hqd).mpr hh2) hq
  exact ⟨by simpa using r1, r2, o1, o2⟩

theorem start_counts {v : ServiceV T} (senv : StepEnv L v) (m : MachineV T d v.event) (me : MachineEnv L m)
    {α : Type}
    (κ : α → m.key.den0 T) (F : α → List (RequestV T v.event)) (w : StartSlot L m) :
    CountOk M L m κ F (fun a => (Step.externalRequests (sentList m κ F a)).length) w (Term.share (sizeT (startSplit L senv.requests me w).1)) ∧
      CountOk M L m κ F (fun a => (Step.queuedOf (sentList m κ F a)).length) w
        (Term.share (sizeT (startSplit L senv.requests me w).2)) := by
  have hsz : ∀ {b : Bool} (hf : w.flag.denote M = .bool b) {xs : List (RequestV T v.event)},
      (b = true → RelV L (.list (.dsl .request [v.event])) xs (w.requests.denote M)) →
      (sizeT (startSplit L senv.requests me w).1).share.denote M = .int ((if b then xs else []).filter (·.isExternal)).length ∧
      (sizeT (startSplit L senv.requests me w).2).share.denote M = .int ((if b then xs else []).filter (!·.isExternal)).length :=
    fun hf _ hx => by
      obtain ⟨sv, hS, hh⟩ := startItems_view me.requests.h w hf hx
      obtain ⟨sv1, sv2, hS1, hh1, hS2, hh2⟩ := split_view senv.requests senv.hE hS hh
      rw [Term.denote_share, Term.denote_share, sizeT_den hS1, sizeT_den hS2, ← holds2_length hh1,
        ← holds2_length hh2]
      exact ⟨rfl, rfl⟩
  have hreq : ∀ a, (Step.externalRequests (sentList m κ F a)).length = ((F a : List (RequestV T v.event)).filter (·.isExternal)).length :=
    fun a => by rw [Step.externalRequests, sentList, List.filter_map, List.length_map]; rfl
  have hqd : ∀ a, (Step.queuedOf (sentList m κ F a)).length = ((F a : List (RequestV T v.event)).filter (!·.isExternal)).length :=
    fun a => by rw [Step.length_queuedOf, sentList, List.filter_map, List.length_map]; rfl
  refine ⟨⟨fun hf => ?_, fun a hf ha => ?_⟩, ⟨fun hf => ?_, fun a hf ha => ?_⟩⟩
  · simpa using (hsz hf (xs := []) fun h => nomatch h).1
  · obtain ⟨zk, z, hz, -, hl⟩ := ha
    simp only [List.cons.injEq, and_true] at hz
    show _ = Val.int ((Step.externalRequests (sentList m κ F a)).length : Int)
    rw [hreq]; simpa using (hsz hf (xs := F a) fun _ => hz.2 ▸ hl).1
  · simpa using (hsz hf (xs := []) fun h => nomatch h).2
  · obtain ⟨zk, z, hz, -, hl⟩ := ha
    simp only [List.cons.injEq, and_true] at hz
    show _ = Val.int ((Step.queuedOf (sentList m κ F a)).length : Int)
    rw [hqd]; simpa using (hsz hf (xs := F a) fun _ => hz.2 ▸ hl).2

def StartSlots (M : SolverModel) (L : Layout) (once : Bool) (m : MachineV T d e) (starts : List (StartSlot L m))
    (reqs : List (Requester T × RequestV T e)) : Prop :=
  ∃ (α : Type) (κ : α → m.key.den0 T) (F : α → List (RequestV T e)) (E items : List α)
    (svX : List (Bool × List Val)), SlotsDen M (starts.map StartSlot.slot) svX ∧
    Holds2 (EList (L := L) m κ F) E svX ∧ E.Perm items ∧ items.Pairwise (fun a b => Ty.cmp m.key (κ a) (κ b) = .lt) ∧
    (once = true → items.Pairwise fun a b => F a = [] ∨ F b = []) ∧ reqs = items.flatMap (sentList m κ F)

def StartsRel (M : SolverModel) (L : Layout) (once : Bool) :
    (ms : List (MachineV T d e)) → PerMachine (fun m => List (StartSlot L m)) ms →
    PerMachine (fun _ => List (Requester T × RequestV T e)) ms → Prop
  | [], .nil, .nil => True
  | m :: ms, .cons st sts, .cons reqs reqss => StartSlots M L once m st reqs ∧ StartsRel M L once ms sts reqss

theorem machines_starts {v : ServiceV T} (dat : v.data.den0 T) (tnow : Int) (ev : v.event.den0 T) {data : Term (L.sort v.data)} {now : Term .int} {evT : Term (L.sort v.event)}
    (hdata : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (data.denote M)) (hnow : now.denote M = .int tnow)
    (hevT : RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree ev) (evT.denote M)) {hrT : v.data.termCoded = true}
    {heT : v.event.termCoded = true} :
    (ms : List (MachineV T v.data v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (sms : Step.Machines ms) → (outs : PerMachine (ReactOut L) ms) →
    {c : Term .bool} → MachinesRel M L ms xs sms → (∀ m ∈ ms, m.key.orderable T = true ∧ m.key.ordered T = true) →
    encodeMachines L hrT heT ms mes xs data now evT = .ok (outs, c) → Holds M c →
    ∃ reqss, StartsRel M L false ms (outs.map (·.starts)) reqss ∧
      reqss.toList.flatten = (sms.toSigma.map fun sm => (Step.machineStep dat tnow ev sm.1 sm.2).2).flatten
  | [], .nil, .nil, .nil, outs, c, _, _, henc, _ => by
    simp only [encodeMachines, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at henc
    obtain ⟨rfl, -⟩ := henc
    exact ⟨.nil, trivial, rfl⟩
  | m :: ms, .cons me mes, .cons x xs, .cons insts sms, outs, c, ⟨⟨tbl, htbl, hsm⟩, hrest⟩, hor, henc, hc => by
    obtain ⟨⟨a, c1⟩, h1, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨as, c2⟩, h2, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    obtain ⟨hc1, hc2⟩ := (holds_andT _ _).1 hc
    obtain ⟨ho, hko⟩ := hor m (by simp)
    subst hsm
    obtain ⟨svX, E, hX, hh, hEp⟩ := machine_starts m ho dat tnow ev hdata hnow hevT tbl htbl h1 hc1
    obtain ⟨reqss, hst, hfl⟩ :=
      machines_starts dat tnow ev hdata hnow hevT ms mes xs sms as hrest (fun m' hm => hor m' (by simp [hm])) h2 hc2
    refine ⟨.cons (Step.machineStep dat tnow ev m (instancesIn m tbl)).2 reqss, ⟨⟨m.key.den0 T, id,
      startedOf m (instancesOf m tbl) dat tnow ev, E, _, svX, hX, hh, hEp,
      sortBy_dedup_lt hko (m.instances.fn (dat, ())), (fun h => by cases h),
      machineStep_requests m (Ty.isKeyable_of_orderable _ ho) (instancesIn m tbl) dat tnow ev⟩, hst⟩, ?_⟩
    simp [hfl]

section
variable {P : List (AnySite T)} (hP : SitesUnique P) {v : ServiceV T} {lf : LayoutFacts v} (hshs : ∀ sh ∈ lf.shapes, sh.InSites P)
  {ds : List (String × (ExternalDeclaredV T))} (senv : StepEnv L v) (m : MachineV T d v.event) {os : Owners L v.event ds} {js : List (Option Nat)}
  (hjs : shapeIdxs lf.shapes os ⟨[m.key], .machine m.name m.key⟩ = js) (me : MachineEnv L m)
  {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T v.event))
include hP hshs hjs

theorem slots_parts (nb qb : StartSlot L m → Term .int) (na qa : α → Nat) :
    (ws : List (StartSlot L m)) → (svX : List (Bool × List Val)) → (E : List α) → SlotsDen M (ws.map StartSlot.slot) svX →
    Holds2 (EList (L := L) m κ F) E svX →
    (∀ a ∈ E, ∀ x ∈ F a, x.Reach P ∧ ShapedFrom lf.shapes ds (.machine m.name ⟨m.key, κ a⟩) x) →
    (∀ w ∈ ws, ∀ a, w.flag.denote M = .bool true → EList (L := L) m κ F a ([w.key.denote M, w.requests.denote M]) →
      (nb w).denote M = .int (na a) ∧ (qb w).denote M = .int (qa a)) →
    NewsAt M L lf ds (startParts L senv me js nb qb ws).1
        (E.flatMap fun a => (Step.externalRequests (sentList m κ F a)).zipIdx (na a)) ∧
      OwnAt M L (startParts L senv me js nb qb ws).2
        (E.flatMap fun a => ((Step.queuedOf (sentList m κ F a)).map RequestV.own).zipIdx (qa a))
  | [], [], E, _, hE, _, _ => by
    cases E with
    | nil => exact ⟨⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩,
        ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], by simp⟩⟩
    | cons _ _ => exact hE.elim
  | w :: ws, (b, vs) :: svX, E, ⟨hf, hvs, hX⟩, hE, hreach, hb => by
    cases b with
    | false =>
      have ih := slots_parts nb qb na qa ws svX E hX (by simpa [Holds2, occupied] using hE) hreach
        (fun w' hw' => hb w' (List.mem_cons_of_mem _ hw'))
      obtain ⟨sv, hS, hh⟩ := startItems_view (xs := []) me.requests.h w hf (fun h => nomatch h)
      obtain ⟨sv1, sv2, hS1, hh1, hS2, hh2⟩ := split_view senv.requests senv.hE hS hh
      exact ⟨newsAt_append (externalSlots_free senv.requests senv.dE senv.dP me.keyTuple.d _ _ senv.pdflt js _ _ sv1 hS1 (free_of_nil hh1) _) ih.1,
        ownAt_append (ownSlots_free _ sv2 hS2 (free_of_nil hh2) _) ih.2⟩
    | true =>
      match E, hE with
      | a :: E, ⟨ha, hE⟩ =>
        have ih := slots_parts nb qb na qa ws svX E hX hE (fun a' ha' => hreach a' (List.mem_cons_of_mem _ ha'))
          (fun w' hw' => hb w' (List.mem_cons_of_mem _ hw'))
        have hw : EList (L := L) m κ F a ([w.key.denote M, w.requests.denote M]) := by
          rw [show [w.key.denote M, w.requests.denote M] = vs from hvs]; exact ha
        obtain ⟨hn, hq⟩ := hb w List.mem_cons_self a hf hw
        obtain ⟨zk, z, hz, hk, hl⟩ := hw
        simp only [List.cons.injEq, and_true] at hz
        obtain ⟨sv, hS, hh⟩ := startItems_view me.requests.h w hf (xs := F a) (fun _ => hz.2 ▸ hl)
        simp only at hh
        obtain ⟨-, hnews, -, hown⟩ := list_parts senv.requests hP (.machine m.name m.key) (.machine m.name ⟨m.key, κ a⟩) hshs hjs
          senv.hE senv.hPE senv.pdflt [⟨_, Term.share w.key⟩] hS hh (fun x hx => (hreach a List.mem_cons_self x hx).1)
          (fun x hx => (hreach a List.mem_cons_self x hx).2)
          (fun _ => ⟨(κ a, ()), rfl, by
            rw [show ([(⟨_, Term.share w.key⟩ : Σ s, Term s)]).map (·.2.denote M) = [zk] by simp [Term.denote_share, hz.1]]
            exact machineKey_rel m (κ a) hk me.keyTuple.h⟩) hn hq
        exact ⟨newsAt_append hnews ih.1, ownAt_append hown ih.2⟩
  | [], _ :: _, _, h, _, _, _ | _ :: _, [], _, h, _, _, _ => h.elim

end

theorem sumT_zero : (ts : List (Term .int)) → (∀ t ∈ ts, t.denote M = .int 0) → (sumT ts).denote M = .int 0
  | [], _ => rfl
  | t :: ts, h => by
    simp only [sumT, Term.denote, h t List.mem_cons_self, sumT_zero ts fun u hu => h u (List.mem_cons_of_mem _ hu), Val.toInt]
    rfl

theorem counts_den {v : ServiceV T} (senv : StepEnv L v) (m : MachineV T d v.event) (me : MachineEnv L m)
    {α : Type}
    (κ : α → m.key.den0 T) (F : α → List (RequestV T v.event)) {st : List (StartSlot L m)} {svX : List (Bool × List Val)} {E : List α}
    (hX : SlotsDen M (st.map StartSlot.slot) svX) (hh : Holds2 (EList (L := L) m κ F) E svX) :
    (reqCount L senv.requests me st).denote M = .int (E.map fun a => (Step.externalRequests (sentList m κ F a)).length).sum ∧
      (ownCount L senv.requests me st).denote M = .int (E.map fun a => (Step.queuedOf (sentList m κ F a)).length).sum := by
  have hR := count_sum m κ F _ _ st svX E hX hh fun w _ => (start_counts senv m me κ F w).1
  have hO := count_sum m κ F _ _ st svX E hX hh fun w _ => (start_counts senv m me κ F w).2
  refine ⟨hR, ?_⟩
  unfold ownCount
  split
  · rename_i ho
    have h0 := sumT_zero (M := M) (st.map fun s => Term.share (sizeT (startSplit L senv.requests me s).2)) fun t ht => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 ht
      simp only [startSplit, splitItems, ho, ↓reduceIte]; rfl
    rw [← hO]; exact h0.symm
  · exact hO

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

theorem starts_rel {P : List (AnySite T)} (hP : SitesUnique P) {v : ServiceV T} {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds)
    (senv : StepEnv L v) :
    (ms : List (MachineV T d v.event)) → (mes : PerMachine (MachineEnv L) ms) → (sts : PerMachine (fun m => List (StartSlot L m)) ms) →
    (reqss : PerMachine (fun _ => List (Requester T × RequestV T v.event)) ms) → StartsRel M L false ms sts reqss →
    (∀ x ∈ reqss.toList.flatten, x.2.Reach P) → (∀ x ∈ reqss.toList.flatten, ShapedFrom lf.shapes ds x.1 x.2) →
    {n q : Term .int} → {n0 q0 : Nat} → n.denote M = .int n0 → q.denote M = .int q0 →
    {news : List (PendingSlot L T)} → {n' : Term .int} → {owns : List (OwnSlot L v.event)} → {q' : Term .int} →
    encodeStarts L lf os senv ms mes sts n q = .ok (news, n', owns, q') →
    n'.denote M = .int ((n0 + (Step.externalRequests reqss.toList.flatten).length : Nat) : Int) ∧
      NewsRel M L lf ds news (Step.externalRequests reqss.toList.flatten) n0 ∧
      q'.denote M = .int ((q0 + (Step.queuedOf reqss.toList.flatten).length : Nat) : Int) ∧
      OwnRel M L owns (Step.queuedOf reqss.toList.flatten) q0
  | [], .nil, .nil, .nil, _, _, _, n, q, n0, q0, hn, hq, news, n', owns, q', henc => by
    simp only [encodeStarts, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at henc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := henc
    exact ⟨by simpa using hn, ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩,
      by simpa using hq, ownRel_nil q0⟩
  | m :: ms, .cons me mes, .cons st sts, .cons reqs reqss, ⟨hst, hrest⟩, hreach, hshaped, n, q, n0, q0, hn, hq, news, n',
    owns, q', henc => by
    obtain ⟨ord, hord, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨rest, n'', orest, q''⟩, h4, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    replace hord := need_ok.1 hord
    obtain ⟨α, κ, F, E, items, svX, hX, hh, hEp, hks, -, rfl⟩ := hst
    let H : α → List (Requester T × RequestV T v.event) := fun a => Step.externalRequests (sentList m κ F a)
    let Q : α → List (RequestV T v.event) := fun a => (Step.queuedOf (sentList m κ F a)).map RequestV.own
    let cR : StartSlot L m → Term .int := fun w => Term.share (sizeT (startSplit L senv.requests me w).1)
    let cO : StartSlot L m → Term .int := fun w => Term.share (sizeT (startSplit L senv.requests me w).2)
    have hcR : ∀ w ∈ st, CountOk M L m κ F (fun a => (H a).length) w (cR w) :=
      fun w _ => (start_counts senv m me κ F w).1
    have hcO : ∀ w ∈ st, CountOk M L m κ F (fun a => (Q a).length) w (cO w) :=
      fun w _ => by simpa [Q, cO] using (start_counts senv m me κ F w).2
    have hmemE : ∀ a ∈ E, a ∈ items := fun a ha => hEp.mem_iff.1 ha
    have hsent : ∀ a ∈ E, ∀ x ∈ F a, x.Reach P ∧ ShapedFrom lf.shapes ds (.machine m.name ⟨m.key, κ a⟩) x := by
      intro a ha x hx
      have hmem : (Requester.machine m.name ⟨m.key, κ a⟩, x) ∈ items.flatMap (sentList m κ F) :=
        List.mem_flatMap.2 ⟨a, hmemE a ha, List.mem_map.2 ⟨x, hx, rfl⟩⟩
      exact ⟨hreach _ (by rw [PerMachine.toList_cons, List.flatten_cons]; exact List.mem_append_left _ hmem),
        hshaped _ (by rw [PerMachine.toList_cons, List.flatten_cons]; exact List.mem_append_left _ hmem)⟩
    let rk : (α → Nat) → α → Nat := fun W a =>
      (E.map fun b => if Ty.cmp m.key (κ b) (κ a) = .lt then W b else 0).sum
    have hbase : ∀ w ∈ st, ∀ a, w.flag.denote M = .bool true → EList (L := L) m κ F a ([w.key.denote M, w.requests.denote M]) →
        (rankBase ord n (st.map fun s => (s, cR s)) w).denote M = .int (n0 + rk (fun a => (H a).length) a : Nat) ∧
        (rankBase ord q (st.map fun s => (s, cO s)) w).denote M = .int (q0 + rk (fun a => (Q a).length) a : Nat) := by
      intro w _ a _ ha
      obtain ⟨zk, z, hz, hk, -⟩ := ha
      simp only [List.cons.injEq, and_true] at hz
      have hk' : RelV L m.key (Ty.up _ m.key_isStructureFree (κ a)) (w.key.denote M) := hz.1 ▸ hk
      have s1 := rank_sum m κ F (fun a => (H a).length) cR hord hk' st svX E hX hh hcR
      have s2 := rank_sum m κ F (fun a => (Q a).length) cO hord hk' st svX E hX hh hcO
      simp only [rankBase, List.map_map, Function.comp_def, Term.denote_share, Term.denote, hn, hq, s1, s2, Val.toInt]
      push_cast; exact ⟨rfl, rfl⟩
    obtain ⟨hnews, hown⟩ := slots_parts hP hshs senv m rfl me κ F _ _ _ _ st svX E hX hh hsent hbase
    have hN := newsAt_perm hnews (ranked_perm m κ hEp hks H n0)
    have hO := ownAt_perm hown (ranked_perm m κ hEp hks Q q0)
    rw [← externalRequests_flatMap] at hN
    rw [← queuedOf_flatMap] at hO
    obtain ⟨hsumR, hsumO⟩ := counts_den senv m me κ F hX hh
    have hlenR : (E.map fun a => (Step.externalRequests (sentList m κ F a)).length).sum =
        (Step.externalRequests (items.flatMap (sentList m κ F))).length := by
      rw [(hEp.map _).sum_nat, externalRequests_flatMap, length_flatMap']
    have hlenO : (E.map fun a => (Step.queuedOf (sentList m κ F a)).length).sum =
        (Step.queuedOf (items.flatMap (sentList m κ F))).length := by
      rw [(hEp.map _).sum_nat, ← List.length_map (f := RequestV.own), queuedOf_flatMap, length_flatMap']
      simp
    have hn' : (Term.add n (reqCount L senv.requests me st)).denote M =
        .int ((n0 + (Step.externalRequests (items.flatMap (sentList m κ F))).length : Nat) : Int) := by
      simp only [Term.denote, hn, hsumR, hlenR, Val.toInt]; push_cast; rfl
    have hq1 : (if senv.requests.owns.isEmpty then q else Term.add q (ownCount L senv.requests me st)).denote M =
        .int ((q0 + (Step.queuedOf (items.flatMap (sentList m κ F))).length : Nat) : Int) := by
      rw [hlenO] at hsumO
      split
      · rename_i ho
        simp only [ownCount, ho, ↓reduceIte] at hsumO
        have h0 : (Step.queuedOf (items.flatMap (sentList m κ F))).length = 0 := by
          injection hsumO with h; omega
        rw [h0]; simpa using hq
      · simp only [Term.denote, hq, hsumO, Val.toInt]; push_cast; rfl
    obtain ⟨hn2, hnews2, hq2, ho2⟩ :=
      starts_rel hP hshs os senv ms mes sts reqss hrest (fun x h => hreach x (by simp [h])) (fun x h => hshaped x (by simp [h]))
        hn' hq1 h4
    have hfl : ∀ reqs reqs' : List (Requester T × RequestV T v.event),
        Step.externalRequests (reqs ++ reqs') = Step.externalRequests reqs ++ Step.externalRequests reqs' ∧
        Step.queuedOf (reqs ++ reqs') = Step.queuedOf reqs ++ Step.queuedOf reqs' := fun _ _ => by
      simp [Step.externalRequests, Step.queuedOf, List.filter_append, List.filterMap_append]
    try rw [PerMachine.toList_cons, List.flatten_cons]
    rw [(hfl _ _).1, (hfl _ _).2]
    refine ⟨?_, newsRel_append hN hnews2, ?_, ownRel_append hO ho2⟩
    · rw [hn2, List.length_append]; congr 2; omega
    · rw [hq2, List.length_append]; congr 2; omega

end

section
variable {L : Layout} {M : SolverModel} {e : Ty}

theorem zipIdx_snd {α : Type} : (l : List α) → (n : Nat) → (l.zipIdx n).map (·.2) = List.range' n l.length
  | [], _ => rfl
  | _ :: l, n => by simp [List.zipIdx_cons, zipIdx_snd l (n + 1), List.range'_succ]

theorem pending_rel {v : ServiceV T} {lf : LayoutFacts v} {ds : List (String × (ExternalDeclaredV T))}
    {pending : Term (L.sort (pendingTable T))} {ps0 : List (Step.Pending T v.event)} (hpend : PendingRel L lf (pending.denote M) ps0)
    {n0 : Nat} (hbelow : ∀ p ∈ ps0, p.id < n0) (hnd : (ps0.map (·.id)).Nodup)
    {reqs : List (Requester T × RequestV T v.event)} {news : List (PendingSlot L T)} {sv : List (Bool × List Val)}
    {zs : List ((Ty.dsl .fresh []).den (layoutTable v) × (pendingEntry T).den (layoutTable v))} (hS : SlotsDen M (news.map PendingSlot.slot) sv)
    (hw : ∀ p ∈ sv, p.2.length = 2) (hh : Holds2 (ETab (T := layoutTable v) L (.dsl .fresh []) (pendingEntry T)) zs sv)
    {xs : List ((Requester T × RequestV T v.event) × Nat)} (hxs : xs.Perm (reqs.zipIdx n0)) (hq : Forall2 (WritesEntry lf ds) xs zs)
    {pT : Term (L.sort (pendingTable T))} {c : Term .bool} (henc : encodePending L v pending news = .ok (pT, c)) (hc : Holds M c) :
    ∃ ps, Forall2 (Step.Writes ds) (reqs.zipIdx n0) ps ∧
      PendingRel L lf (pT.denote M) (ps0 ++ ps) := by
  obtain ⟨⟨d, n, dt⟩, h1, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  obtain ⟨tbl, htbl, hlist⟩ := hpend
  obtain ⟨d', n', dt', sv0, hc0, hl, hv, hw0, ys0, hp0, hh0⟩ := (RelWith_table L).1 htbl
  obtain ⟨rfl, rfl, rfl⟩ := Layout.coll?_det (collD_coll h1) hc0
  obtain rfl := collD_dtOf h1
  have hT := slotsOf_den _ dt [L.sort (.dsl .fresh []), L.sort (pendingEntry T)] pending sv0 hv hw0
  rw [hl] at hT
  obtain ⟨tv', zs', hS', hl', hw', hperm, hh'⟩ := moveAll_rel _ dt hS hw hh hT hw0 hh0 hc
  obtain ⟨zs'', hzp, hq'⟩ := forall2_perm hxs (forall2_flip hq)
  have hq'' := forall2_flip hq'
  refine ⟨zs''.map fun y => pendingOf lf.shapes y.1 (lf.entry y.2), forall2_map_right (R := fun a y => Step.Writes ds a (pendingOf lf.shapes y.1 (lf.entry y.2))) _ (fun _ _ h => h) (forall2_imp (fun _ _ h => h.2) hq''), ?_⟩
  let key : (Ty.dsl .fresh []).den (layoutTable v) × (pendingEntry T).den (layoutTable v) → Nat := fun y => y.1
  have hkeysNew : zs.map key = xs.map (·.2) := (forall2_map_eq (·.2) key (fun _ _ h => h.1.symm) hq).symm
  have hkeysOld : (ys0.map key).Perm (ps0.map (·.id)) := by
    refine List.Perm.trans ?_ (hlist.map _)
    simp only [pendingList, List.map_map]
    have : ((·.id) ∘ fun y : (Ty.dsl .fresh []).den (layoutTable v) × (pendingEntry T).den (layoutTable v) =>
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
  let tbl' : PendingVal v := ⟨zs', by
    refine List.Pairwise.imp ?_ (List.pairwise_map.1 hkeys)
    intro a b hab
    have h1 : ¬ (a.1 : Nat) = b.1 := hab
    refine ⟨?_, ?_⟩
    · change (@BEq.beq Nat _ a.1 b.1) = false
      exact beq_false_of_ne h1
    · change (@BEq.beq Nat _ b.1 a.1) = false
      exact beq_false_of_ne (Ne.symm h1)⟩
  refine ⟨tbl', (table_mk (x := tbl') h1 hS' (by rw [hl', ← hl]) hw' (List.Perm.refl _) hh' :), ?_⟩
  simp only [pendingList]
  refine (hperm.map _).trans ?_
  rw [List.map_append]
  refine (List.perm_append_comm).trans (List.Perm.append ((hp0.map _).trans hlist) ?_)
  exact (hzp.map _).symm

end

section
variable {L : Layout} {M : SolverModel}

theorem pending_exact {v : ServiceV T} {lf : LayoutFacts v}
    {pending : Term (L.sort (pendingTable T))} {ps0 : List (Step.Pending T v.event)} (hpend : PendingRel L lf (pending.denote M) ps0)
    {reqs : List (Requester T × RequestV T v.event)} {news : List (PendingSlot L T)} {sv : List (Bool × List Val)}
    {zs : List ((Ty.dsl .fresh []).den (layoutTable v) × (pendingEntry T).den (layoutTable v))} (hS : SlotsDen M (news.map PendingSlot.slot) sv)
    (hw : ∀ p ∈ sv, p.2.length = 2) (hh : Holds2 (ETab (T := layoutTable v) L (.dsl .fresh []) (pendingEntry T)) zs sv)
    {xs : List ((Requester T × RequestV T v.event) × Nat)} {n0 : Nat} (hxs : xs.Perm (reqs.zipIdx n0))
    {ds : List (String × (ExternalDeclaredV T))} (hq : Forall2 (WritesEntry lf ds) xs zs)
    {pT : Term (L.sort (pendingTable T))} {c : Term .bool} (henc : encodePending L v pending news = .ok (pT, c)) :
    Holds M c ↔ ps0.length + reqs.length ≤ L.count (pendingTable T) := by
  obtain ⟨⟨d, n, dt⟩, h1, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  obtain ⟨tbl, htbl, hlist⟩ := hpend
  obtain ⟨d', n', dt', sv0, hc0, hl, hv, hw0, ys0, hp0, hh0⟩ := (RelWith_table L).1 htbl
  obtain ⟨rfl, rfl, rfl⟩ := Layout.coll?_det (collD_coll h1) hc0
  obtain rfl := collD_dtOf h1
  have hT := slotsOf_den _ dt [L.sort (.dsl .fresh []), L.sort (pendingEntry T)] pending sv0 hv hw0
  rw [hl] at hT
  rw [moveAll_exact _ dt hS hw hT hw0, ← holds2_length hh, ← holds2_length hh0, ← forall2_length hq, hxs.length_eq,
    List.length_zipIdx, hp0.length_eq, hl, ← hlist.length_eq, pendingList, List.length_map]
  have hc : L.count (pendingTable T) = n := by simp [Layout.count, (collD_ok h1).1]
  rw [hc]
  omega

end

section
variable (L : Layout) {e : Ty}

def belowT {L : Layout} (S : List (PendingSlot L T)) (n : Term .int) : Term .bool :=
  allT (S.map fun s => .or (.not s.flag) (.lt s.id n))

def pendingBelowT (v : ServiceV T) (pending : Term (L.sort (pendingTable T))) (nextId : Term .int) : Except EncodeGap (Term .bool) := do
  let (_, n, dt) ← collD L (layoutTable v) (pendingTable T) [.dsl .fresh [], pendingEntry T]
  pure (belowT (pendingSlotsOf L T (L.dtOf (pendingTable T)) dt n pending) nextId)

/-- `pendingBelowT` with the service's layout table `lt` built once. -/
def pendingBelowTIn (lt : List TypeDecl) (pending : Term (L.sort (pendingTable T))) (nextId : Term .int) :
    Except EncodeGap (Term .bool) := do
  let (_, n, dt) ← collD L lt (pendingTable T) [.dsl .fresh [], pendingEntry T]
  pure (belowT (pendingSlotsOf L T (L.dtOf (pendingTable T)) dt n pending) nextId)

theorem pendingBelowTIn_eq {v : ServiceV T} {lt : List TypeDecl} (h : lt = layoutTable v) (pending : Term (L.sort (pendingTable T)))
    (nextId : Term .int) : pendingBelowTIn L lt pending nextId = pendingBelowT L v pending nextId := by
  subst h; rfl

end

section
variable {L : Layout} {M : SolverModel}

theorem belowT_iff {T' : List TypeDecl} {w : Ty} {n : Term .int} {n0 : Nat} (hn : n.denote M = .int (n0 : Int)) :
    {S : List (PendingSlot L T)} → {sv : List (Bool × List Val)} → {ys : List ((Ty.dsl .fresh []).den T' × w.den T')} →
    SlotsDen M (S.map PendingSlot.slot) sv → Holds2 (ETab (T := T') L (.dsl .fresh []) w) ys sv →
    (Holds M (belowT S n) ↔ ∀ y ∈ ys, (show Nat from y.1) < n0)
  | [], [], ys, _, hy => by
    cases ys with
    | nil => simp [belowT, allT, Holds, Term.denote, Val.toBool]
    | cons _ _ => exact hy.elim
  | ⟨f, a, b'⟩ :: S, (b, vs) :: sv, ys, ⟨hf, hx, hS⟩, hy => by
    change f.denote M = .bool b at hf
    change [a.denote M, b'.denote M] = vs at hx
    have hcons : Holds M (belowT (⟨f, a, b'⟩ :: S) n) ↔
        Holds M (.or (.not f) (.lt a n)) ∧ Holds M (belowT S n) := by
      simp only [belowT, List.map_cons]
      exact holds_and _ _
    rw [hcons]
    cases b with
    | false =>
      rw [belowT_iff hn hS (by simpa [Holds2, occupied] using hy)]
      simp [Holds, Term.denote, hf, Val.toBool]
    | true =>
      match ys, hy with
      | y :: ys, ⟨⟨zk, zv, hvs, hk, _⟩, hy⟩ =>
        rw [belowT_iff hn hS hy]
        have ha : a.denote M = zk := by
          have := hx.trans hvs; simp only [List.cons.injEq] at this; exact this.1
        have hk : zk = .int (Int.ofNat y.1) := (RelWith_dsl L).1 hk
        simp only [Holds, Term.denote, hf, ha, hk, hn, Val.toBool, Val.toInt, List.mem_cons, forall_eq_or_imp]
        simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
        exact and_congr_left' Int.ofNat_lt

theorem pendingBelow_iff {v : ServiceV T} {lf : LayoutFacts v}
    {pending : Term (L.sort (pendingTable T))} {nextId : Term .int} {ps0 : List (Step.Pending T v.event)} (hpend : PendingRel L lf (pending.denote M) ps0)
    {n0 : Nat} (hn : nextId.denote M = .int (n0 : Int)) {t : Term .bool} (henc : pendingBelowT L v pending nextId = .ok t) :
    Holds M t ↔ ∀ p ∈ ps0, p.id < n0 := by
  obtain ⟨⟨d, n, dt⟩, h1, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  obtain ⟨tbl, htbl, hlist⟩ := hpend
  obtain ⟨d', n', dt', sv0, hc0, hl, hv, hw0, ys0, hp0, hh0⟩ := (RelWith_table L).1 htbl
  obtain ⟨rfl, rfl, rfl⟩ := Layout.coll?_det (collD_coll h1) hc0
  obtain rfl := collD_dtOf h1
  have hT := slotsOf_den _ dt [L.sort (.dsl .fresh []), L.sort (pendingEntry T)] pending sv0 hv hw0
  rw [hl] at hT; erw [← pendingSlotsOf_slot] at hT
  rw [belowT_iff hn hT hh0]
  simp only [← hlist.mem_iff, pendingList, List.mem_map]
  constructor
  · rintro h _ ⟨y, hy, rfl⟩
    exact lt_of_eq_of_lt (pendingOf_id _ _ _) (h y (hp0.mem_iff.2 hy))
  · intro h y hy
    exact lt_of_eq_of_lt (pendingOf_id lf.shapes y.1 _).symm (h _ ⟨y, hp0.mem_iff.1 hy, rfl⟩)

end

end Tazuna.Smt
