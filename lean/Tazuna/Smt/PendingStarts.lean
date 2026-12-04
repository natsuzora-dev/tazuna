import Tazuna.Smt.StepEnv
import Tazuna.Smt.Own
import Tazuna.Smt.EncodeExact
import Tazuna.Semantics.Start

/-! Writing the requests a step starts into the pending table. The step writes each effect at the next wire id, in
its order (machines in name order, instances in key order, each instance's effects in list order), and sends it as an
out line. A list of effects takes ids as a running count over its slots (`requestSlots`), a reaction's from where the
reactions before it end, a machine's start slot's from its rank among the machine's start slots (`rankBase`); each
request's entry (`entryT`) moves into the pending table's free slots (`moveAll`). Pending ids are distinct and below
the next id in every state (`State.pending_nodup`, `State.pending_lt`), so the new ids collide with none. -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {T : List TypeDecl} {v : ServiceV}

/-- The effects the machines start on an event. -/
abbrev startedBy (T : List TypeDecl) (s : State v) (records : v.records.den0) (ev : v.event.den0) :
    List (Requester × EffectV v.event) :=
  s.machines.toSigma.flatMap fun sm => (Step.machineStep T records s.now ev sm.1 sm.2).2

end

/-- A slot of the pending table at the pending shapes `shs`: whether it holds a request, the request's wire id and its
entry. -/
structure PendingSlot (L : Layout) {e : Ty} (shs : List (PendingShape e)) where
  flag : TTerm .bool
  id : TTerm .int
  entry : TTerm (L.sort (pendingEntry shs))

/-- A pending slot as a slot of its id and entry. -/
def PendingSlot.slot {L : Layout} {e : Ty} {shs : List (PendingShape e)} (s : PendingSlot L shs) :
    Slot [L.sort (.dsl .fresh []), L.sort (pendingEntry shs)] := (s.flag, s.id, s.entry, ())

/-- The pending slots with each flag and-ed with `f`. -/
def gatePending {L : Layout} {e : Ty} {shs : List (PendingShape e)} (f : TTerm .bool) (S : List (PendingSlot L shs)) :
    List (PendingSlot L shs) :=
  S.map fun s => { s with flag := TTerm.share (.and f s.flag) }

/-- The `i`-th slot of the pending table `s`, as `slotsOf` reads it. -/
def pendingSlotAt (L : Layout) {e : Ty} (shs : List (PendingShape e)) (d dt i : Nat) (s : TTerm (.dt d)) :
    PendingSlot L shs :=
  let x : TTerm (.dt dt) := .sel d 0 i s.share
  ⟨.sel dt 0 0 x, .sel dt 0 1 x, .sel dt 0 2 x⟩

/-- The `n` slots of the pending table `s`. -/
def pendingSlotsOf (L : Layout) {e : Ty} (shs : List (PendingShape e)) (d dt n : Nat) (s : TTerm (.dt d)) :
    List (PendingSlot L shs) :=
  (List.range n).map fun i => pendingSlotAt L shs d dt i s

theorem pendingSlotsOf_slot (L : Layout) {e : Ty} (shs : List (PendingShape e)) (d dt n : Nat) (s : TTerm (.dt d)) :
    (pendingSlotsOf L shs d dt n s).map PendingSlot.slot =
      slotsOf d dt n [L.sort (.dsl .fresh []), L.sort (pendingEntry shs)] s := by
  simp only [pendingSlotsOf, slotsOf, List.map_map]
  exact List.map_congr_left fun i _ => by simp [pendingSlotAt, PendingSlot.slot, SlotItems.sels]

theorem pendingSlot_at (L : Layout) {e : Ty} (shs : List (PendingShape e)) {d dt n i : Nat} (hi : i < n)
    (s : TTerm (.dt d)) :
    (slotsOf d dt n [L.sort (.dsl .fresh []), L.sort (pendingEntry shs)] s)[i]? = some (pendingSlotAt L shs d dt i s).slot := by
  rw [← pendingSlotsOf_slot, List.getElem?_map]; simp [pendingSlotsOf, hi]

section
variable (L : Layout) (T : List TypeDecl) {r e : Ty}

/-- The pending table slot of a request with the wire id `id`, the effect `eff` and the requester's key tuple items
`keyT`. Both items are shared, as moving the slot into the table copies them into every slot. -/
def pendingSlot (shs : List (PendingShape e)) (dE dP dk : Nat) (hE : L.dtOf (.dsl .effect [e]) = dE)
    (hP : L.dtOf (pendingEntry shs) = dP) (dflt : TTerm (L.sort (pendingEntry shs))) (js : List (Option Nat))
    (keyT : List (Σ s, TTerm s)) (f : TTerm .bool) (id : TTerm .int) (eff : TTerm (L.sort (.dsl .effect [e]))) :
    PendingSlot L shs :=
  ⟨f, TTerm.share id, (TTerm.share (entryT L dE dP dk (dflt.cast (by subst hP; rfl)) keyT
    ((TTerm.share eff).cast (by subst hE; rfl)) 0 ((L.effectsOf e).zip js))).cast (by subst hP; rfl)⟩

/-- An effect list's slots as pending table slots of the requester with the key tuple items `keyT`, each occupied slot at
the id `n` plus the occupied slots before it, and the id after them. -/
def requestSlots (shs : List (PendingShape e)) (dE dP dk : Nat) (hE : L.dtOf (.dsl .effect [e]) = dE)
    (hP : L.dtOf (pendingEntry shs) = dP) (dflt : TTerm (L.sort (pendingEntry shs))) (js : List (Option Nat))
    (keyT : List (Σ s, TTerm s)) : List (Slot [L.sort (.dsl .effect [e])]) → TTerm .int → List (PendingSlot L shs) × TTerm .int
  | [], n => ([], n)
  | (f, x, ()) :: S, n =>
    let rest := requestSlots shs dE dP dk hE hP dflt js keyT S (TTerm.share (.add n (.ite f (.int 1) (.int 0))))
    (pendingSlot L shs dE dP dk hE hP dflt js keyT f n x :: rest.1, rest.2)

/-- A start slot's effect slots split into the requests' and the own effects' (`splitItems`). -/
abbrev startSplit {m : MachineV r e} (me : MachineEnv L m)
    (s : StartSlot L m) : List (Slot [L.sort (.dsl .effect [e])]) × List (Slot [L.sort (.dsl .effect [e])]) :=
  splitItems L e (L.effectsOf e).length (L.ownsOf e).length (L.ownsOf e).isEmpty
    (startItems me.effects.dt me.effects.n s)

/-- A machine's start slots' pending slots and own slots: each start slot's list of requests from the id `nb` gives
it, and its list of own effects from the place `qb` gives it. -/
def startParts {shs : List (PendingShape e)} (senv : StepEnv L shs) {m : MachineV r e} (me : MachineEnv L m)
    (js : List (Option Nat)) (nb qb : StartSlot L m → TTerm .int) (st : List (StartSlot L m)) : List (PendingSlot L shs) × List (OwnSlot L e) :=
  (st.flatMap fun s => (requestSlots L shs senv.dE senv.dP me.keyTuple.d (Layout.dtOf_eq senv.hE) (Layout.dtOf_eq senv.hPE) senv.pdflt js
    [⟨_, TTerm.share s.key⟩] (startSplit L me s).1 (nb s)).1,
    st.flatMap fun s => (ownSlots (startSplit L me s).2 (qb s)).1)

/-- How many requests a machine's start slots start. -/
def reqCount {m : MachineV r e} (me : MachineEnv L m)
    (st : List (StartSlot L m)) : TTerm .int :=
  sumT (st.map fun s => TTerm.share (sizeT (startSplit L me s).1))

/-- How many own commands and queries a machine's start slots start: none counted where the layout has no own kinds. -/
def ownCount {m : MachineV r e} (me : MachineEnv L m)
    (st : List (StartSlot L m)) : TTerm .int :=
  if (L.ownsOf e).isEmpty then .int 0 else sumT (st.map fun s => TTerm.share (sizeT (startSplit L me s).2))

/-- The pending slots of the requests the machines' start slots start, each machine's wire ids after the ones of the
machines before it and each start slot's after those of its machine's start slots with a smaller key, the next wire
id after them all, the own slots of the own commands and queries they start, numbered alike from the queue place
`q`, and the place after them. -/
def encodeStarts (shs : List (PendingShape e)) (ds : List (String × ExternalDeclaredV)) (senv : StepEnv L shs) :
    (ms : List (MachineV r e)) → PerMachine (MachineEnv L) ms → PerMachine (fun m => List (StartSlot L m)) ms → (n q : TTerm .int) →
    Except EncodeGap (List (PendingSlot L shs) × TTerm .int × List (OwnSlot L e) × TTerm .int)
  | [], .nil, .nil, n, q => pure ([], n, [], q)
  | m :: ms, .cons me mes, .cons st sts, n, q => do
    let js ← shapeIdxs shs ds ⟨[m.key], .machine m.name m.key⟩ (L.effectsOf e)
    let ord ← need (lacks m.key) (ordOf? L T m.key)
    let cR := st.map fun s => (s, TTerm.share (sizeT (startSplit L me s).1))
    let cO := st.map fun s => (s, TTerm.share (sizeT (startSplit L me s).2))
    let SO := startParts L senv me js (rankBase ord n cR) (rankBase ord q cO) st
    let q' := if (L.ownsOf e).isEmpty then q else TTerm.add q (ownCount L me st)
    let (rest, n', orest, q'') ← encodeStarts shs ds senv ms mes sts (.add n (reqCount L me st)) q'
    pure (SO.1 ++ rest, n', SO.2 ++ orest, q'')

/-- The pending table with the new entries moved into its free slots, and the condition that they fit. -/
def encodePending (shs : List (PendingShape e)) (pending : TTerm (L.sort (pendingTable shs))) (news : List (PendingSlot L shs)) :
    Except EncodeGap (TTerm (L.sort (pendingTable shs)) × TTerm .bool) := do
  let (d, n, dt) ← collD L (pendingTable shs) [.dsl .fresh [], pendingEntry shs]
  let (S, c) := moveAll d dt (slotsOf (L.dtOf (pendingTable shs)) dt n [L.sort (.dsl .fresh []), L.sort (pendingEntry shs)] pending) (news.map PendingSlot.slot)
  pure (slotsTerm (L.dtOf (pendingTable shs)) dt S, c)

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {r e : Ty}

/-- An entry of the pending table with its wire id is the request the step writes for an effect. -/
def WritesEntry (shs : List (PendingShape e)) (ds : List (String × ExternalDeclaredV)) (x : (Requester × EffectV e) × Nat)
    (y : (Ty.dsl .fresh []).den × (pendingEntry shs).den) : Prop :=
  y.1 = x.2 ∧ Step.Writes ds x (pendingOf shs y.1 y.2)

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {r e : Ty}

theorem holds2_append {α : Type} {E : α → List Val → Prop} {ys zs : List α} {sv tv : List (Bool × List Val)}
    (h1 : Holds2 E ys sv) (h2 : Holds2 E zs tv) : Holds2 E (ys ++ zs) (sv ++ tv) := by
  unfold Holds2 at *
  rw [occupied_append]
  exact forall2_append h1 h2

/-- The pending slots hold, where flagged, the entries of the requests written for the effects of `xs`, each at its
wire id, in some order. -/
def NewsAt (M : Model) (L : Layout) (shs : List (PendingShape e)) (ds : List (String × ExternalDeclaredV))
    (news : List (PendingSlot L shs)) (xs : List ((Requester × EffectV e) × Nat)) : Prop :=
  ∃ sv zs, SlotsDen M (news.map PendingSlot.slot) sv ∧ (∀ p ∈ sv, p.2.length = 2) ∧ Holds2 (ETab L (.dsl .fresh []) (pendingEntry shs)) zs sv ∧
    ∃ ys, ys.Perm xs ∧ Forall2 (WritesEntry shs ds) ys zs

/-- The pending slots hold, where flagged, the entries of the requests written for `effs` at ids from `n0`. -/
abbrev NewsRel (M : Model) (L : Layout) (shs : List (PendingShape e)) (ds : List (String × ExternalDeclaredV))
    (news : List (PendingSlot L shs)) (effs : List (Requester × EffectV e)) (n0 : Nat) : Prop :=
  NewsAt M L shs ds news (effs.zipIdx n0)

theorem newsAt_append {shs : List (PendingShape e)} {ds : List (String × ExternalDeclaredV)} {S S' : List (PendingSlot L shs)}
    {xs xs' : List ((Requester × EffectV e) × Nat)} (h : NewsAt M L shs ds S xs) (h' : NewsAt M L shs ds S' xs') :
    NewsAt M L shs ds (S ++ S') (xs ++ xs') := by
  obtain ⟨sv, zs, hS, hw, hh, ys, hp, hq⟩ := h
  obtain ⟨sv', zs', hS', hw', hh', ys', hp', hq'⟩ := h'
  refine ⟨sv ++ sv', zs ++ zs', by rw [List.map_append]; exact slotsDen_append hS hS', ?_, holds2_append hh hh',
    ys ++ ys', hp.append hp', forall2_append hq hq'⟩
  intro p hp; rcases List.mem_append.1 hp with hp | hp
  · exact hw p hp
  · exact hw' p hp

theorem newsAt_perm {shs : List (PendingShape e)} {ds : List (String × ExternalDeclaredV)} {S : List (PendingSlot L shs)}
    {xs xs' : List ((Requester × EffectV e) × Nat)} (h : NewsAt M L shs ds S xs) (hp : xs.Perm xs') :
    NewsAt M L shs ds S xs' := by
  obtain ⟨sv, zs, hS, hw, hh, ys, hy, hq⟩ := h
  exact ⟨sv, zs, hS, hw, hh, ys, hy.trans hp, hq⟩

theorem newsRel_append {shs : List (PendingShape e)} {ds : List (String × ExternalDeclaredV)} {S S' : List (PendingSlot L shs)}
    {effs effs' : List (Requester × EffectV e)} {n0 : Nat} (h : NewsRel M L shs ds S effs n0)
    (h' : NewsRel M L shs ds S' effs' (n0 + effs.length)) : NewsRel M L shs ds (S ++ S') (effs ++ effs') n0 := by
  unfold NewsRel; rw [List.zipIdx_append]; exact newsAt_append h h'

/-- `step_encode` for an effect list's slots: the pending slots hold, where occupied, the requests for its effects, sent by
`snd`, in list order at the ids from `n0`, and the id term after them denotes the id after them. Where some effect is
sent, `snd` is the requester of `sd` at a key the key tuple items code. -/
theorem requestSlots_rel {P : List AnySite} (hP : SitesUnique P) {ks : List Ty} (sd : RequesterShape ks) (snd : Requester)
    {shs : List (PendingShape e)} (hshs : ∀ sh ∈ shs, sh.InSites P) {ds : List (String × ExternalDeclaredV)}
    {js : List (Option Nat)} (hjs : shapeIdxs shs ds ⟨ks, sd⟩ (L.effectsOf e) = .ok js)
    {dE nE dP nP dk : Nat} (hE : L.find? (.dsl .effect [e]) = some (dE, nE))
    (hPE : L.find? (pendingEntry shs) = some (dP, nP)) (dflt : TTerm (L.sort (pendingEntry shs))) (keyT : List (Σ s, TTerm s)) :
    (S : List (Slot [L.sort (.dsl .effect [e])])) → (sv : List (Bool × List Val)) → (effs : List (EffectV e)) →
    SlotsDen M S sv → Holds2 (EBag L (.dsl .effect [e])) effs sv → (∀ x ∈ effs, x.Reach P) →
    (∀ x ∈ effs, ShapedFrom shs ds snd x) → (∀ x ∈ effs, x.isRequest = true) →
    (effs ≠ [] → ∃ kv, sd.requester kv = snd ∧ RelD L (.tuple ks) kv (.ctor dk 0 (Term.denotes M (keyT.map (·.2.raw))))) →
    {n : TTerm .int} → {n0 : Nat} →
    n.raw.denote M = .int n0 →
    (requestSlots L shs dE dP dk (Layout.dtOf_eq hE) (Layout.dtOf_eq hPE) dflt js keyT S n).2.raw.denote M = .int ((n0 + effs.length : Nat) : Int) ∧
      NewsRel M L shs ds (requestSlots L shs dE dP dk (Layout.dtOf_eq hE) (Layout.dtOf_eq hPE) dflt js keyT S n).1 (effs.map (snd, ·)) n0
  | [], [], effs, _, hh, _, _, _, _, n, n0, hn => by
    cases effs with
    | nil => exact ⟨by simpa [requestSlots] using hn, [], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩
    | cons _ _ => exact hh.elim
  | (f, t, ()) :: S, (b, vs) :: sv, effs, ⟨hf, hx, hS⟩, hh, hr, hat, hrq, hK, n, n0, hn => by
    have hl : (Term.denotes M (pendingSlot L shs dE dP dk (Layout.dtOf_eq hE) (Layout.dtOf_eq hPE) dflt js keyT f n t).slot.2.raws).length = 2 := by
      simp [pendingSlot, PendingSlot.slot, Term.denotes, SlotItems.raws]
    cases b with
    | false =>
      have hn' : (TTerm.share (.add n (.ite f (.int 1) (.int 0)))).raw.denote M = .int n0 := by
        simp [Term.denote_share, Term.denote, hn, hf, Val.toInt, Val.toBool]
      obtain ⟨h1, sv', zs, hS', hw, hh', xs', hp, hq⟩ :=
        requestSlots_rel hP sd snd hshs hjs hE hPE dflt keyT S sv effs hS (by simpa [Holds2, occupied] using hh) hr hat hrq
          hK hn'
      refine ⟨h1, (false, _) :: sv', zs, ⟨hf, rfl, hS'⟩, ?_, by simpa [Holds2, occupied] using hh', xs', hp, hq⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hl, hw⟩
    | true =>
      match effs, hh with
      | x :: effs, ⟨⟨z, hz, hxz⟩, hh⟩ =>
        have hn' : (TTerm.share (.add n (.ite f (.int 1) (.int 0)))).raw.denote M = .int ((n0 + 1 : Nat) : Int) := by
          simp [Term.denote_share, Term.denote, hn, hf, Val.toInt, Val.toBool]
        obtain ⟨h1, sv', zs, hS', hw, hh', xs', hp, hq⟩ :=
          requestSlots_rel hP sd snd hshs hjs hE hPE dflt keyT S sv effs hS hh (fun y hy => hr y (by simp [hy]))
            (fun y hy => hat y (by simp [hy])) (fun y hy => hrq y (by simp [hy])) (fun _ => hK (by simp)) hn'
        rw [hz] at hx
        have ht : t.raw.denote M = z := by simpa [Term.denotes] using hx
        obtain ⟨kv, rfl, hkv⟩ := hK (by simp)
        obtain ⟨req, o, rfl, ho, y, hyrel, hpend⟩ := entry_rel (M := M) hP sd hshs hjs hE hPE kv hkv
          (hr x (by simp)) (hat x (by simp)) (hrq x (by simp)) (effT := (TTerm.share t).cast (by rw [← Layout.dtOf_eq hE]))
          (by rw [TTerm.cast, TTerm.share, Term.denote_share, ht]; exact hxz) n0 (dflt.cast (by rw [← Layout.dtOf_eq hPE]; rfl))
        refine ⟨by show (requestSlots L shs dE dP dk (Layout.dtOf_eq hE) (Layout.dtOf_eq hPE) dflt js keyT S _).2.raw.denote M = _; rw [h1]; simp; omega, (true, _) :: sv',
          ((n0 : Nat), y) :: zs, ⟨hf, rfl, hS'⟩, ?_, ⟨⟨_, _, rfl, by simp only [pendingSlot, TTerm.share, Term.denote_share]; exact hn, ?_⟩, hh'⟩,
          ((sd.requester kv, .request req), n0) :: xs', ?_, ⟨⟨rfl, req, o, rfl, ho, hpend⟩, hq⟩⟩
        · simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨hl, hw⟩
        · simp only [pendingSlot, TTerm.cast, TTerm.share, Term.denote_share]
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

/-- An effect list's slots that are all free write no request. -/
theorem requestSlots_free {shs : List (PendingShape e)} {ds : List (String × ExternalDeclaredV)} (dE dP dk : Nat)
    (hE : L.dtOf (.dsl .effect [e]) = dE) (hP : L.dtOf (pendingEntry shs) = dP) (dflt : TTerm (L.sort (pendingEntry shs)))
    (js : List (Option Nat)) (keyT : List (Σ s, TTerm s)) :
    (S : List (Slot [L.sort (.dsl .effect [e])])) → (sv : List (Bool × List Val)) → SlotsDen M S sv →
    (∀ p ∈ sv, p.1 = false) → (n : TTerm .int) → NewsAt M L shs ds (requestSlots L shs dE dP dk hE hP dflt js keyT S n).1 []
  | [], [], _, _, _ => ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩
  | (f, t, ()) :: S, (b, vs) :: sv, ⟨hf, _, hS⟩, hfree, n => by
    obtain rfl : b = false := hfree _ List.mem_cons_self
    obtain ⟨sv', zs, hS', hw, hh, ys, hp, hq⟩ :=
      requestSlots_free dE dP dk hE hP dflt js keyT S sv hS (fun p hp => hfree p (List.mem_cons_of_mem _ hp))
        (TTerm.share (.add n (.ite f (.int 1) (.int 0))))
    refine ⟨(false, _) :: sv', zs, ⟨hf, rfl, hS'⟩, ?_, by simpa [Holds2, occupied] using hh, ys, hp, hq⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by simp [pendingSlot, Term.denotes, SlotItems.raws], hw⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

/-- An effect list's slots that are all free queue no own effect. -/
theorem ownSlots_free : (S : List (Slot [L.sort (.dsl .effect [e])])) → (sv : List (Bool × List Val)) → SlotsDen M S sv →
    (∀ p ∈ sv, p.1 = false) → (q : TTerm .int) → OwnAt (e := e) M L (ownSlots S q).1 []
  | [], [], _, _, _ => ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], by simp⟩
  | (f, t, ()) :: S, (b, vs) :: sv, ⟨hf, _, hS⟩, hfree, q => by
    obtain rfl : b = false := hfree _ List.mem_cons_self
    obtain ⟨sv', zs, hS', hw, hh, hp⟩ :=
      ownSlots_free S sv hS (fun p hp => hfree p (List.mem_cons_of_mem _ hp)) (TTerm.share (.add q (.ite f (.int 1) (.int 0))))
    refine ⟨(false, _) :: sv', zs, ⟨hf, rfl, hS'⟩, ?_, by simpa [Holds2, occupied] using hh, hp⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨rfl, hw⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

/-- The halves of an effect list's split slots hold its requests and its own effects, in order. -/
theorem split_view {dE nE : Nat} (hE : L.find? (.dsl .effect [e]) = some (dE, nE))
    {LS : List (Slot [L.sort (.dsl .effect [e])])}
    {sv : List (Bool × List Val)} {effs : List (EffectV e)} (hS : SlotsDen M LS sv)
    (hh : Holds2 (EBag L (.dsl .effect [e])) effs sv) :
    let SP := splitItems L e (L.effectsOf e).length (L.ownsOf e).length (L.ownsOf e).isEmpty LS
    ∃ sv1 sv2, SlotsDen M SP.1 sv1 ∧ Holds2 (EBag L (.dsl .effect [e])) (effs.filter (·.isRequest) : List (EffectV e)) sv1 ∧
      SlotsDen M SP.2 sv2 ∧ Holds2 (EBag L (.dsl .effect [e])) (effs.filter (!·.isRequest) : List (EffectV e)) sv2 := by
  intro SP
  by_cases ho : (L.ownsOf e).isEmpty
  · have hall : ∀ x ∈ effs, x.isRequest = true := by
      intro x hx
      obtain ⟨vs, -, z, -, hz⟩ := forall2_mem_left hh _ hx
      exact request_of_rel (List.isEmpty_iff.1 ho) hz
    have h1 : effs.filter (·.isRequest) = effs := List.filter_eq_self.2 hall
    have h2 : effs.filter (!·.isRequest) = [] := List.filter_eq_nil_iff.2 fun x hx => by simp [hall x hx]
    simp only [SP, splitItems, ho, ↓reduceIte]
    exact ⟨sv, [], hS, (congrArg (fun l : List (EffectV e) => Holds2 (EBag L (.dsl .effect [e])) l sv) h1).mpr hh,
      trivial, (congrArg (fun l : List (EffectV e) => Holds2 (EBag L (.dsl .effect [e])) l []) h2).mpr trivial⟩
  · simp only [SP, splitItems, ho, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨sv1, hS1, hh1⟩ := gateOwn_rel (M := M) hE false LS sv effs hS hh
    obtain ⟨sv2, hS2, hh2⟩ := gateOwn_rel (M := M) hE true LS sv effs hS hh
    have e1 : (effs.filter fun x => false == !x.isRequest) = effs.filter (·.isRequest) := by
      congr 1; funext x; cases x.isRequest <;> rfl
    have e2 : (effs.filter fun x => true == !x.isRequest) = effs.filter (!·.isRequest) := by
      congr 1; funext x; cases x.isRequest <;> rfl
    exact ⟨sv1, sv2, hS1, (congrArg (fun l : List (EffectV e) => Holds2 (EBag L (.dsl .effect [e])) l sv1) e1).mp hh1,
      hS2, (congrArg (fun l : List (EffectV e) => Holds2 (EBag L (.dsl .effect [e])) l sv2) e2).mp hh2⟩

/-- `step_encode` for one effect list's slots, sent by `snd`: the pending slots hold, where occupied, the requests among its
effects in list order at the ids from `n0`, and the own slots the own commands and queries at the places from `q0`;
each term after them denotes the id or place after them. -/
theorem list_parts {P : List AnySite} (hP : SitesUnique P) {ks : List Ty} (sd : RequesterShape ks) (snd : Requester)
    {shs : List (PendingShape e)} (hshs : ∀ sh ∈ shs, sh.InSites P) {ds : List (String × ExternalDeclaredV)}
    {js : List (Option Nat)} (hjs : shapeIdxs shs ds ⟨ks, sd⟩ (L.effectsOf e) = .ok js)
    {dE nE dP nP dk : Nat} (hE : L.find? (.dsl .effect [e]) = some (dE, nE))
    (hPE : L.find? (pendingEntry shs) = some (dP, nP)) (dflt : TTerm (L.sort (pendingEntry shs))) (keyT : List (Σ s, TTerm s))
    {LS : List (Slot [L.sort (.dsl .effect [e])])} {sv : List (Bool × List Val)} {effs : List (EffectV e)}
    (hS : SlotsDen M LS sv)
    (hh : Holds2 (EBag L (.dsl .effect [e])) effs sv) (hr : ∀ x ∈ effs, x.Reach P)
    (hat : ∀ x ∈ effs, ShapedFrom shs ds snd x)
    (hK : effs ≠ [] → ∃ kv, sd.requester kv = snd ∧ RelD L (.tuple ks) kv (.ctor dk 0 (Term.denotes M (keyT.map (·.2.raw)))))
    {n q : TTerm .int} {n0 q0 : Nat} (hn : n.raw.denote M = .int n0) (hq : q.raw.denote M = .int q0) :
    let SP := splitItems L e (L.effectsOf e).length (L.ownsOf e).length (L.ownsOf e).isEmpty LS
    let R := requestSlots L shs dE dP dk (Layout.dtOf_eq hE) (Layout.dtOf_eq hPE) dflt js keyT SP.1 n
    let O := ownSlots SP.2 q
    let effs' := effs.map (snd, ·)
    R.2.raw.denote M = .int ((n0 + (Step.reqsOf effs').length : Nat) : Int) ∧ NewsRel M L shs ds R.1 (Step.reqsOf effs') n0 ∧
      O.2.raw.denote M = .int ((q0 + (Step.queuedOf effs').length : Nat) : Int) ∧ OwnRel M L O.1 (Step.queuedOf effs') q0 := by
  intro SP R O effs'
  have hreq : Step.reqsOf effs' = (effs.filter (·.isRequest)).map (snd, ·) := by
    simp only [Step.reqsOf, effs', List.filter_map]; rfl
  have hqd : (Step.queuedOf effs').map EffectV.own = effs.filter (!·.isRequest) := by
    rw [Step.queuedOf_effect]
    simp only [effs', List.filter_map, List.map_map]
    exact List.map_id'' (fun _ => rfl) _
  obtain ⟨sv1, sv2, hS1, hh1, hS2, hh2⟩ := split_view hE hS hh
  rw [hreq]
  obtain ⟨r1, r2⟩ := requestSlots_rel hP sd snd hshs hjs hE hPE dflt keyT _ sv1 _ hS1 hh1
    (fun x hx => hr x (List.mem_filter.1 hx).1) (fun x hx => hat x (List.mem_filter.1 hx).1)
    (fun x hx => (List.mem_filter.1 hx).2) (fun h => hK fun he => h (by simp [he])) hn
  obtain ⟨o1, o2⟩ := ownSlots_rel _ sv2 _ hS2
    ((congrArg (fun l : List (EffectV e) => Holds2 (EBag L (.dsl .effect [e])) l sv2) hqd).mpr hh2) hq
  exact ⟨by simpa using r1, r2, o1, o2⟩

/-- A start slot's counts of requests and own effects: none where it is not flagged, else those of the item it holds. -/
theorem start_counts {shs : List (PendingShape e)} (senv : StepEnv L shs) (m : MachineV r e) (me : MachineEnv L m)
    {α : Type}
    (κ : α → m.key.den0) (F : α → List (EffectV e)) (w : StartSlot L m) :
    CountOk M L m κ F (fun a => (Step.reqsOf (sentList m κ F a)).length) w (TTerm.share (sizeT (startSplit L me w).1)) ∧
      CountOk M L m κ F (fun a => (Step.queuedOf (sentList m κ F a)).length) w
        (TTerm.share (sizeT (startSplit L me w).2)) := by
  have hsz : ∀ {b : Bool} (hf : w.flag.raw.denote M = .bool b) {xs : List (EffectV e)},
      (b = true → RelV L (.list (.dsl .effect [e])) xs (w.effects.raw.denote M)) →
      (Term.share .int (sizeT (startSplit L me w).1).raw).denote M = .int ((if b then xs else []).filter (·.isRequest)).length ∧
      (Term.share .int (sizeT (startSplit L me w).2).raw).denote M = .int ((if b then xs else []).filter (!·.isRequest)).length :=
    fun hf _ hx => by
      obtain ⟨sv, hS, hh⟩ := startItems_view me.effects.h w hf hx
      obtain ⟨sv1, sv2, hS1, hh1, hS2, hh2⟩ := split_view senv.hE hS hh
      rw [Term.denote_share, Term.denote_share, sizeT_den hS1, sizeT_den hS2, ← holds2_length hh1,
        ← holds2_length hh2]
      exact ⟨rfl, rfl⟩
  have hreq : ∀ a, (Step.reqsOf (sentList m κ F a)).length = ((F a : List (EffectV e)).filter (·.isRequest)).length :=
    fun a => by rw [Step.reqsOf, sentList, List.filter_map, List.length_map]; rfl
  have hqd : ∀ a, (Step.queuedOf (sentList m κ F a)).length = ((F a : List (EffectV e)).filter (!·.isRequest)).length :=
    fun a => by rw [Step.length_queuedOf, sentList, List.filter_map, List.length_map]; rfl
  refine ⟨⟨fun hf => ?_, fun a hf ha => ?_⟩, ⟨fun hf => ?_, fun a hf ha => ?_⟩⟩
  · simpa using (hsz hf (xs := []) fun h => nomatch h).1
  · obtain ⟨zk, z, hz, -, hl⟩ := ha
    simp only [Term.denotes, List.cons.injEq, and_true] at hz
    show _ = Val.int ((Step.reqsOf (sentList m κ F a)).length : Int)
    rw [hreq]; simpa using (hsz hf (xs := F a) fun _ => hz.2 ▸ hl).1
  · simpa using (hsz hf (xs := []) fun h => nomatch h).2
  · obtain ⟨zk, z, hz, -, hl⟩ := ha
    simp only [Term.denotes, List.cons.injEq, and_true] at hz
    show _ = Val.int ((Step.queuedOf (sentList m κ F a)).length : Int)
    rw [hqd]; simpa using (hsz hf (xs := F a) fun _ => hz.2 ▸ hl).2

/-- A machine's start slots hold its effects `effs`: items with distinct keys `κ`, each starting the effects `F`, held
by the flagged slots in some order (`E`), whose effects in key order are `effs`. Where `once` holds, at most one item
starts any effect, as in a clock line's firing. -/
def StartSlots (M : Model) (L : Layout) (T : List TypeDecl) (once : Bool) (m : MachineV r e) (starts : List (StartSlot L m))
    (effs : List (Requester × EffectV e)) : Prop :=
  ∃ (α : Type) (κ : α → m.key.den0) (F : α → List (EffectV e)) (E items : List α)
    (svX : List (Bool × List Val)), SlotsDen M (starts.map StartSlot.slot) svX ∧
    Holds2 (EList (L := L) m κ F) E svX ∧ E.Perm items ∧ items.Pairwise (fun a b => Ty.cmp T m.key (κ a) (κ b) = .lt) ∧
    (once = true → items.Pairwise fun a b => F a = [] ∨ F b = []) ∧ effs = items.flatMap (sentList m κ F)

/-- Each machine's start slots hold its effects. -/
def StartsRel (M : Model) (L : Layout) (T : List TypeDecl) (once : Bool) :
    (ms : List (MachineV r e)) → PerMachine (fun m => List (StartSlot L m)) ms →
    PerMachine (fun _ => List (Requester × EffectV e)) ms → Prop
  | [], .nil, .nil => True
  | m :: ms, .cons st sts, .cons effs effss => StartSlots M L T once m st effs ∧ StartsRel M L T once ms sts effss

/-- The machines' parts of an event step hold the effects each machine's instances start. -/
theorem machines_starts {v : ServiceV} (recs : v.records.den0) (tnow : Int) (ev : v.event.den0) {records : TTerm (L.sort v.records)} {now : TTerm .int} {evT : TTerm (L.sort v.event)}
    (hrec : RelV L v.records (Ty.up _ v.records_data recs) (records.raw.denote M)) (hnow : now.raw.denote M = .int tnow)
    (hevT : RelV L v.event (Ty.up _ v.event_data ev) (evT.raw.denote M)) {hrT : v.records.termCoded = true}
    {heT : v.event.termCoded = true} :
    (ms : List (MachineV v.records v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs : PerMachine (fun m => TTerm (L.sort m.table)) ms) → (sms : Step.Machines ms) → (outs : PerMachine (ReactOut L) ms) →
    {c : TTerm .bool} → MachinesRel M L T ms xs sms → (∀ m ∈ ms, m.key.orderable = true ∧ m.key.ordered T = true) →
    encodeMachines L hrT heT ms mes xs records now evT = .ok (outs, c) → Holds M c →
    ∃ effss, StartsRel M L T false ms (outs.map (·.starts)) effss ∧
      effss.toList.flatten = (sms.toSigma.map fun sm => (Step.machineStep T recs tnow ev sm.1 sm.2).2).flatten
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
    obtain ⟨svX, E, hX, hh, hEp⟩ := machine_starts (T := T) m ho recs tnow ev hrec hnow hevT tbl htbl h1 hc1
    obtain ⟨effss, hst, hfl⟩ :=
      machines_starts recs tnow ev hrec hnow hevT ms mes xs sms as hrest (fun m' hm => hor m' (by simp [hm])) h2 hc2
    refine ⟨.cons (Step.machineStep T recs tnow ev m (instancesIn T m tbl)).2 effss, ⟨⟨m.key.den0, id,
      startedOf m (instancesOf T m tbl) recs tnow ev, E, _, svX, hX, hh, hEp,
      sortBy_dedup_lt (T := T) hko (m.instances.fn (recs, ())), (fun h => by cases h),
      machineStep_effects (T := T) m (Ty.plain_of_orderable _ ho) (instancesIn T m tbl) recs tnow ev⟩, hst⟩, ?_⟩
    simp [hfl]

section
variable {P : List AnySite} (hP : SitesUnique P) {shs : List (PendingShape e)} (hshs : ∀ sh ∈ shs, sh.InSites P)
  {ds : List (String × ExternalDeclaredV)} (senv : StepEnv L shs) (m : MachineV r e) {js : List (Option Nat)}
  (hjs : shapeIdxs shs ds ⟨[m.key], .machine m.name m.key⟩ (L.effectsOf e) = .ok js) (me : MachineEnv L m)
  {α : Type} (κ : α → m.key.den0) (F : α → List (EffectV e))
include hP hshs hjs

/-- `step_encode` for a machine's start slots, each start slot's lists from the id and place `nb` and `qb` give it: the pending
slots hold, where flagged, the requests each item starts in list order from the id `na` gives it, and the own slots
its own commands and queries from the place `qa` gives it. -/
theorem slots_parts (nb qb : StartSlot L m → TTerm .int) (na qa : α → Nat) :
    (ws : List (StartSlot L m)) → (svX : List (Bool × List Val)) → (E : List α) → SlotsDen M (ws.map StartSlot.slot) svX →
    Holds2 (EList (L := L) m κ F) E svX →
    (∀ a ∈ E, ∀ x ∈ F a, x.Reach P ∧ ShapedFrom shs ds (.machine m.name ⟨m.key, κ a⟩) x) →
    (∀ w ∈ ws, ∀ a, w.flag.raw.denote M = .bool true → EList (L := L) m κ F a (Term.denotes M [w.key.raw, w.effects.raw]) →
      (nb w).raw.denote M = .int (na a) ∧ (qb w).raw.denote M = .int (qa a)) →
    NewsAt M L shs ds (startParts L senv me js nb qb ws).1
        (E.flatMap fun a => (Step.reqsOf (sentList m κ F a)).zipIdx (na a)) ∧
      OwnAt M L (startParts L senv me js nb qb ws).2
        (E.flatMap fun a => ((Step.queuedOf (sentList m κ F a)).map EffectV.own).zipIdx (qa a))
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
      obtain ⟨sv, hS, hh⟩ := startItems_view (xs := []) me.effects.h w hf (fun h => nomatch h)
      obtain ⟨sv1, sv2, hS1, hh1, hS2, hh2⟩ := split_view senv.hE hS hh
      exact ⟨newsAt_append (requestSlots_free senv.dE senv.dP me.keyTuple.d _ _ senv.pdflt js _ _ sv1 hS1 (free_of_nil hh1) _) ih.1,
        ownAt_append (ownSlots_free _ sv2 hS2 (free_of_nil hh2) _) ih.2⟩
    | true =>
      match E, hE with
      | a :: E, ⟨ha, hE⟩ =>
        have ih := slots_parts nb qb na qa ws svX E hX hE (fun a' ha' => hreach a' (List.mem_cons_of_mem _ ha'))
          (fun w' hw' => hb w' (List.mem_cons_of_mem _ hw'))
        have hw : EList (L := L) m κ F a (Term.denotes M [w.key.raw, w.effects.raw]) := by
          rw [show Term.denotes M [w.key.raw, w.effects.raw] = vs from hvs]; exact ha
        obtain ⟨hn, hq⟩ := hb w List.mem_cons_self a hf hw
        obtain ⟨zk, z, hz, hk, hl⟩ := hw
        simp only [Term.denotes, List.cons.injEq, and_true] at hz
        obtain ⟨sv, hS, hh⟩ := startItems_view me.effects.h w hf (xs := F a) (fun _ => hz.2 ▸ hl)
        simp only at hh
        obtain ⟨-, hnews, -, hown⟩ := list_parts hP (.machine m.name m.key) (.machine m.name ⟨m.key, κ a⟩) hshs hjs
          senv.hE senv.hPE senv.pdflt [⟨_, TTerm.share w.key⟩] hS hh (fun x hx => (hreach a List.mem_cons_self x hx).1)
          (fun x hx => (hreach a List.mem_cons_self x hx).2)
          (fun _ => ⟨(κ a, ()), rfl, by
            rw [show Term.denotes M ([(⟨_, TTerm.share w.key⟩ : Σ s, TTerm s)].map (·.2.raw)) = [zk] by simp [Term.denotes, Term.denote_share, hz.1]]
            exact machineKey_rel m (κ a) hk me.keyTuple.h⟩) hn hq
        exact ⟨newsAt_append hnews ih.1, ownAt_append hown ih.2⟩
  | [], _ :: _, _, h, _, _, _ | _ :: _, [], _, h, _, _, _ => h.elim

end

theorem sumT_zero : (ts : List (TTerm .int)) → (∀ t ∈ ts, t.raw.denote M = .int 0) → (sumT ts).raw.denote M = .int 0
  | [], _ => rfl
  | t :: ts, h => by
    simp only [sumT, TTerm.add, Term.denote, h t List.mem_cons_self, sumT_zero ts fun u hu => h u (List.mem_cons_of_mem _ hu),
      Val.toInt]
    rfl

/-- A machine's count terms count the requests and the own effects of the items its start slots hold. -/
theorem counts_den {shs : List (PendingShape e)} (senv : StepEnv L shs) (m : MachineV r e) (me : MachineEnv L m)
    {α : Type}
    (κ : α → m.key.den0) (F : α → List (EffectV e)) {st : List (StartSlot L m)} {svX : List (Bool × List Val)} {E : List α}
    (hX : SlotsDen M (st.map StartSlot.slot) svX) (hh : Holds2 (EList (L := L) m κ F) E svX) :
    (reqCount L me st).raw.denote M = .int (E.map fun a => (Step.reqsOf (sentList m κ F a)).length).sum ∧
      (ownCount L me st).raw.denote M = .int (E.map fun a => (Step.queuedOf (sentList m κ F a)).length).sum := by
  have hR := count_sum m κ F _ _ st svX E hX hh fun w _ => (start_counts senv m me κ F w).1
  have hO := count_sum m κ F _ _ st svX E hX hh fun w _ => (start_counts senv m me κ F w).2
  refine ⟨hR, ?_⟩
  unfold ownCount
  split
  · rename_i ho
    have h0 := sumT_zero (M := M) (st.map fun s => TTerm.share (sizeT (startSplit L me s).2)) fun t ht => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 ht
      simp only [startSplit, splitItems, ho, ↓reduceIte]; rfl
    rw [← hO]; exact h0.symm
  · exact hO

/-- The requests and own effects of items sorted by key, each numbered by its rank: what the start slots' pieces hold,
in some order, is the items' effects numbered in order. -/
theorem ranked_perm (m : MachineV r e) {α β : Type} (κ : α → m.key.den0) {E items : List α} (hEp : E.Perm items)
    (hks : items.Pairwise fun a b => Ty.cmp T m.key (κ a) (κ b) = .lt) (H : α → List β) (n0 : Nat) :
    (E.flatMap fun a => (H a).zipIdx (n0 + (E.map fun b => if Ty.cmp T m.key (κ b) (κ a) = .lt then (H b).length
      else 0).sum)).Perm ((items.flatMap H).zipIdx n0) := by
  haveI : Std.OrientedCmp (fun a b : α => Ty.cmp T m.key (κ a) (κ b)) :=
    ⟨fun {_ _} => Std.OrientedCmp.eq_swap (cmp := Ty.cmp T m.key)⟩
  rw [zipIdx_ranked (fun a b : α => Ty.cmp T m.key (κ a) (κ b)) H items hks n0]
  have hr : ∀ a, (E.map fun b => if Ty.cmp T m.key (κ b) (κ a) = .lt then (H b).length else 0).sum =
      (items.map fun b => if Ty.cmp T m.key (κ b) (κ a) = .lt then (H b).length else 0).sum :=
    fun a => (hEp.map _).sum_nat
  simp only [hr]
  exact List.Perm.flatMap_right _ hEp

theorem reqsOf_flatMap {α : Type} (G : α → List (Requester × EffectV e)) (l : List α) :
    Step.reqsOf (l.flatMap G) = l.flatMap fun a => Step.reqsOf (G a) := by
  simp [Step.reqsOf, List.filter_flatMap]

theorem queuedOf_flatMap {α : Type} (G : α → List (Requester × EffectV e)) (l : List α) :
    (Step.queuedOf (l.flatMap G)).map EffectV.own = l.flatMap fun a => (Step.queuedOf (G a)).map EffectV.own := by
  simp only [Step.queuedOf, List.filterMap_flatMap, List.map_flatMap]

theorem length_flatMap' {α β : Type} (H : α → List β) (l : List α) : (l.flatMap H).length = (l.map fun a => (H a).length).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- `step_encode` for the slots of what the machines' start slots start: the new pending slots hold, where flagged, the entries
of the requests the step writes for them at their wire ids (each machine's after the machines' before it), the next
id term denotes the next id after them, and the own slots hold the own commands and queries they queue, at their
places from `q0`. -/
theorem starts_rel {P : List AnySite} (hP : SitesUnique P) {shs : List (PendingShape e)}
    (hshs : ∀ sh ∈ shs, sh.InSites P) {ds : List (String × ExternalDeclaredV)}
    (senv : StepEnv L shs) :
    (ms : List (MachineV r e)) → (mes : PerMachine (MachineEnv L) ms) → (sts : PerMachine (fun m => List (StartSlot L m)) ms) →
    (effss : PerMachine (fun _ => List (Requester × EffectV e)) ms) → StartsRel M L T false ms sts effss →
    (∀ x ∈ effss.toList.flatten, x.2.Reach P) → (∀ x ∈ effss.toList.flatten, ShapedFrom shs ds x.1 x.2) →
    {n q : TTerm .int} → {n0 q0 : Nat} → n.raw.denote M = .int n0 → q.raw.denote M = .int q0 →
    {news : List (PendingSlot L shs)} → {n' : TTerm .int} → {owns : List (OwnSlot L e)} → {q' : TTerm .int} →
    encodeStarts L T shs ds senv ms mes sts n q = .ok (news, n', owns, q') →
    n'.raw.denote M = .int ((n0 + (Step.reqsOf effss.toList.flatten).length : Nat) : Int) ∧
      NewsRel M L shs ds news (Step.reqsOf effss.toList.flatten) n0 ∧
      q'.raw.denote M = .int ((q0 + (Step.queuedOf effss.toList.flatten).length : Nat) : Int) ∧
      OwnRel M L owns (Step.queuedOf effss.toList.flatten) q0
  | [], .nil, .nil, .nil, _, _, _, n, q, n0, q0, hn, hq, news, n', owns, q', henc => by
    simp only [encodeStarts, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at henc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := henc
    exact ⟨by simpa using hn, ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩,
      by simpa using hq, ownRel_nil q0⟩
  | m :: ms, .cons me mes, .cons st sts, .cons effs effss, ⟨hst, hrest⟩, hreach, hshaped, n, q, n0, q0, hn, hq, news, n',
    owns, q', henc => by
    obtain ⟨js, h2, henc⟩ := bind_ok.1 henc
    obtain ⟨ord, hord, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨rest, n'', orest, q''⟩, h4, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    replace hord := need_ok.1 hord
    obtain ⟨α, κ, F, E, items, svX, hX, hh, hEp, hks, -, rfl⟩ := hst
    let H : α → List (Requester × EffectV e) := fun a => Step.reqsOf (sentList m κ F a)
    let Q : α → List (EffectV e) := fun a => (Step.queuedOf (sentList m κ F a)).map EffectV.own
    let cR : StartSlot L m → TTerm .int := fun w => TTerm.share (sizeT (startSplit L me w).1)
    let cO : StartSlot L m → TTerm .int := fun w => TTerm.share (sizeT (startSplit L me w).2)
    have hcR : ∀ w ∈ st, CountOk M L m κ F (fun a => (H a).length) w (cR w) :=
      fun w _ => (start_counts senv m me κ F w).1
    have hcO : ∀ w ∈ st, CountOk M L m κ F (fun a => (Q a).length) w (cO w) :=
      fun w _ => by simpa [Q, cO, TTerm.share] using (start_counts senv m me κ F w).2
    have hmemE : ∀ a ∈ E, a ∈ items := fun a ha => hEp.mem_iff.1 ha
    have hsent : ∀ a ∈ E, ∀ x ∈ F a, x.Reach P ∧ ShapedFrom shs ds (.machine m.name ⟨m.key, κ a⟩) x := by
      intro a ha x hx
      have hmem : (Requester.machine m.name ⟨m.key, κ a⟩, x) ∈ items.flatMap (sentList m κ F) :=
        List.mem_flatMap.2 ⟨a, hmemE a ha, List.mem_map.2 ⟨x, hx, rfl⟩⟩
      exact ⟨hreach _ (by rw [PerMachine.toList_cons, List.flatten_cons]; exact List.mem_append_left _ hmem),
        hshaped _ (by rw [PerMachine.toList_cons, List.flatten_cons]; exact List.mem_append_left _ hmem)⟩
    let rk : (α → Nat) → α → Nat := fun W a =>
      (E.map fun b => if Ty.cmp T m.key (κ b) (κ a) = .lt then W b else 0).sum
    have hbase : ∀ w ∈ st, ∀ a, w.flag.raw.denote M = .bool true → EList (L := L) m κ F a (Term.denotes M [w.key.raw, w.effects.raw]) →
        (rankBase ord n (st.map fun s => (s, cR s)) w).raw.denote M = .int (n0 + rk (fun a => (H a).length) a : Nat) ∧
        (rankBase ord q (st.map fun s => (s, cO s)) w).raw.denote M = .int (q0 + rk (fun a => (Q a).length) a : Nat) := by
      intro w _ a _ ha
      obtain ⟨zk, z, hz, hk, -⟩ := ha
      simp only [Term.denotes, List.cons.injEq, and_true] at hz
      have hk' : RelV L m.key (Ty.up _ m.key_data (κ a)) (w.key.raw.denote M) := hz.1 ▸ hk
      have s1 := rank_sum (T := T) m κ F (fun a => (H a).length) cR hord hk' st svX E hX hh hcR
      have s2 := rank_sum (T := T) m κ F (fun a => (Q a).length) cO hord hk' st svX E hX hh hcO
      simp only [rankBase, TTerm.share, TTerm.add, List.map_map, Function.comp_def, Term.denote_share, Term.denote, hn, hq, s1, s2,
        Val.toInt]
      push_cast; exact ⟨rfl, rfl⟩
    obtain ⟨hnews, hown⟩ := slots_parts hP hshs senv m h2 me κ F _ _ _ _ st svX E hX hh hsent hbase
    have hN := newsAt_perm hnews (ranked_perm (T := T) m κ hEp hks H n0)
    have hO := ownAt_perm hown (ranked_perm (T := T) m κ hEp hks Q q0)
    rw [← reqsOf_flatMap] at hN
    rw [← queuedOf_flatMap] at hO
    obtain ⟨hsumR, hsumO⟩ := counts_den senv m me κ F hX hh
    have hlenR : (E.map fun a => (Step.reqsOf (sentList m κ F a)).length).sum =
        (Step.reqsOf (items.flatMap (sentList m κ F))).length := by
      rw [(hEp.map _).sum_nat, reqsOf_flatMap, length_flatMap']
    have hlenO : (E.map fun a => (Step.queuedOf (sentList m κ F a)).length).sum =
        (Step.queuedOf (items.flatMap (sentList m κ F))).length := by
      rw [(hEp.map _).sum_nat, ← List.length_map (f := EffectV.own), queuedOf_flatMap, length_flatMap']
      simp
    have hn' : (TTerm.add n (reqCount L me st)).raw.denote M =
        .int ((n0 + (Step.reqsOf (items.flatMap (sentList m κ F))).length : Nat) : Int) := by
      simp only [TTerm.add, Term.denote, hn, hsumR, hlenR, Val.toInt]; push_cast; rfl
    have hq1 : (if (L.ownsOf e).isEmpty then q else TTerm.add q (ownCount L me st)).raw.denote M =
        .int ((q0 + (Step.queuedOf (items.flatMap (sentList m κ F))).length : Nat) : Int) := by
      rw [hlenO] at hsumO
      split
      · rename_i ho
        simp only [ownCount, ho, ↓reduceIte] at hsumO
        have h0 : (Step.queuedOf (items.flatMap (sentList m κ F))).length = 0 := by
          injection hsumO with h; omega
        rw [h0]; simpa using hq
      · simp only [TTerm.add, Term.denote, hq, hsumO, Val.toInt]; push_cast; rfl
    obtain ⟨hn2, hnews2, hq2, ho2⟩ :=
      starts_rel hP hshs senv ms mes sts effss hrest (fun x h => hreach x (by simp [h])) (fun x h => hshaped x (by simp [h]))
        hn' hq1 h4
    have hfl : ∀ effs effs' : List (Requester × EffectV e),
        Step.reqsOf (effs ++ effs') = Step.reqsOf effs ++ Step.reqsOf effs' ∧
        Step.queuedOf (effs ++ effs') = Step.queuedOf effs ++ Step.queuedOf effs' := fun _ _ => by
      simp [Step.reqsOf, Step.queuedOf, List.filter_append, List.filterMap_append]
    try rw [PerMachine.toList_cons, List.flatten_cons]
    rw [(hfl _ _).1, (hfl _ _).2]
    refine ⟨?_, newsRel_append hN hnews2, ?_, ownRel_append hO ho2⟩
    · rw [hn2, List.length_append]; congr 2; omega
    · rw [hq2, List.length_append]; congr 2; omega

end

section
variable {L : Layout} {M : Model} {e : Ty}

theorem zipIdx_snd {α : Type} : (l : List α) → (n : Nat) → (l.zipIdx n).map (·.2) = List.range' n l.length
  | [], _ => rfl
  | _ :: l, n => by simp [List.zipIdx_cons, zipIdx_snd l (n + 1), List.range'_succ]

/-- `step_encode` for writing the new entries into the pending table: wherever the condition holds, the new table denotes the
state's pending requests with the requests the step writes for the effects (in some order: pending requests are a
multiset), when the state's wire ids are distinct and below the first new id. -/
theorem pending_rel {v : ServiceV} {shs : List (PendingShape v.event)} {ds : List (String × ExternalDeclaredV)}
    {pending : TTerm (L.sort (pendingTable shs))} {ps0 : List (Step.Pending v.event)} (hpend : PendingRel L shs (pending.raw.denote M) ps0)
    {n0 : Nat} (hbelow : ∀ p ∈ ps0, p.id < n0) (hnd : (ps0.map (·.id)).Nodup)
    {effs : List (Requester × EffectV v.event)} {news : List (PendingSlot L shs)} {sv : List (Bool × List Val)}
    {zs : List ((Ty.dsl .fresh []).den × (pendingEntry shs).den)} (hS : SlotsDen M (news.map PendingSlot.slot) sv)
    (hw : ∀ p ∈ sv, p.2.length = 2) (hh : Holds2 (ETab L (.dsl .fresh []) (pendingEntry shs)) zs sv)
    {xs : List ((Requester × EffectV v.event) × Nat)} (hxs : xs.Perm (effs.zipIdx n0)) (hq : Forall2 (WritesEntry shs ds) xs zs)
    {pT : TTerm (L.sort (pendingTable shs))} {c : TTerm .bool} (henc : encodePending L shs pending news = .ok (pT, c)) (hc : Holds M c) :
    ∃ ps, Forall2 (Step.Writes ds) (effs.zipIdx n0) ps ∧
      PendingRel L shs (pT.raw.denote M) (ps0 ++ ps) := by
  obtain ⟨⟨d, n, dt⟩, h1, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  obtain ⟨tbl, ⟨d', n', dt', sv0, hc0, hl, hv, hw0, ys0, hp0, hh0⟩, hlist⟩ := hpend
  obtain ⟨rfl, rfl, rfl⟩ := Layout.coll?_det (collD_coll h1) hc0
  obtain rfl := collD_dtOf h1
  have hT := slotsOf_den _ dt [L.sort (.dsl .fresh []), L.sort (pendingEntry shs)] pending sv0 hv hw0
  rw [hl] at hT
  obtain ⟨tv', zs', hS', hl', hw', hperm, hh'⟩ := moveAll_rel _ dt hS hw hh hT hw0 hh0 hc
  obtain ⟨zs'', hzp, hq'⟩ := forall2_perm hxs (forall2_flip hq)
  have hq'' := forall2_flip hq'
  refine ⟨zs''.map fun y => pendingOf shs y.1 y.2, forall2_map_right (R := fun a y => Step.Writes ds a (pendingOf shs y.1 y.2)) _ (fun _ _ h => h) (forall2_imp (fun _ _ h => h.2) hq''), ?_⟩
  let key : (Ty.dsl .fresh []).den × (pendingEntry shs).den → Nat := fun y => y.1
  have hkeysNew : zs.map key = xs.map (·.2) := (forall2_map_eq (·.2) key (fun _ _ h => h.1.symm) hq).symm
  have hkeysOld : (ys0.map key).Perm (ps0.map (·.id)) := by
    refine List.Perm.trans ?_ (hlist.map _)
    simp only [pendingList, List.map_map]
    have : ((·.id) ∘ fun y : (Ty.dsl .fresh []).den × (pendingEntry shs).den =>
      pendingOf shs y.1 y.2) = key := funext fun y => pendingOf_id _ _ _
    rw [this]
    exact hp0.map _
  have hnew : (zs.map key).Perm (List.range' n0 effs.length) := by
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
  let tbl' : (pendingTable shs).den := ⟨zs', by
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
variable {L : Layout} {M : Model}

/-- The condition of writing the new entries is exact: it holds exactly when the pending requests and the new ones
together fit the pending table's slots, so a false condition means the step really outgrows the bound. -/
theorem pending_exact {v : ServiceV} {shs : List (PendingShape v.event)}
    {pending : TTerm (L.sort (pendingTable shs))} {ps0 : List (Step.Pending v.event)} (hpend : PendingRel L shs (pending.raw.denote M) ps0)
    {effs : List (Requester × EffectV v.event)} {news : List (PendingSlot L shs)} {sv : List (Bool × List Val)}
    {zs : List ((Ty.dsl .fresh []).den × (pendingEntry shs).den)} (hS : SlotsDen M (news.map PendingSlot.slot) sv)
    (hw : ∀ p ∈ sv, p.2.length = 2) (hh : Holds2 (ETab L (.dsl .fresh []) (pendingEntry shs)) zs sv)
    {xs : List ((Requester × EffectV v.event) × Nat)} {n0 : Nat} (hxs : xs.Perm (effs.zipIdx n0))
    {ds : List (String × ExternalDeclaredV)} (hq : Forall2 (WritesEntry shs ds) xs zs)
    {pT : TTerm (L.sort (pendingTable shs))} {c : TTerm .bool} (henc : encodePending L shs pending news = .ok (pT, c)) :
    Holds M c ↔ ps0.length + effs.length ≤ L.count (pendingTable shs) := by
  obtain ⟨⟨d, n, dt⟩, h1, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  obtain ⟨tbl, ⟨d', n', dt', sv0, hc0, hl, hv, hw0, ys0, hp0, hh0⟩, hlist⟩ := hpend
  obtain ⟨rfl, rfl, rfl⟩ := Layout.coll?_det (collD_coll h1) hc0
  obtain rfl := collD_dtOf h1
  have hT := slotsOf_den _ dt [L.sort (.dsl .fresh []), L.sort (pendingEntry shs)] pending sv0 hv hw0
  rw [hl] at hT
  rw [moveAll_exact _ dt hS hw hT hw0, ← holds2_length hh, ← holds2_length hh0, ← forall2_length hq, hxs.length_eq,
    List.length_zipIdx, hp0.length_eq, hl, ← hlist.length_eq, pendingList, List.length_map]
  have hc : L.count (pendingTable shs) = n := by simp [Layout.count, (collD_ok h1).1]
  rw [hc]
  omega

end

section
variable (L : Layout) {e : Ty}

/-- Every occupied slot's key is below `n`. -/
def belowT {L : Layout} {e : Ty} {shs : List (PendingShape e)} (S : List (PendingSlot L shs)) (n : TTerm .int) : TTerm .bool :=
  allT (S.map fun s => .or (.not s.flag) (.lt s.id n))

/-- What a script asserts beside well-formedness: every pending wire id is below the next one, as every state holds
(`State.pending_lt`). -/
def pendingBelowT (shs : List (PendingShape e)) (pending : TTerm (L.sort (pendingTable shs))) (nextId : TTerm .int) : Except EncodeGap (TTerm .bool) := do
  let (_, n, dt) ← collD L (pendingTable shs) [.dsl .fresh [], pendingEntry shs]
  pure (belowT (pendingSlotsOf L shs (L.dtOf (pendingTable shs)) dt n pending) nextId)

end

section
variable {L : Layout} {M : Model}

theorem belowT_iff {e : Ty} {shs : List (PendingShape e)} {w : Ty} {n : TTerm .int} {n0 : Nat} (hn : n.raw.denote M = .int (n0 : Int)) :
    {S : List (PendingSlot L shs)} → {sv : List (Bool × List Val)} → {ys : List ((Ty.dsl .fresh []).den × w.den)} →
    SlotsDen M (S.map PendingSlot.slot) sv → Holds2 (ETab L (.dsl .fresh []) w) ys sv →
    (Holds M (belowT S n) ↔ ∀ y ∈ ys, (show Nat from y.1) < n0)
  | [], [], ys, _, hy => by
    cases ys with
    | nil => simp [belowT, allT, Holds, Term.denote, Val.toBool]
    | cons _ _ => exact hy.elim
  | ⟨f, a, b'⟩ :: S, (b, vs) :: sv, ys, ⟨hf, hx, hS⟩, hy => by
    change f.raw.denote M = .bool b at hf
    change Term.denotes M [a.raw, b'.raw] = vs at hx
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
        have ha : a.raw.denote M = zk := by
          have := hx.trans hvs; simp only [Term.denotes, List.cons.injEq] at this; exact this.1
        change zk = .int (Int.ofNat y.1) at hk
        simp only [Holds, TTerm.or, TTerm.not, TTerm.lt, Term.denote, hf, ha, hk, hn, Val.toBool, Val.toInt, List.mem_cons,
          forall_eq_or_imp]
        simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
        exact and_congr_left' Int.ofNat_lt

/-- The asserted invariant is exact: it holds exactly when every pending wire id is below the next one. -/
theorem pendingBelow_iff {v : ServiceV} {shs : List (PendingShape v.event)}
    {pending : TTerm (L.sort (pendingTable shs))} {nextId : TTerm .int} {ps0 : List (Step.Pending v.event)} (hpend : PendingRel L shs (pending.raw.denote M) ps0)
    {n0 : Nat} (hn : nextId.raw.denote M = .int (n0 : Int)) {t : TTerm .bool} (henc : pendingBelowT L shs pending nextId = .ok t) :
    Holds M t ↔ ∀ p ∈ ps0, p.id < n0 := by
  obtain ⟨⟨d, n, dt⟩, h1, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  obtain ⟨tbl, ⟨d', n', dt', sv0, hc0, hl, hv, hw0, ys0, hp0, hh0⟩, hlist⟩ := hpend
  obtain ⟨rfl, rfl, rfl⟩ := Layout.coll?_det (collD_coll h1) hc0
  obtain rfl := collD_dtOf h1
  have hT := slotsOf_den _ dt [L.sort (.dsl .fresh []), L.sort (pendingEntry shs)] pending sv0 hv hw0
  rw [hl] at hT; erw [← pendingSlotsOf_slot] at hT
  rw [belowT_iff hn hT hh0]
  simp only [← hlist.mem_iff, pendingList, List.mem_map]
  constructor
  · rintro h _ ⟨y, hy, rfl⟩
    exact lt_of_eq_of_lt (pendingOf_id _ _ _) (h y (hp0.mem_iff.2 hy))
  · intro h y hy
    exact lt_of_eq_of_lt (pendingOf_id shs y.1 y.2).symm (h _ ⟨y, hp0.mem_iff.1 hy, rfl⟩)

end

end Tazuna.Smt
