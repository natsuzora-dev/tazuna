import Tazuna.Smt.Walk
import Tazuna.Semantics.Lists

namespace Tazuna.Smt

open Tazuna.Ir (Forall2)

@[reducible] def SlotItems : List SmtSort → Type
  | [] => Unit
  | s :: ss => Tm s × SlotItems ss

namespace SlotItems

/-- The items' values in `T`. -/
noncomputable def dens (T : TermTable) (M : SolverModel) : {ss : List SmtSort} → SlotItems ss → List Val
  | [], _ => []
  | _ :: _, (a, xs) => T.den M a.id :: dens T M xs

def Valid (t : TermTable) : {ss : List SmtSort} → SlotItems ss → Prop
  | [], _ => True
  | _ :: _, (a, xs) => a.Valid t ∧ Valid t xs

theorem Valid.le {t t' : TermTable} (hle : t.Le t') : {ss : List SmtSort} → {xs : SlotItems ss} → xs.Valid t →
    xs.Valid t'
  | [], _, _ => trivial
  | _ :: _, (_, _), ⟨ha, hx⟩ => ⟨ha.le hle, Valid.le hle hx⟩

theorem dens_le {t T : TermTable} (hle : t.Le T) (M : SolverModel) : {ss : List SmtSort} → {xs : SlotItems ss} →
    xs.Valid t → xs.dens T M = xs.dens t M
  | [], _, _ => rfl
  | _ :: _, (a, _), ⟨ha, hx⟩ => by simp only [dens, TermTable.den_le hle M ha.1, dens_le hle M hx]

theorem length_dens (T : TermTable) (M : SolverModel) : {ss : List SmtSort} → (xs : SlotItems ss) →
    (xs.dens T M).length = ss.length
  | [], _ => rfl
  | _ :: _, (_, xs) => by simp [dens, length_dens T M xs]

def sigmas : {ss : List SmtSort} → SlotItems ss → List (Σ s, Tm s)
  | [], _ => []
  | s :: _, (a, xs) => ⟨s, a⟩ :: sigmas xs

@[simp] theorem map_sigmas (T : TermTable) (M : SolverModel) : {ss : List SmtSort} → (xs : SlotItems ss) →
    xs.sigmas.map (fun x => T.den M x.2.id) = xs.dens T M
  | [], _ => rfl
  | _ :: _, (_, xs) => by simp only [sigmas, dens, List.map_cons, map_sigmas T M xs]

theorem allValid_sigmas {t : TermTable} : {ss : List SmtSort} → {xs : SlotItems ss} → xs.Valid t →
    AllIn ArgValid t xs.sigmas
  | [], _, _ => fun _ h => nomatch h
  | _ :: _, (_, _), ⟨ha, hx⟩ => List.forall_mem_cons.2 ⟨ha, allValid_sigmas hx⟩

def cast {ss ss' : List SmtSort} (h : ss = ss') (xs : SlotItems ss) : SlotItems ss' := h ▸ xs

@[simp] theorem dens_cast (T : TermTable) (M : SolverModel) {ss ss' : List SmtSort} (h : ss = ss') (xs : SlotItems ss) :
    (xs.cast h).dens T M = xs.dens T M := by
  subst h; rfl

theorem Valid.cast {t : TermTable} {ss ss' : List SmtSort} (h : ss = ss') {xs : SlotItems ss} (hx : xs.Valid t) :
    (xs.cast h).Valid t := by
  subst h; exact hx

end SlotItems

abbrev Slot (ss : List SmtSort) := Tm .bool × SlotItems ss

instance (ss : List SmtSort) : Stays (α := no_index (SlotItems ss)) fun t xs => xs.Valid t := ⟨fun h hle => SlotItems.Valid.le hle h⟩

abbrev ItemsIn (t : TermTable) (ss : List SmtSort) := In (α := SlotItems ss) (fun t xs => xs.Valid t) t

namespace ItemsIn

variable {t : TermTable} {ss : List SmtSort}

@[inline] def fst {s : SmtSort} (x : ItemsIn t (s :: ss)) : TmIn t s := ⟨x.val.1.id, x.valid.1⟩

@[inline] def snd {s s' : SmtSort} (x : ItemsIn t (s :: s' :: ss)) : TmIn t s' := ⟨x.val.2.1.id, x.valid.2.1⟩

end ItemsIn

/-- A slot in `t`: its flag and its items. -/
structure SlotIn (t : TermTable) (ss : List SmtSort) where
  flag : TmIn t .bool
  items : ItemsIn t ss

@[inline] def SlotIn.slot {t : TermTable} {ss : List SmtSort} (r : SlotIn t ss) : Slot ss := (r.flag.tm, r.items.val)

namespace G

/-- Each item `if c then` the one of `xs` `else` the one of `ys`. -/
def itemsIte {t : TermTable} (c : TmIn t .bool) : {ss : List SmtSort} → ItemsIn t ss → ItemsIn t ss → Build t (ItemsIn · ss)
  | [], _, _ => .pure ⟨(), trivial⟩
  | _ :: _, ⟨(a, xs), ha, hx⟩, ⟨(b, ys), hb, hy⟩ =>
    (ite c ⟨a.id, ha⟩ ⟨b.id, hb⟩).bind fun h1 x =>
    (itemsIte (c.lift h1) ⟨xs, hx.le h1⟩ ⟨ys, hy.le h1⟩).bind fun h2 r =>
    .pure ⟨((x.lift h2).tm, r.val), (x.lift h2).valid, r.valid⟩

theorem itemsIte_keeps {t : TermTable} (c : TmIn t .bool) : {ss : List SmtSort} → (xs ys : ItemsIn t ss) →
    (itemsIte c xs ys).Keeps fun X r => ∀ M,
      r.val.dens X M = if (X.den M c.id).toBool then xs.val.dens X M else ys.val.dens X M
  | [], _, _ => fun _ _ _ => by split <;> rfl
  | _ :: _, ⟨(_, _), _, _⟩, ⟨(_, _), _, _⟩ =>
    .bind (ite_keeps _ _ _) fun h1 x hx => .bind (itemsIte_keeps _ _ _) fun h2 r hr X hX M => by
      show X.den M x.id :: r.val.dens X M = _
      rw [hx X (by le_chain) M, hr X hX M]
      simp only [TmIn.lift_id, SlotItems.dens]
      split <;> simp_all

/-- The fields of `x`, constructor `k` of datatype `dt`, from field `j` on, each where the need `w` asks for it. -/
def sels {dt : Nat} (w : Need (.dt dt)) (k : Nat) {t : TermTable} (x : TmIn t (.dt dt)) :
    (ss : List SmtSort) → Nat → Build t (ItemsIn · ss)
  | [], _ => .pure ⟨(), trivial⟩
  | s :: ss, j =>
    (part w (.sel s dt k j) x).bind fun h1 a =>
    (sels w k (x.lift h1) ss (j + 1)).bind fun h2 r =>
    .pure ⟨((a.lift h2).tm, r.val), (a.lift h2).valid, r.valid⟩

theorem sels_keeps {dt : Nat} (w : Need (.dt dt)) (k : Nat) : {t : TermTable} → (x : TmIn t (.dt dt)) →
    (ss : List SmtSort) → (j : Nat) → (sels w k x ss j).Keeps fun X r => ∀ M, w.Asks M (X.den M x.id) →
      r.val.dens X M = (List.range' j ss.length).map fun i => M.sel dt k i (X.den M x.id)
  | _, _, [], _ => fun _ _ _ _ => rfl
  | _, x, _ :: ss, j =>
    .bind (part_keeps w _ x) fun h1 a ha => .bind (sels_keeps w k _ ss (j + 1)) fun h2 r hr X hX M hA => by
      show X.den M a.id :: r.val.dens X M = _
      rw [ha X (by le_chain) M hA, hr X hX M hA]
      simp [List.range'_succ, Part.val]

end G

def SlotValid {ss : List SmtSort} (t : TermTable) (sl : Slot ss) : Prop := sl.1.Valid t ∧ sl.2.Valid t

@[inline] def SlotIn.plain {t : TermTable} {ss : List SmtSort} (r : SlotIn t ss) : In (SlotValid (ss := ss)) t :=
  ⟨r.slot, r.flag.valid, r.items.valid⟩

def SlotOf {α : Type} {ss : List SmtSort} (slot : α → Slot ss) (t : TermTable) (x : α) : Prop := SlotValid t (slot x)

instance {ss : List SmtSort} : Stays (α := no_index (Slot ss)) SlotValid := ⟨fun h hle => ⟨h.1.le hle, h.2.le hle⟩⟩

instance {α : Type} {ss : List SmtSort} {slot : α → Slot ss} : Stays (SlotOf slot) := ⟨fun h hle => ⟨h.1.le hle, h.2.le hle⟩⟩

abbrev SlotsValid {ss : List SmtSort} : TermTable → List (Slot ss) → Prop := AllIn SlotValid

abbrev SlotsIn (u : TermTable) (ss : List SmtSort) := In (SlotsValid (ss := ss)) u

/-- Values that each stand for a slot, all in the table. -/
abbrev SlotsBy {α : Type} {ss : List SmtSort} (slot : α → Slot ss) := In (AllIn (SlotOf slot))

theorem slotsValid_replicate {ss : List SmtSort} {t : TermTable} {sl : Slot ss} (h : sl.1.Valid t ∧ sl.2.Valid t)
    (n : Nat) : SlotsValid t (List.replicate n sl) := by
  intro x hx; rw [List.eq_of_mem_replicate hx]; exact h

section
variable {ss : List SmtSort} {st : TermTable}
open TermTable

theorem sels_ctor (M : SolverModel) {dt k : Nat} {vals : List Val} (j n : Nat) (hl : j + n = vals.length) :
    ((List.range' j n).map fun i => M.sel dt k i (.ctor dt k vals)) = vals.drop j := by
  induction n generalizing j with
  | zero => simp at hl; simp [hl]
  | succ n ih =>
    have hj : j < vals.length := by omega
    rw [List.range'_succ, List.map_cons, ih (j + 1) (by omega), List.drop_eq_getElem_cons hj, SolverModel.sel_self M hj]

end

namespace G

/-- Slot `i` of the collection `lst` (datatype `d`, slots of datatype `dt`): its flag, and its items where the need `w`
asks for them. -/
def slotAt {dt : Nat} (w : Need (.dt dt)) (d : Nat) (ss : List SmtSort) {t : TermTable} (lst : TmIn t (.dt d))
    (i : Nat) : Build t (SlotIn · ss) :=
  (sel (s := .dt dt) d 0 i lst).bind fun _ x => (sel dt 0 0 x).bind fun h1 f =>
  (sels w 0 (x.lift h1) ss 1).bind fun h2 xs => .pure ⟨f.lift h2, xs⟩

theorem slotAt_keeps {dt : Nat} {w : Need (.dt dt)} {d : Nat} {ss : List SmtSort} {t : TermTable}
    (lst : TmIn t (.dt d)) (i : Nat) : (slotAt w d ss lst i).Keeps fun X r => ∀ M,
      X.den M r.flag.id = M.sel dt 0 0 (M.sel d 0 i (X.den M lst.id)) ∧
      (w.Asks M (M.sel d 0 i (X.den M lst.id)) →
        r.items.val.dens X M = (List.range' 1 ss.length).map fun j => M.sel dt 0 j (M.sel d 0 i (X.den M lst.id))) :=
  .bind (sel_keeps _) fun _ x hx => .bind (sel_keeps x) fun _ f hf => .bind (sels_keeps _ _ _ _ _) fun _ _ hxs X hX M => by
    rw [← hx X (by le_chain) M]
    exact ⟨hf X (by le_chain) M, hxs X hX M⟩

def slotsAt {dt : Nat} (w : Need (.dt dt)) (d n : Nat) (ss : List SmtSort) {t : TermTable} (lst : TmIn t (.dt d)) :
    Build t (SlotsIn · ss) :=
  mapT (V := SlotValid) (F := (SlotIn · ss)) SlotIn.plain (List.range n) fun h i _ => slotAt w d ss (lst.lift h) i

/-- The `n` slots of the collection `lst`, every item as the collection holds it. -/
def slotsOf (d dt n : Nat) (ss : List SmtSort) {t : TermTable} (lst : TmIn t (.dt d)) : Build t (SlotsIn · ss) :=
  slotsAt (dt := dt) .always d n ss lst

/-- The `n` slots of the collection `lst`, the items of an occupied one as the collection holds them. -/
def heldSlots (d dt n : Nat) (ss : List SmtSort) {t : TermTable} (lst : TmIn t (.dt d)) : Build t (SlotsIn · ss) :=
  slotsAt (.ifFlag dt 0 0) d n ss lst

end G

def occupied (sv : List (Bool × List Val)) : List (List Val) :=
  sv.filterMap fun (b, vs) => if b then some vs else none

def SlotsDen {ss : List SmtSort} (T : TermTable) (M : SolverModel) : List (Slot ss) → List (Bool × List Val) → Prop
  | [], [] => True
  | (f, xs) :: S, (b, vs) :: sv => T.den M f.id = .bool b ∧ xs.dens T M = vs ∧ SlotsDen T M S sv
  | _, _ => False

def slotsVal (d dt : Nat) (sv : List (Bool × List Val)) : Val := .ctor d 0 (sv.map fun (b, vs) => .ctor dt 0 (.bool b :: vs))

section
variable {T : TermTable} {M : SolverModel} {ss : List SmtSort} {st : TermTable}
open TermTable

theorem slotsDen_length : {S : List (Slot ss)} → {sv : List (Bool × List Val)} → SlotsDen T M S sv →
    S.length = sv.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, _, h⟩ => by simp [slotsDen_length h]

def SlotReads (T : TermTable) (M : SolverModel) (p : Bool × List Val) (sl : Slot ss) : Prop :=
  T.den M sl.1.id = .bool p.1 ∧ (p.1 = true → sl.2.dens T M = p.2)

theorem slotReads_den : {sv : List (Bool × List Val)} → {S : List (Slot ss)} → Forall2 (SlotReads T M) sv S →
    ∃ sv', SlotsDen T M S sv' ∧ occupied sv' = occupied sv
  | [], [], _ => ⟨[], trivial, rfl⟩
  | (b, vs) :: sv, (f, xs) :: S, ⟨⟨hf, hx⟩, h⟩ => by
    obtain ⟨sv', h1, h2⟩ := slotReads_den h
    refine ⟨(b, xs.dens T M) :: sv', ⟨hf, rfl, h1⟩, ?_⟩
    cases b
    · simpa [occupied] using h2
    · simp only [occupied, List.filterMap_cons, ite_true, hx rfl] at h2 ⊢
      rw [h2]

theorem forall2_range' {α β : Type} {Q : Nat → β → Prop} {R : α → β → Prop} :
    (k : Nat) → (sv : List α) → {S : List β} → Forall2 Q (List.range' k sv.length) S →
    (∀ i (h : i < sv.length) y, Q (k + i) y → R sv[i] y) → Forall2 R sv S
  | _, [], [], _, _ => trivial
  | k, a :: sv, y :: S, ⟨hq, h⟩, hr =>
    ⟨hr 0 (by simp) y (by simpa using hq), forall2_range' (k + 1) sv h fun i hi y hy => by
      have h' := hr (i + 1) (by simp; omega) y (by rw [show k + (i + 1) = k + 1 + i by omega]; exact hy)
      rwa [List.getElem_cons_succ] at h'⟩
  | _, [], _ :: _, h, _ | _, _ :: _, [], h, _ => h.elim

theorem forall2_range {α β : Type} {Q : Nat → β → Prop} {R : α → β → Prop} (sv : List α) {S : List β}
    (h : Forall2 Q (List.range sv.length) S) (hr : ∀ i (h : i < sv.length) y, Q i y → R sv[i] y) : Forall2 R sv S := by
  rw [List.range_eq_range'] at h
  exact forall2_range' 0 sv h fun i hi y hq => hr i hi y (by simpa using hq)

theorem slotsAt_vals {dt : Nat} {w : Need (.dt dt)} {d n : Nat} {lst : TmIn st (.dt d)}
    {R : TermTable → SolverModel → Bool × List Val → Slot ss → Prop}
    (hR : ∀ X M b vs (sl : Slot ss), vs.length = ss.length → X.den M sl.1.id = .bool b →
      (w.Asks M (.ctor dt 0 (.bool b :: vs)) → sl.2.dens X M = vs) → R X M (b, vs) sl) :
    (G.slotsAt w d n ss lst).Keeps fun X S => S.val.length = n ∧ ∀ M sv, X.den M lst.id = slotsVal d dt sv →
      sv.length = n → (∀ p ∈ sv, p.2.length = ss.length) → Forall2 (R X M) sv S.val :=
  (G.mapT_keeps (V := SlotValid) (F := (SlotIn · ss)) (R := fun i X sl => ∀ M b vs,
    M.sel d 0 i (X.den M lst.id) = .ctor dt 0 (.bool b :: vs) → vs.length = ss.length → R X M (b, vs) sl) _ _
    fun i _ _ _ => (G.slotAt_keeps (dt := dt) _ i).mono fun X _ h M b vs hv hl => by
      obtain ⟨hf, hxs⟩ := h M
      rw [TmIn.lift_id, hv] at hf hxs
      refine hR X M b vs _ hl (hf.trans (by simp [SolverModel.sel])) fun ha => (hxs ha).trans ?_
      rw [sels_ctor M 1 ss.length (by simp [hl]; omega)]; rfl).mono
    fun X _ h => ⟨by simpa using (Ir.forall2_length h).symm, fun M sv hv hn hl => by
      subst hn
      exact forall2_range sv h fun i hi sl hs =>
        hs M sv[i].1 sv[i].2 (by simp [hv, slotsVal, SolverModel.sel, hi]) (hl _ (List.getElem_mem hi))⟩

theorem slotsDen_of : {sv : List (Bool × List Val)} → {S : List (Slot ss)} →
    Forall2 (fun p sl => T.den M sl.1.id = .bool p.1 ∧ sl.2.dens T M = p.2) sv S → SlotsDen T M S sv
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨h.1, h.2, slotsDen_of hs⟩

theorem _root_.Tazuna.Smt.G.slotsOf_keeps {d dt n : Nat} (s : TmIn st (.dt d)) :
    (G.slotsOf d dt n ss s).Keeps fun X S => S.val.length = n ∧ ∀ M sv,
      X.den M s.id = slotsVal d dt sv → sv.length = n → (∀ p ∈ sv, p.2.length = ss.length) → SlotsDen X M S.val sv :=
  (slotsAt_vals (R := fun X M p sl => X.den M sl.1.id = .bool p.1 ∧ sl.2.dens X M = p.2)
    fun _ _ _ _ _ _ hf hx => ⟨hf, hx Need.asks_always⟩).mono
    fun _ _ h => ⟨h.1, fun M sv hv hl hw => slotsDen_of (h.2 M sv hv hl hw)⟩

theorem _root_.Tazuna.Smt.G.heldSlots_keeps {d dt n : Nat} (s : TmIn st (.dt d)) :
    (G.heldSlots d dt n ss s).Keeps fun X S => S.val.length = n ∧ ∀ M sv,
      X.den M s.id = slotsVal d dt sv → sv.length = n → (∀ p ∈ sv, p.2.length = ss.length) →
        Forall2 (SlotReads X M) sv S.val :=
  slotsAt_vals fun _ M b _ _ _ hf hx => ⟨hf, fun hb => hx fun g hg => by
    cases hg; simp only at hb; subst hb; simp [Part.val, SolverModel.sel]⟩

abbrev Gated (X : TermTable) (f : Tm .bool) (S S' : List (Slot ss)) : Prop :=
  Forall2 (fun sl sl' => sl'.2 = sl.2 ∧ ∀ M {p q}, X.den M f.id = .bool p → (p = true → X.den M sl.1.id = .bool q) →
    X.den M sl'.1.id = .bool (p && q))
    S S'

/-- `S` with the flag of each one's slot also requiring `f`. -/
def G.gate {α : Type} {ss : List SmtSort} (slot : α → Slot ss) (set : α → Tm .bool → α)
    (hset : ∀ s g, slot (set s g) = (g, (slot s).2)) {t : TermTable} (f : TmIn t .bool)
    (S : SlotsBy slot t) : Build t (SlotsBy slot) :=
  G.mapT (F := In (SlotOf slot)) (fun y => y) S.val fun hle s hs =>
      have hv := S.valid s hs
      (G.and (f.lift hle) ⟨(slot s).1.id, hv.1.le hle⟩).bind fun h1 g =>
      .pure ⟨set s g.tm, by unfold SlotOf; rw [hset]; exact ⟨g.valid, hv.2.le (hle.trans h1)⟩⟩

theorem G.gate_keeps {α : Type} {ss : List SmtSort} (slot : α → Slot ss) (set : α → Tm .bool → α)
    (hset : ∀ s g, slot (set s g) = (g, (slot s).2)) {t : TermTable} (f : TmIn t .bool)
    (S : SlotsBy slot t) :
    (G.gate slot set hset f S).Keeps fun X r => Gated X f.tm (S.val.map slot) (r.val.map slot) := by
  unfold G.gate
  refine (G.mapT_keeps (R := fun s X s' => (slot s').2 = (slot s).2 ∧ ∀ M {p q}, X.den M f.id = .bool p →
    (p = true → X.den M (slot s).1.id = .bool q) → X.den M (slot s').1.id = .bool (p && q)) _ _ ?_).mono
    fun _ _ h => Ir.forall2_map2 (f := slot) (g := slot) (fun _ _ h => h) h
  intro s hs u hle
  refine Build.Keeps.bind (G.and_keeps _ _) fun h1 g hg X hX => ?_
  dsimp only [Build.pure]
  rw [hset]
  exact ⟨rfl, fun M => hg X hX M⟩

def insertVals (xv : List Val) : Bool → List (Bool × List Val) → List (Bool × List Val) × Bool
  | p, [] => ([], p)
  | p, (b, vs) :: sv =>
    let here := p && !b
    let (sv', p') := insertVals xv (p && b) sv
    ((b || here, if here then xv else vs) :: sv', p')

def Holds2 {α : Type} (E : α → List Val → Prop) (ys : List α) (sv : List (Bool × List Val)) : Prop :=
  Forall2 E ys (occupied sv)

theorem insertVals_occupied (xv : List Val) : (pb : Bool) → (sv : List (Bool × List Val)) →
    (occupied (insertVals xv pb sv).1).Perm
      ((if (insertVals xv pb sv).2 = false ∧ pb = true then [xv] else []) ++ occupied sv) ∧
    (insertVals xv pb sv).2 = (pb && sv.all (·.1))
  | pb, [] => by cases pb <;> simp [insertVals, occupied]
  | pb, (b, vs) :: sv => by
    obtain ⟨ih, hp⟩ := insertVals_occupied xv (pb && b) sv
    simp only [insertVals]
    refine ⟨?_, by rw [hp]; cases pb <;> cases b <;> simp⟩
    cases pb <;> cases b
    · simpa [occupied] using ih
    · simpa [occupied] using ih.cons vs
    · have h0 : (insertVals xv false sv).2 = false := by simpa using hp
      simpa [occupied, h0] using ih.cons xv
    · simp only [Bool.and_self] at ih hp
      simp only [occupied, Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, List.filterMap_cons] at ih ⊢
      refine (ih.cons vs).trans ?_
      split
      · exact List.perm_middle.symm
      · exact List.Perm.refl _

theorem insertVals_length (xv : List Val) (w : Nat) (hx : xv.length = w) : (pb : Bool) →
    (sv : List (Bool × List Val)) → (∀ q ∈ sv, q.2.length = w) →
    (insertVals xv pb sv).1.length = sv.length ∧ ∀ q ∈ (insertVals xv pb sv).1, q.2.length = w
  | _, [], _ => ⟨rfl, by simp [insertVals]⟩
  | pb, (b, vs) :: sv, hl => by
    obtain ⟨h1, h2⟩ := insertVals_length xv w hx (pb && b) sv (fun q hq => hl q (by simp [hq]))
    simp only [insertVals, List.length_cons, h1, List.mem_cons, forall_eq_or_imp, true_and]
    refine ⟨?_, h2⟩
    split
    · exact hx
    · exact hl (b, vs) (by simp)

theorem occupied_length_le : (sv : List (Bool × List Val)) → (occupied sv).length ≤ sv.length
  | [] => by simp [occupied]
  | (b, vs) :: sv => by
    have := occupied_length_le sv
    cases b <;> simp [occupied] at this ⊢ <;> omega

theorem holds2_length {α : Type} {E : α → List Val → Prop} {ys : List α} {sv : List (Bool × List Val)}
    (h : Holds2 E ys sv) : ys.length = (occupied sv).length := by
  unfold Holds2 at h
  generalize occupied sv = os at h
  induction ys generalizing os with
  | nil => cases os <;> simp_all [Forall2]
  | cons y ys ih => cases os with
    | nil => simp [Forall2] at h
    | cons o os => simp [ih os h.2]

theorem occupied_append (sv tv : List (Bool × List Val)) : occupied (sv ++ tv) = occupied sv ++ occupied tv := by
  simp [occupied, List.filterMap_append]

theorem insertVals_false (xv : List Val) : (sv : List (Bool × List Val)) → insertVals xv false sv = (sv, false)
  | [] => rfl
  | (b, vs) :: sv => by simp [insertVals, insertVals_false xv sv]

theorem occupied_empty (vs : List Val) (n : Nat) : occupied (List.replicate n (false, vs)) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, occupied]

def AlignedV {α : Type} {s : SmtSort} (T : TermTable) (M : SolverModel) (E : α → List Val → Prop)
    (V : α → Val → Prop) : List (Slot ss) → List (Tm s) → List (Bool × List Val) → List α → Prop
  | [], [], [], [] => True
  | (f, xs) :: S, _ :: qs, (false, vs) :: sv, ys =>
    T.den M f.id = .bool false ∧ xs.dens T M = vs ∧ AlignedV T M E V S qs sv ys
  | (f, xs) :: S, q :: qs, (true, vs) :: sv, y :: ys =>
    T.den M f.id = .bool true ∧ xs.dens T M = vs ∧ E y vs ∧ V y (T.den M q.id) ∧ AlignedV T M E V S qs sv ys
  | _, _, _, _ => False

abbrev Aligned {α : Type} (T : TermTable) (M : SolverModel) (E : α → List Val → Prop) (P : α → Bool) :=
  AlignedV (ss := ss) (s := .bool) T M E (fun y v => v = .bool (P y))

/-- Each occupied slot's guard holds: what `allSlotT` means. -/
def GuardsHold (T : TermTable) (M : SolverModel) : List (Slot ss) → List (Tm .bool) → Prop
  | [], _ | _ :: _, [] => True
  | (f, _) :: S, c :: cs => ((T.den M f.id).toBool = true → (T.den M c.id).toBool = true) ∧ GuardsHold T M S cs

section
variable {α : Type} {E : α → List Val → Prop} {P : α → Bool}

theorem mem_zipWith_of {α β γ : Type} {f : α → β → γ} {c : γ} : {as : List α} → {bs : List β} →
    c ∈ List.zipWith f as bs → ∃ a ∈ as, ∃ b ∈ bs, c = f a b
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl⟩
    · obtain ⟨a', ha, b', hb, e⟩ := mem_zipWith_of h
      exact ⟨a', List.mem_cons_of_mem _ ha, b', List.mem_cons_of_mem _ hb, e⟩


theorem aligned_of {s : SmtSort} {V : α → Val → Prop} {T : TermTable} {M : SolverModel}
    (G : Slot ss → Tm s × Tm .bool → Prop)
    (hG : ∀ sl r y, G sl r → T.den M sl.1.id = .bool true → E y (sl.2.dens T M) → (T.den M r.2.id).toBool = true →
      V y (T.den M r.1.id)) :
    {S : List (Slot ss)} → {sv : List (Bool × List Val)} → {ys : List α} → {R : List (Tm s × Tm .bool)} →
    SlotsDen T M S sv → Holds2 E ys sv → Forall2 G S R → GuardsHold T M S (R.map (·.2)) →
    AlignedV T M E V S (R.map (·.1)) sv ys
  | [], [], [], [], _, _, _, _ => trivial
  | [], [], _ :: _, [], _, h, _, _ => nomatch h
  | (f, xs) :: S, (false, vs) :: sv, ys, r :: R, ⟨hf, hx, h⟩, he, ⟨_, hR⟩, hg =>
    ⟨hf, hx, aligned_of G hG h (by simpa [Holds2, occupied] using he) hR hg.2⟩
  | (f, xs) :: S, (true, vs) :: sv, y :: ys, r :: R, ⟨hf, hx, h⟩, he, ⟨hr, hR⟩, hg => by
    simp only [Holds2, occupied, ite_true, List.filterMap_cons, Ir.Forall2] at he
    exact ⟨hf, hx, he.1, hG _ r y hr hf (by rw [hx]; exact he.1) (hg.1 (by rw [hf]; rfl)),
      aligned_of G hG h he.2 hR hg.2⟩
  | (_, _) :: _, (true, _) :: _, [], _, _, he, _, _ => by
    simp [Holds2, occupied, Ir.Forall2] at he

theorem aligned_map {s : SmtSort} {V : α → Val → Prop} {T : TermTable} {M : SolverModel} (Q : SlotItems ss → Tm s)
    (hQ : ∀ y (xs : SlotItems ss), E y (xs.dens T M) → V y (T.den M (Q xs).id)) :
    {S : List (Slot ss)} → {sv : List (Bool × List Val)} → {ys : List α} → SlotsDen T M S sv → Holds2 E ys sv →
    AlignedV T M E V S (S.map fun sl => Q sl.2) sv ys
  | [], [], [], _, _ => trivial
  | [], [], _ :: _, _, h => nomatch h
  | (f, xs) :: S, (false, vs) :: sv, ys, ⟨hf, hx, h⟩, he =>
    ⟨hf, hx, aligned_map Q hQ h (by simpa [Holds2, occupied] using he)⟩
  | (f, xs) :: S, (true, vs) :: sv, y :: ys, ⟨hf, hx, h⟩, he => by
    simp only [Holds2, occupied, ite_true, List.filterMap_cons, Ir.Forall2] at he
    exact ⟨hf, hx, he.1, hQ y xs (by rw [hx]; exact he.1), aligned_map Q hQ h he.2⟩
  | (_, _) :: _, (true, _) :: _, [], _, he => by simp [Holds2, occupied, Ir.Forall2] at he

theorem alignedV_mono {s : SmtSort} {V V' : α → Val → Prop} {T : TermTable} {M : SolverModel}
    (h : ∀ y v, V y v → V' y v) : {S : List (Slot ss)} → {qs : List (Tm s)} → {sv : List (Bool × List Val)} →
    {ys : List α} → AlignedV T M E V S qs sv ys → AlignedV T M E V' S qs sv ys
  | [], [], [], [], _ => trivial
  | (_, _) :: _, _ :: _, (false, _) :: _, _, ⟨hf, hx, ha⟩ => ⟨hf, hx, alignedV_mono h ha⟩
  | (_, _) :: _, _ :: _, (true, _) :: _, _ :: _, ⟨hf, hx, he, hq, ha⟩ => ⟨hf, hx, he, h _ _ hq, alignedV_mono h ha⟩

end

/-- The slots with each one's items replaced by `N` of them and its `q`. -/
def mapSlots {s : SmtSort} {ss' : List SmtSort} (N : SlotItems ss → Tm s → SlotItems ss') (S : List (Slot ss))
    (qs : List (Tm s)) : List (Slot ss') :=
  List.zipWith (fun (f, xs) q => (f, N xs q)) S qs

section
variable {T : TermTable} {M : SolverModel}

theorem mapSlots_valid {s : SmtSort} {ss' : List SmtSort} {N : SlotItems ss → Tm s → SlotItems ss'} {t : TermTable}
    (hN : ∀ xs q, xs.Valid t → q.Valid t → (N xs q).Valid t) :
    {S : List (Slot ss)} → {qs : List (Tm s)} → SlotsValid t S → AllIn Tm.Valid t qs → SlotsValid t (mapSlots N S qs)
  | [], _, _, _ => by simp [mapSlots]
  | _ :: _, [], _, _ => by simp [mapSlots]
  | (f, xs) :: S, q :: qs, hS, hq => by
    have hS' := AllIn.cons_iff.1 hS
    simp only [mapSlots, List.zipWith_cons_cons]
    exact AllIn.cons_iff.2 ⟨⟨hS'.1.1, hN xs q hS'.1.2 (hq q List.mem_cons_self)⟩,
      mapSlots_valid hN hS'.2 fun q' h => hq q' (List.mem_cons_of_mem _ h)⟩

theorem mapSlots_den {α β : Type} {s : SmtSort} {E : α → List Val → Prop} {V : α → Val → Prop}
    {E' : β → List Val → Prop} {ss' : List SmtSort} (g : α → β) (N : SlotItems ss → Tm s → SlotItems ss')
    (hN : ∀ y (xs : SlotItems ss) q, E y (xs.dens T M) → V y (T.den M q.id) → E' (g y) ((N xs q).dens T M)) :
    {S : List (Slot ss)} → {qs : List (Tm s)} → {sv : List (Bool × List Val)} → {ys : List α} →
    AlignedV T M E V S qs sv ys → ∃ sv', SlotsDen T M (mapSlots N S qs) sv' ∧ sv'.length = sv.length ∧
      (∀ p ∈ sv', p.2.length = ss'.length) ∧ Holds2 E' (ys.map g) sv'
  | [], [], [], [], _ => ⟨[], trivial, rfl, by simp, by simp [Holds2, occupied, Ir.Forall2]⟩
  | (f, xs) :: S, q :: qs, (false, vs) :: sv, ys, ⟨hf, _, h⟩ => by
    obtain ⟨sv', h1, h2, h3, h4⟩ := mapSlots_den g N hN h
    refine ⟨(false, (N xs q).dens T M) :: sv', ⟨hf, rfl, h1⟩, by simp [h2], ?_, by simpa [Holds2, occupied] using h4⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by rw [SlotItems.length_dens], h3⟩
  | (f, xs) :: S, q :: qs, (true, vs) :: sv, y :: ys, ⟨hf, hx, he, hq, h⟩ => by
    obtain ⟨sv', h1, h2, h3, h4⟩ := mapSlots_den g N hN h
    refine ⟨(true, (N xs q).dens T M) :: sv', ⟨hf, rfl, h1⟩, by simp [h2], ?_, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by rw [SlotItems.length_dens], h3⟩
    · simp only [Holds2, occupied, ite_true, List.filterMap_cons, List.map_cons, Ir.Forall2] at h4 ⊢
      exact ⟨hN y xs q (hx ▸ he) hq, h4⟩

theorem zipView_den {α β γ δ : Type} {s : SmtSort} {ss' : List SmtSort} {E : α → List Val → Prop} {V : α → Val → Prop}
    {E' : β → List Val → Prop} (g : α → β) (view : γ → Slot ss) (view' : δ → Slot ss') (N : γ → Tm s → δ)
    (hf : ∀ c q, (view' (N c q)).1 = (view c).1)
    (hN : ∀ y c q, E y ((view c).2.dens T M) → V y (T.den M q.id) →
      E' (g y) ((view' (N c q)).2.dens T M)) :
    {S : List γ} → {qs : List (Tm s)} → {sv : List (Bool × List Val)} → {ys : List α} →
    AlignedV T M E V (S.map view) qs sv ys → ∃ sv', SlotsDen T M ((List.zipWith N S qs).map view') sv' ∧
      sv'.length = sv.length ∧ (∀ p ∈ sv', p.2.length = ss'.length) ∧ Holds2 E' (ys.map g) sv'
  | [], [], [], [], _ => ⟨[], trivial, rfl, by simp, by simp [Holds2, occupied, Ir.Forall2]⟩
  | c :: S, q :: qs, (b, vs) :: sv, ys, h0 => by
    have hl : ((view' (N c q)).2.dens T M).length = ss'.length := by
      rw [SlotItems.length_dens]
    have hd : ∀ {sv' : List (Bool × List Val)}, T.den M (view c).1.id = .bool b →
        SlotsDen T M ((List.zipWith N S qs).map view') sv' →
        SlotsDen T M ((List.zipWith N (c :: S) (q :: qs)).map view') ((b, (view' (N c q)).2.dens T M) :: sv') := by
      intro sv' hfc h
      have hfn : T.den M (view' (N c q)).1.id = .bool b := by rw [hf]; exact hfc
      show SlotsDen T M (view' (N c q) :: (List.zipWith N S qs).map view') _
      revert hfn; generalize view' (N c q) = sl; intro hfn; exact ⟨hfn, rfl, h⟩
    cases b with
    | false =>
      obtain ⟨hfc, -, h⟩ : T.den M (view c).1.id = .bool false ∧ (view c).2.dens T M = vs ∧
          AlignedV T M E V (S.map view) qs sv ys := by
        simp only [List.map_cons] at h0; revert h0; generalize view c = sl; intro h0; exact h0
      obtain ⟨sv', h1, h2, h3, h4⟩ := zipView_den g view view' N hf hN h
      refine ⟨_ :: sv', hd hfc h1, by simp [h2], ?_, by simpa [Holds2, occupied] using h4⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hl, h3⟩
    | true =>
      match ys, h0 with
      | y :: ys, h0 =>
        obtain ⟨hfc, hx, he, hq, h⟩ : T.den M (view c).1.id = .bool true ∧ (view c).2.dens T M = vs ∧ E y vs ∧
            V y (T.den M q.id) ∧ AlignedV T M E V (S.map view) qs sv ys := by
          simp only [List.map_cons] at h0; revert h0; generalize view c = sl; intro h0; exact h0
        obtain ⟨sv', h1, h2, h3, h4⟩ := zipView_den g view view' N hf hN h
        refine ⟨_ :: sv', hd hfc h1, by simp [h2], ?_, ?_⟩
        · simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨hl, h3⟩
        · simp only [Holds2, occupied, ite_true, List.filterMap_cons, List.map_cons, Ir.Forall2] at h4 ⊢
          exact ⟨hN y c q (hx ▸ he) hq, h4⟩
      | [], h0 =>
        simp only [List.map_cons] at h0; revert h0; generalize view c = sl; intro h0; exact h0.elim

theorem slotsDen_append : {S : List (Slot ss)} → {sv : List (Bool × List Val)} → {S' : List (Slot ss)} →
    {tv : List (Bool × List Val)} → SlotsDen T M S sv → SlotsDen T M S' tv → SlotsDen T M (S ++ S') (sv ++ tv)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨hf, hx, h⟩, h' => ⟨hf, hx, slotsDen_append h h'⟩

theorem empty_den {ff : Tm .bool} (hff : ∀ M, T.den M ff.id = .bool false) (xs : SlotItems ss) : (n : Nat) →
    SlotsDen T M (List.replicate n (ff, xs)) (List.replicate n (false, xs.dens T M))
  | 0 => trivial
  | n + 1 => ⟨hff M, rfl, empty_den hff xs n⟩

end

end

end Tazuna.Smt
