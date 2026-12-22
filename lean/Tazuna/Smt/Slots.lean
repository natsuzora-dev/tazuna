import Tazuna.Smt.Build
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
    t.AllValid xs.sigmas
  | [], _, _ => by simp [sigmas, TermTable.AllValid]
  | _ :: _, (_, _), ⟨ha, hx⟩ => by
    simp only [sigmas, TermTable.AllValid, List.mem_cons, forall_eq_or_imp]
    exact ⟨ha, allValid_sigmas hx⟩

def cast {ss ss' : List SmtSort} (h : ss = ss') (xs : SlotItems ss) : SlotItems ss' := h ▸ xs

@[simp] theorem dens_cast (T : TermTable) (M : SolverModel) {ss ss' : List SmtSort} (h : ss = ss') (xs : SlotItems ss) :
    (xs.cast h).dens T M = xs.dens T M := by
  subst h; rfl

theorem Valid.cast {t : TermTable} {ss ss' : List SmtSort} (h : ss = ss') {xs : SlotItems ss} (hx : xs.Valid t) :
    (xs.cast h).Valid t := by
  subst h; exact hx

end SlotItems

abbrev Slot (ss : List SmtSort) := Tm .bool × SlotItems ss

/-- Items in `t`: plain handles with one proof, so moving them to a table that keeps `t` costs nothing. -/
structure ItemsIn (t : TermTable) (ss : List SmtSort) where
  items : SlotItems ss
  valid : items.Valid t

namespace ItemsIn

variable {t t' : TermTable} {ss : List SmtSort}

@[inline] def lift (x : ItemsIn t ss) (h : t.Le t') : ItemsIn t' ss := ⟨x.items, x.valid.le h⟩

@[inline] def fst {s : SmtSort} (x : ItemsIn t (s :: ss)) : TmIn t s := ⟨x.items.1.id, x.valid.1⟩

@[inline] def snd {s s' : SmtSort} (x : ItemsIn t (s :: s' :: ss)) : TmIn t s' := ⟨x.items.2.1.id, x.valid.2.1⟩

noncomputable def dens (x : ItemsIn t ss) (M : SolverModel) : List Val := x.items.dens t M

@[simp] theorem dens_lift (x : ItemsIn t ss) (h : t.Le t') (M : SolverModel) : (x.lift h).dens M = x.dens M :=
  SlotItems.dens_le h M x.valid

end ItemsIn

/-- A slot in `t`: its flag and its items. -/
structure SlotIn (t : TermTable) (ss : List SmtSort) where
  flag : TmIn t .bool
  items : ItemsIn t ss

/-- The slot for layers not typed by their table yet. -/
@[inline] def SlotIn.slot {t : TermTable} {ss : List SmtSort} (r : SlotIn t ss) : Slot ss := (r.flag.tm, r.items.items)

namespace G

/-- Each item `if c then` the one of `xs` `else` the one of `ys`. -/
def itemsIte {t : TermTable} (c : TmIn t .bool) : {ss : List SmtSort} → ItemsIn t ss → ItemsIn t ss → Grown t (ItemsIn · ss)
  | [], _, _ => .pure ⟨(), trivial⟩
  | _ :: _, ⟨(a, xs), ha, hx⟩, ⟨(b, ys), hb, hy⟩ =>
    (ite c ⟨a.id, ha⟩ ⟨b.id, hb⟩).bind fun h1 x =>
    (itemsIte (c.lift h1) ⟨xs, hx.le h1⟩ ⟨ys, hy.le h1⟩).bind fun h2 r =>
    .pure ⟨((x.lift h2).tm, r.items), (x.lift h2).valid, r.valid⟩

theorem itemsIte_sat {t : TermTable} (c : TmIn t .bool) (M : SolverModel) : {ss : List SmtSort} → (xs ys : ItemsIn t ss) →
    (itemsIte c xs ys).Sat fun r => r.dens M = if (c.den M).toBool then xs.dens M else ys.dens M
  | [], _, _ => by simp only [itemsIte, Grown.Sat, Grown.pure]; split <;> rfl
  | _ :: _, ⟨(a, xs), ha, hx⟩, ⟨(b, ys), hb, hy⟩ => by
    have ih := itemsIte_sat (c.lift (ite c ⟨a.id, ha⟩ ⟨b.id, hb⟩).le) M ⟨xs, hx.le (ite c ⟨a.id, ha⟩ ⟨b.id, hb⟩).le⟩
      ⟨ys, hy.le (ite c ⟨a.id, ha⟩ ⟨b.id, hb⟩).le⟩
    have hi := ite_den c ⟨a.id, ha⟩ ⟨b.id, hb⟩ M
    simp only [Grown.Sat, ItemsIn.dens, TmIn.den_lift] at ih
    simp only [itemsIte, Grown.Sat, Grown.bind, Grown.pure, ItemsIn.dens, SlotItems.dens, TmIn.tm, TmIn.lift_id]
    rw [ih]
    have e : (ite c ⟨a.id, ha⟩ ⟨b.id, hb⟩).tab.Le (itemsIte (c.lift (ite c ⟨a.id, ha⟩ ⟨b.id, hb⟩).le)
        ⟨xs, hx.le (ite c ⟨a.id, ha⟩ ⟨b.id, hb⟩).le⟩ ⟨ys, hy.le (ite c ⟨a.id, ha⟩ ⟨b.id, hb⟩).le⟩).tab :=
      (itemsIte _ _ _).le
    rw [TermTable.den_le e M (ite c ⟨a.id, ha⟩ ⟨b.id, hb⟩).val.id_lt]
    simp only [Grown.den, TmIn.den] at hi
    rw [hi, SlotItems.dens_le (ite c ⟨a.id, ha⟩ ⟨b.id, hb⟩).le M hx, SlotItems.dens_le (ite c ⟨a.id, ha⟩ ⟨b.id, hb⟩).le M hy]
    by_cases hc : (t.den M c.id).toBool = true <;> simp [TmIn.den, hc]

/-- The fields of `x`, constructor `k` of datatype `dt`, from field `j` on. -/
def sels (dt k : Nat) {t : TermTable} (x : TmIn t (.dt dt)) : (ss : List SmtSort) → Nat → Grown t (ItemsIn · ss)
  | [], _ => .pure ⟨(), trivial⟩
  | s :: ss, j =>
    (sel (s := s) dt k j x).bind fun h1 a =>
    (sels dt k (x.lift h1) ss (j + 1)).bind fun h2 r =>
    .pure ⟨((a.lift h2).tm, r.items), (a.lift h2).valid, r.valid⟩

theorem sels_sat (dt k : Nat) (M : SolverModel) : {t : TermTable} → (x : TmIn t (.dt dt)) → (ss : List SmtSort) →
    (j : Nat) → (sels dt k x ss j).Sat fun r => r.dens M = (List.range' j ss.length).map fun i => M.sel dt k i (x.den M)
  | _, _, [], _ => rfl
  | t, x, s :: ss, j => by
    have ih := sels_sat dt k M (x.lift (sel (s := s) dt k j x).le) ss (j + 1)
    have hs := sel_den (s := s) (k := k) (j := j) x M
    simp only [Grown.Sat, ItemsIn.dens, TmIn.den_lift] at ih
    simp only [sels, Grown.Sat, Grown.bind, Grown.pure, ItemsIn.dens, SlotItems.dens, TmIn.tm, TmIn.lift_id]
    rw [ih, TermTable.den_le (sels dt k (x.lift (sel (s := s) dt k j x).le) ss (j + 1)).le M
      (sel (s := s) dt k j x).val.id_lt]
    simp only [Grown.den, TmIn.den] at hs
    rw [hs, List.length_cons, List.range'_succ, List.map_cons]
    rfl

theorem sels_keeps (dt k : Nat) {t : TermTable} (x : TmIn t (.dt dt)) (ss : List SmtSort) (j : Nat) :
    (sels dt k x ss j).Keeps fun X r =>
      ∀ M, r.items.dens X M = (List.range' j ss.length).map fun i => M.sel dt k i (X.den M x.id) := fun X hX M => by
  rw [SlotItems.dens_le hX M (sels dt k x ss j).val.valid, TmIn.den_at x ((sels dt k x ss j).le.trans hX)]
  exact sels_sat dt k M x ss j

end G

/-- Each slot's flag and items name nodes of their sorts in `t`. -/
def SlotsValid {ss : List SmtSort} (t : TermTable) (S : List (Slot ss)) : Prop := ∀ sl ∈ S, sl.1.Valid t ∧ sl.2.Valid t

theorem SlotsValid.le {ss : List SmtSort} {t t' : TermTable} {S : List (Slot ss)} (h : SlotsValid t S) (hle : t.Le t') :
    SlotsValid t' S :=
  fun sl hs => ⟨(h sl hs).1.le hle, (h sl hs).2.le hle⟩

/-- Slots in `u`: the plain slots with one proof. -/
abbrev SlotsIn (u : TermTable) (ss : List SmtSort) := In (SlotsValid (ss := ss)) u

/-- Values that each stand for a slot, all in the table. -/
abbrev SlotsBy {α : Type} {ss : List SmtSort} (slot : α → Slot ss) :=
  In (α := List α) fun u S => SlotsValid u (S.map slot)

instance {α : Type} {ss : List SmtSort} {slot : α → Slot ss} :
    Stays (α := List α) fun u S => SlotsValid u (S.map slot) := ⟨fun h hle => h.le hle⟩

@[simp] theorem slotsValid_nil {ss : List SmtSort} {t : TermTable} : SlotsValid t ([] : List (Slot ss)) := by
  simp [SlotsValid]

@[simp] theorem slotsValid_cons {ss : List SmtSort} {t : TermTable} {sl : Slot ss} {S : List (Slot ss)} :
    SlotsValid t (sl :: S) ↔ (sl.1.Valid t ∧ sl.2.Valid t) ∧ SlotsValid t S := by
  simp [SlotsValid]

theorem slotsValid_append {ss : List SmtSort} {t : TermTable} {S S' : List (Slot ss)} :
    SlotsValid t (S ++ S') ↔ SlotsValid t S ∧ SlotsValid t S' := by
  simp only [SlotsValid, List.mem_append]
  exact ⟨fun h => ⟨fun sl hs => h sl (.inl hs), fun sl hs => h sl (.inr hs)⟩, fun h sl hs => hs.elim (h.1 sl) (h.2 sl)⟩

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

def slotAt (d dt : Nat) (ss : List SmtSort) {t : TermTable} (s : TmIn t (.dt d)) (m : Nat) : Grown t (SlotIn · ss) :=
  (sel (s := .dt dt) d 0 m s).bind fun _ x =>
  (sel dt 0 0 x).bind fun h1 f =>
  (sels dt 0 (x.lift h1) ss 1).bind fun h2 xs =>
  .pure ⟨f.lift h2, xs⟩

/-- The slots `k ..< k + n` of the collection `s`. -/
def slotsFrom (d dt : Nat) (ss : List SmtSort) {t : TermTable} (s : TmIn t (.dt d)) : Nat → Nat → Grown t (SlotsIn · ss)
  | _, 0 => .pure ⟨[], slotsValid_nil⟩
  | k, n + 1 =>
    (slotAt d dt ss s k).bind fun h1 sl =>
    -- Read before the rest, which must not find the table still referenced.
    let b := sl.slot
    (slotsFrom d dt ss (s.lift h1) (k + 1) n).bind fun h2 S =>
    .pure ⟨b :: S.val, slotsValid_cons.2 ⟨⟨sl.flag.valid.le h2, sl.items.valid.le h2⟩, S.valid⟩⟩

def slotsOf (d dt n : Nat) (ss : List SmtSort) {t : TermTable} (s : TmIn t (.dt d)) : Grown t (SlotsIn · ss) :=
  slotsFrom d dt ss s 0 n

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

theorem _root_.Tazuna.Smt.G.slotAt_keeps {d dt : Nat} (s : TmIn st (.dt d)) (m : Nat) :
    (G.slotAt d dt ss s m).Keeps fun X sl => ∀ M b vs,
      M.sel d 0 m (X.den M s.id) = .ctor dt 0 (.bool b :: vs) → vs.length = ss.length →
      X.den M sl.flag.id = .bool b ∧ sl.items.items.dens X M = vs := by
  unfold G.slotAt
  refine Grown.Keeps.bind (G.sel_keeps _) fun _ x hx => ?_
  refine Grown.Keeps.bind (G.sel_keeps _) fun h1 f hf => ?_
  refine Grown.Keeps.bind (G.sels_keeps _ _ _ _ _) fun h2 xs hxs X hX M b vs he hl => ?_
  have ex := hx X (by le_chain) M
  rw [he] at ex
  refine ⟨((hf X (by le_chain) M).trans (by rw [ex]; simp [SolverModel.sel])), ?_⟩
  refine (hxs X hX M).trans ?_
  rw [TmIn.lift_id, ex, sels_ctor M 1 ss.length (by simp [hl]; omega)]
  rfl

theorem _root_.Tazuna.Smt.G.slotsFrom_keeps {d dt : Nat} : (n : Nat) → {st : TermTable} → (s : TmIn st (.dt d)) →
    (k : Nat) → (G.slotsFrom d dt ss s k n).Keeps fun X S => S.val.length = n ∧
      ∀ M (sv : List (Bool × List Val)), sv.length = n → (∀ i (h : i < sv.length),
        M.sel d 0 (k + i) (X.den M s.id) = .ctor dt 0 (.bool sv[i].1 :: sv[i].2)) →
      (∀ p ∈ sv, p.2.length = ss.length) → SlotsDen X M S.val sv
  | 0, _, _, _ => fun _ _ => ⟨rfl, fun M sv hl _ _ => by rw [List.length_eq_zero_iff.1 hl]; trivial⟩
  | n + 1, _, s, k => by
    unfold G.slotsFrom
    refine Grown.Keeps.bind (G.slotAt_keeps _ _) fun h1 sl hsl => ?_
    refine Grown.Keeps.bind (G.slotsFrom_keeps n _ _) fun h2 S hS X hX => ⟨?_, fun M sv hl hi hw => ?_⟩
    · exact congrArg (· + 1) (hS X hX).1
    match sv, hl with
    | p :: sv, hl =>
      have e := hsl X (by le_chain) M p.1 p.2 (by have := hi 0 (by simp); simpa using this) (hw p (by simp))
      exact ⟨e.1, e.2, (hS X hX).2 M sv (by simpa using hl) (fun i h => by
        have := hi (i + 1) (by simp; omega); rw [show k + (i + 1) = k + 1 + i by omega] at this; simpa using this)
        fun q hq => hw q (by simp [hq])⟩

theorem _root_.Tazuna.Smt.G.slotsOf_keeps {d dt n : Nat} (s : TmIn st (.dt d)) :
    (G.slotsOf d dt n ss s).Keeps fun X S => S.val.length = n ∧ ∀ M sv,
      X.den M s.id = slotsVal d dt sv → sv.length = n → (∀ p ∈ sv, p.2.length = ss.length) → SlotsDen X M S.val sv :=
  (G.slotsFrom_keeps n s 0).mono fun _ _ h => ⟨h.1, fun M sv hsv hl hw =>
    h.2 M sv hl (fun i hi => by simp [hsv, slotsVal, SolverModel.sel, hi]) hw⟩

/-- `S'` is `S` with each flag also requiring `f`. -/
abbrev Gated (X : TermTable) (f : Tm .bool) (S S' : List (Slot ss)) : Prop :=
  Forall2 (fun sl sl' => sl'.2 = sl.2 ∧ ∀ M, X.den M sl'.1.id = .bool ((X.den M f.id).toBool && (X.den M sl.1.id).toBool))
    S S'

/-- `x`'s slot is in `t`. -/
def SlotOf {α : Type} {ss : List SmtSort} (slot : α → Slot ss) (t : TermTable) (x : α) : Prop :=
  (slot x).1.Valid t ∧ (slot x).2.Valid t

instance {α : Type} {ss : List SmtSort} {slot : α → Slot ss} : Stays (SlotOf slot) :=
  ⟨fun h hle => ⟨h.1.le hle, h.2.le hle⟩⟩

/-- `S` with the flag of each one's slot also requiring `f`. -/
def G.gate {α : Type} {ss : List SmtSort} (slot : α → Slot ss) (set : α → Tm .bool → α)
    (hset : ∀ s g, slot (set s g) = (g, (slot s).2)) {t : TermTable} (f : TmIn t .bool)
    (S : SlotsBy slot t) : Grown t (SlotsBy slot) :=
  (G.mapT (F := In (SlotOf slot)) (fun y => y) S.val fun hle s hs =>
      have hv := S.valid _ (List.mem_map_of_mem hs)
      (G.and (f.lift hle) ⟨(slot s).1.id, hv.1.le hle⟩).bind fun h1 g =>
      .pure ⟨set s g.tm, by unfold SlotOf; rw [hset]; exact ⟨g.valid, hv.2.le (hle.trans h1)⟩⟩).bind fun _ r =>
  .pure ⟨r.val, List.forall_mem_map.2 r.valid⟩

theorem G.gate_keeps {α : Type} {ss : List SmtSort} (slot : α → Slot ss) (set : α → Tm .bool → α)
    (hset : ∀ s g, slot (set s g) = (g, (slot s).2)) {t : TermTable} (f : TmIn t .bool)
    (S : SlotsBy slot t) :
    (G.gate slot set hset f S).Keeps fun X r => Gated X f.tm (S.val.map slot) (r.val.map slot) := by
  unfold G.gate
  refine Grown.Keeps.bind (G.mapT_keeps (R := fun s X s' => (slot s').2 = (slot s).2 ∧ ∀ M,
    X.den M (slot s').1.id = .bool ((X.den M f.id).toBool && (X.den M (slot s).1.id).toBool)) _ _ ?_)
    fun _ r hr X hX => Ir.forall2_map2 (f := slot) (g := slot) (fun _ _ h => h) (hr X hX)
  intro s hs u hle
  refine Grown.Keeps.bind (G.and_keeps _ _) fun h1 g hg X hX => ?_
  dsimp only [Grown.pure]
  rw [hset]
  exact ⟨rfl, fun M => hg X hX M⟩

private theorem slotTerms_valid {dt : Nat} {T : TermTable} : {S : List (Slot ss)} → {xs : List (Σ s, Tm s)} →
    Forall2 (fun sl r => r.2.Valid T ∧ r.1 = .dt dt ∧ ∀ M,
      T.den M r.2.id = .ctor dt 0 (T.den M sl.1.id :: sl.2.dens T M)) S xs → T.AllValid xs
  | [], [], _ => by simp [AllValid]
  | _ :: _, _ :: _, ⟨h, hs⟩ => by
    simp only [AllValid, List.mem_cons, forall_eq_or_imp]
    exact ⟨h.1, slotTerms_valid hs⟩

private theorem slotTerms_dens {dt : Nat} {T : TermTable} {M : SolverModel} : {S : List (Slot ss)} →
    {xs : List (Σ s, Tm s)} → Forall2 (fun sl r => r.2.Valid T ∧ r.1 = .dt dt ∧ ∀ M,
      T.den M r.2.id = .ctor dt 0 (T.den M sl.1.id :: sl.2.dens T M)) S xs →
    {sv : List (Bool × List Val)} → SlotsDen T M S sv →
    T.dens M xs = sv.map fun (b, vs) => .ctor dt 0 (.bool b :: vs)
  | [], [], _, [], _ => rfl
  | _ :: _, _ :: _, ⟨h, hs⟩, (_, _) :: _, ⟨hf, hx, hS⟩ => by
    simp only [TermTable.dens, List.map_cons] at *
    rw [h.2.2 M, hf, hx]
    exact congrArg _ (slotTerms_dens hs hS)

/-- `insertSlots`' meaning on values: what inserting `xv` into the slots `sv` gives. -/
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

/-- Each slot's `q` valid in `t`, `qs` as long as the slots. -/
def QsValid {s : SmtSort} (t : TermTable) (qs : List (Tm s)) : Prop := ∀ q ∈ qs, q.Valid t

theorem QsValid.le {s : SmtSort} {t t' : TermTable} {qs : List (Tm s)} (h : QsValid t qs) (hle : t.Le t') :
    QsValid t' qs :=
  fun q hq => (h q hq).le hle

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
    {S : List (Slot ss)} → {qs : List (Tm s)} → SlotsValid t S → QsValid t qs → SlotsValid t (mapSlots N S qs)
  | [], _, _, _ => by simp [mapSlots]
  | _ :: _, [], _, _ => by simp [mapSlots]
  | (f, xs) :: S, q :: qs, hS, hq => by
    have hS' := slotsValid_cons.1 hS
    simp only [mapSlots, List.zipWith_cons_cons, slotsValid_cons]
    exact ⟨⟨hS'.1.1, hN xs q hS'.1.2 (hq q List.mem_cons_self)⟩,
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
