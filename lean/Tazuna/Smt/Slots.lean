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

/-- Each item `if c then` the one of `xs` `else` the one of `ys`. -/
def ite (c : Tm .bool) : {ss : List SmtSort} → SlotItems ss → SlotItems ss → B (SlotItems ss)
  | [], _, _ => pure ()
  | _ :: _, (a, xs), (b, ys) => do
    let x ← B.ite c a b
    let r ← ite c xs ys
    pure (x, r)

/-- The fields of `x`, constructor `k` of datatype `dt`, from field `j` on. -/
def sels (dt k : Nat) (x : Tm (.dt dt)) : (ss : List SmtSort) → Nat → B (SlotItems ss)
  | [], _ => pure ()
  | s :: ss, j => do
    let a ← (B.sel dt k j x : B (Tm s))
    let r ← sels dt k x ss (j + 1)
    pure (a, r)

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

theorem SlotItems.ite_made {c : Tm .bool} : {st : TermTable} → c.Valid st → {ss : List SmtSort} →
    {xs ys : SlotItems ss} → xs.Valid st → ys.Valid st →
    Made st (SlotItems.ite c xs ys st) fun T r =>
      r.Valid T ∧ ∀ M, r.dens T M = if (T.den M c.id).toBool then xs.dens T M else ys.dens T M
  | _, _, [], _, _, _, _ => Made.pure' fun _ _ => ⟨trivial, fun M => by split <;> rfl⟩
  | st, hc, _ :: _, (a, xs), (b, ys), ⟨ha, hx⟩, ⟨hb, hy⟩ => by
    simp only [SlotItems.ite]
    refine Made.bind' (B.ite_made hc ha hb) fun x st1 h1 hxm => ?_
    refine Made.bind' (SlotItems.ite_made (hc.le h1) (hx.le h1) (hy.le h1)) fun r st2 h2 hr => ?_
    refine Made.pure' fun T hT => ⟨⟨(hxm T (h2.trans hT)).1, (hr T hT).1⟩, fun M => ?_⟩
    simp only [SlotItems.dens, (hxm T (h2.trans hT)).2 M, (hr T hT).2 M]
    split <;> rfl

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

/-- `G.slotsOf` for the expression encoder, until it is typed. -/
@[irreducible] def slotsOf (d dt n : Nat) (ss : List SmtSort) (s : Tm (.dt d)) : B (List (Slot ss)) :=
  B.typed s (G.slotsOf d dt n ss) In.val (pure [])

/-- The slots `S`, each flag also requiring `f`. -/
def gateSlots {ss : List SmtSort} (f : Tm .bool) (S : List (Slot ss)) : B (List (Slot ss)) :=
  B.mapL (fun sl => do pure ((← B.and f sl.1), sl.2)) S

def slotTerm {ss : List SmtSort} (dt : Nat) (sl : Slot ss) : B (Σ s, Tm s) := do
  pure ⟨.dt dt, ← B.ctor dt 0 (⟨.bool, sl.1⟩ :: sl.2.sigmas)⟩

def slotsTerm {ss : List SmtSort} (d dt : Nat) (S : List (Slot ss)) : B (Tm (.dt d)) := do
  B.ctor d 0 (← B.mapL (slotTerm dt) S)

/-- The slots with `x` in the first free one, after the pending flag `p` (whether `x` still waits for a slot); the
second result is whether it still waits after the last slot. Each slot's flag holds every earlier slot's, and its
`here` guards every item. -/
def insertSlots {ss : List SmtSort} (x : SlotItems ss) : Tm .bool → List (Slot ss) → B (List (Slot ss) × Tm .bool)
  | p, [] => pure ([], p)
  | p, (f, ys) :: S => do
    let here ← B.and p (← B.not f)
    let (S', p') ← insertSlots x (← B.and p f) S
    pure ((← B.or f here, ← SlotItems.ite here x ys) :: S', p')

/-- The slots `T` with the items of each occupied slot of `S` in the first free slot in turn, read again from the
collection after each insertion; the second result is that each found one. -/
def moveAll {ss : List SmtSort} (d dt : Nat) : List (Slot ss) → List (Slot ss) → B (List (Slot ss) × Tm .bool)
  | T, [] => do pure (T, ← B.lit true)
  | T, (f, xs) :: S => do
    let (T', p) ← insertSlots xs f T
    let T2 ← slotsOf d dt T'.length ss (← slotsTerm d dt T')
    let (T'', c) ← moveAll d dt T2 S
    pure (T'', ← B.and (← B.not p) c)

/-- The slots `S` carried into `n` slots of the collection datatype `d`: padded with free slots holding `dflt` when
they fit, else moved one by one into `n` free slots, with the condition that the occupied ones fit. -/
def resizeSlots {ss : List SmtSort} (d dt : Nat) (dflt : SlotItems ss) (n : Nat) (S : List (Slot ss)) :
    B (List (Slot ss) × Tm .bool) := do
  let ff ← B.lit false
  if S.length ≤ n then pure (S ++ List.replicate (n - S.length) (ff, dflt), ← B.lit true)
  else moveAll d dt (List.replicate n (ff, dflt)) S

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

theorem slotsOf_made {d dt n : Nat} {s : Tm (.dt d)} (hs : s.Valid st) :
    Made st (slotsOf d dt n ss s st) fun T S => SlotsValid T S ∧ S.length = n ∧ ∀ M sv,
      T.den M s.id = slotsVal d dt sv → sv.length = n → (∀ p ∈ sv, p.2.length = ss.length) → SlotsDen T M S sv := by
  unfold slotsOf
  exact B.typed_made hs fun T hT => ⟨(G.slotsOf d dt n ss _).val.valid.le hT, G.slotsOf_keeps (⟨s.id, hs⟩ : TmIn st _) T hT⟩

theorem slotsValid_of_forall2 {α : Type} {R : α → Slot ss → Prop} (h : ∀ x sl, R x sl → sl.1.Valid T ∧ sl.2.Valid T) :
    {xs : List α} → {S : List (Slot ss)} → Forall2 R xs S → SlotsValid T S
  | [], [], _ => slotsValid_nil
  | _ :: _, _ :: _, ⟨hr, hs⟩ => slotsValid_cons.2 ⟨h _ _ hr, slotsValid_of_forall2 h hs⟩

theorem gateSlots_made {f : Tm .bool} (hf : f.Valid st) {S : List (Slot ss)} (hS : SlotsValid st S) :
    Made st (gateSlots f S st) fun T S' => SlotsValid T S' ∧ Forall2 (fun sl sl' => sl'.2 = sl.2 ∧ ∀ M,
      T.den M sl'.1.id = .bool ((T.den M f.id).toBool && (T.den M sl.1.id).toBool)) S S' := by
  refine (B.mapL_made (st0 := st) (P := fun sl T sl' => (sl'.1.Valid T ∧ sl'.2.Valid T) ∧ sl'.2 = sl.2 ∧ ∀ M,
      T.den M sl'.1.id = .bool ((T.den M f.id).toBool && (T.den M sl.1.id).toBool)) (Le.refl _) S
    fun sl hsl st' h' => ?_).mono fun T S' _ h =>
      ⟨slotsValid_of_forall2 (fun _ _ h => h.1) h, Ir.forall2_imp (fun _ _ h => h.2) h⟩
  exact Made.bind' (B.and_made (hf.le h') ((hS sl hsl).1.le h')) fun g st1 h1 hg => Made.pure' fun T hT =>
    ⟨⟨(hg T hT).1, (hS sl hsl).2.le (h'.trans (h1.trans hT))⟩, rfl, (hg T hT).2⟩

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

theorem slotTerm_made {dt : Nat} {sl : Slot ss} (hsl : sl.1.Valid st ∧ sl.2.Valid st) :
    Made st (slotTerm dt sl st) fun T r => r.2.Valid T ∧ r.1 = .dt dt ∧ ∀ M,
      T.den M r.2.id = .ctor dt 0 (T.den M sl.1.id :: sl.2.dens T M) := by
  simp only [slotTerm]
  have ha : st.AllValid (⟨.bool, sl.1⟩ :: sl.2.sigmas) := by
    simp only [AllValid, List.mem_cons, forall_eq_or_imp]
    exact ⟨hsl.1, SlotItems.allValid_sigmas hsl.2⟩
  refine Made.bind' (B.ctor_made (d := dt) (k := 0) ha) fun c st1 h1 hc => Made.pure' fun T hT =>
    ⟨(hc T hT).1, rfl, fun M => by rw [(hc T hT).2 M]; simp [TermTable.dens]⟩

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

theorem slotsTerm_made {d dt : Nat} {S : List (Slot ss)} (hS : SlotsValid st S) :
    Made st (slotsTerm d dt S st) fun T r => r.Valid T ∧ ∀ M sv, SlotsDen T M S sv → T.den M r.id = slotsVal d dt sv := by
  simp only [slotsTerm]
  refine Made.bind' (B.mapL_made (st0 := st) (P := fun sl T r => r.2.Valid T ∧ r.1 = .dt dt ∧ ∀ M,
      T.den M r.2.id = .ctor dt 0 (T.den M sl.1.id :: sl.2.dens T M)) (Le.refl _) S
    fun sl hsl st' h' => slotTerm_made ⟨(hS sl hsl).1.le h', (hS sl hsl).2.le h'⟩) fun xs st1 h1 hxs => ?_
  have hm := B.ctor_made (d := d) (k := 0) (slotTerms_valid (hxs _ (Le.refl _)))
  refine hm.mono fun T c hT hc => ⟨hc.1, fun M sv hsv => ?_⟩
  rw [hc.2 M, slotsVal, slotTerms_dens (hxs T (hm.le.trans hT)) hsv]

/-- `insertSlots`' meaning on values: what inserting `xv` into the slots `sv` gives. -/
def insertVals (xv : List Val) : Bool → List (Bool × List Val) → List (Bool × List Val) × Bool
  | p, [] => ([], p)
  | p, (b, vs) :: sv =>
    let here := p && !b
    let (sv', p') := insertVals xv (p && b) sv
    ((b || here, if here then xv else vs) :: sv', p')

theorem insertSlots_made {x : SlotItems ss} : {st : TermTable} → x.Valid st → {p : Tm .bool} → p.Valid st →
    {S : List (Slot ss)} → SlotsValid st S →
    Made st (insertSlots x p S st) fun T r => SlotsValid T r.1 ∧ r.2.Valid T ∧ r.1.length = S.length ∧
      ∀ M sv pb, T.den M p.id = .bool pb → SlotsDen T M S sv →
        SlotsDen T M r.1 (insertVals (x.dens T M) pb sv).1 ∧ T.den M r.2.id = .bool (insertVals (x.dens T M) pb sv).2
  | _, _, _, hp, [], _ => Made.pure' fun T hT => ⟨slotsValid_nil, hp.le hT, rfl, fun M sv pb hpb hS => by
      match sv, hS with
      | [], _ => exact ⟨trivial, hpb⟩⟩
  | st, hx, p, hp, (f, ys) :: S, hS => by
    have hS' := slotsValid_cons.1 hS
    simp only [insertSlots]
    refine Made.bind' (B.not_made hS'.1.1) fun nf st1 h1 hnf => ?_
    refine Made.bind' (B.and_made (hp.le h1) (hnf _ (Le.refl _)).1) fun here st2 h2 hhere => ?_
    have l2 := h1.trans h2
    refine Made.bind' (B.and_made (hp.le l2) (hS'.1.1.le l2)) fun pf st3 h3 hpf => ?_
    have l3 := l2.trans h3
    refine Made.bind' (insertSlots_made (hx.le l3) (hpf _ (Le.refl _)).1 (hS'.2.le l3)) fun r st4 h4 hr => ?_
    obtain ⟨S', p'⟩ := r
    dsimp only
    have l4 := l3.trans h4
    refine Made.bind' (B.or_made (hS'.1.1.le l4) ((hhere _ (h3.trans h4)).1)) fun o st5 h5 ho => ?_
    refine Made.bind' (SlotItems.ite_made ((hhere _ (h3.trans h4)).1.le h5) (hx.le (l4.trans h5))
      (hS'.1.2.le (l4.trans h5))) fun it st6 h6 hit => Made.pure' fun T hT => ?_
    have hr' := hr T (h5.trans (h6.trans hT))
    refine ⟨slotsValid_cons.2 ⟨⟨(ho T (h6.trans hT)).1, (hit T hT).1⟩, hr'.1⟩, hr'.2.1, by simp [hr'.2.2.1],
      fun M sv pb hpb hSd => ?_⟩
    match sv, hSd with
    | (b, vs) :: sv, ⟨hf, hy, hSd⟩ =>
      have L3 : st3.Le T := h4.trans (h5.trans (h6.trans hT))
      have L2 : st2.Le T := h3.trans L3
      have e1 : T.den M nf.id = .bool !b := by rw [(hnf T (h2.trans L2)).2 M, hf]; rfl
      have e2 : T.den M here.id = .bool (pb && !b) := by rw [(hhere T L2).2 M, hpb, e1]; rfl
      have e3 : T.den M pf.id = .bool (pb && b) := by rw [(hpf T L3).2 M, hpb, hf]; rfl
      obtain ⟨r1, r2⟩ := hr'.2.2.2 M sv (pb && b) e3 hSd
      simp only [insertVals]
      generalize insertVals (x.dens T M) (pb && b) sv = q at r1 r2
      obtain ⟨sv', p''⟩ := q
      refine ⟨⟨?_, ?_, r1⟩, r2⟩
      · rw [(ho T (h6.trans hT)).2 M, hf, e2]; rfl
      · rw [(hit T hT).2 M, e2, hy]; rfl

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

/-- `1` where `f` holds, else `0`. -/
def oneIf (f : Tm .bool) : B (Tm .int) := do B.ite f (← B.int 1) (← B.int 0)

def sizeT : List (Slot ss) → B (Tm .int)
  | [] => B.int 0
  | (f, _) :: S => do B.add (← oneIf f) (← sizeT S)

def countT : List (Slot ss) → List (Tm .bool) → B (Tm .int)
  | (f, _) :: S, q :: qs => do B.add (← oneIf (← B.and f q)) (← countT S qs)
  | _, _ => B.int 0

def guardsT (S : List (Slot ss)) (cs : List (Tm .bool)) : B (Tm .bool) := do
  B.allT (← (List.zipWith (fun (f, _) c => (f, c)) S cs).mapM fun (f, c) => do B.or (← B.not f) c)

def anySlotT : List (Slot ss) → List (Tm .bool) → B (Tm .bool)
  | (f, _) :: S, q :: qs => do B.or (← B.and f q) (← anySlotT S qs)
  | _, _ => B.lit false

/-- Each occupied slot's `q` holds. -/
def allSlotT : List (Slot ss) → List (Tm .bool) → B (Tm .bool)
  | (f, _) :: S, q :: qs => do B.and (← B.or (← B.not f) q) (← allSlotT S qs)
  | _, _ => B.lit true

def filterSlots : List (Slot ss) → List (Tm .bool) → B (List (Slot ss))
  | (f, xs) :: S, q :: qs => do pure ((← B.and f q, xs) :: (← filterSlots S qs))
  | _, _ => pure []

def sumSlotT : List (Slot ss) → List (Tm .int) → B (Tm .int)
  | (f, _) :: S, q :: qs => do B.add (← B.ite f q (← B.int 0)) (← sumSlotT S qs)
  | _, _ => B.int 0

/-- The first `r` whose `f` and `h` hold, else `dflt`. -/
def pickT {s : SmtSort} (dflt : Tm s) : List (Tm .bool × Tm .bool × Tm s) → B (Tm s)
  | [] => pure dflt
  | (f, h, r) :: rest => do B.ite (← B.and f h) r (← pickT dflt rest)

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

theorem oneIf_made {f : Tm .bool} (hf : f.Valid st) :
    Made st (oneIf f st) fun T r =>
      r.Valid T ∧ ∀ M, T.den M r.id = .int (if (T.den M f.id).toBool then 1 else 0) := by
  simp only [oneIf]
  refine Made.bind' (B.int_made 1) fun one st1 h1 hone => Made.bind' (B.int_made 0) fun zero st2 h2 hzero => ?_
  refine (B.ite_made (hf.le (h1.trans h2)) ((hone _ h2).1) ((hzero _ (Le.refl _)).1)).mono fun T r hT hr =>
    ⟨hr.1, fun M => ?_⟩
  have L := Made.le (B.ite_made (hf.le (h1.trans h2)) ((hone _ h2).1) ((hzero _ (Le.refl _)).1))
  rw [hr.2 M, (hone T (h2.trans (L.trans hT))).2 M, (hzero T (L.trans hT)).2 M]
  split <;> simp_all

theorem sizeT_made : {st : TermTable} → {S : List (Slot ss)} → SlotsValid st S →
    Made st (sizeT S st) fun T r => r.Valid T ∧ ∀ M sv, SlotsDen T M S sv → T.den M r.id = .int (occupied sv).length
  | _, [], _ => (B.int_made 0).mono fun T r _ h => ⟨h.1, fun M sv hS => by
      match sv, hS with
      | [], _ => rw [h.2 M]; rfl⟩
  | st, (f, xs) :: S, hS => by
    have hS' := slotsValid_cons.1 hS
    simp only [sizeT]
    refine Made.bind' (oneIf_made hS'.1.1) fun x st1 h1 hx => ?_
    refine Made.bind' (sizeT_made (hS'.2.le h1)) fun r st2 h2 hr => ?_
    refine (B.add_made ((hx _ h2).1) (hr _ (Le.refl _)).1).mono fun T y hT hy => ⟨hy.1, fun M sv hSd => ?_⟩
    match sv, hSd with
    | (b, vs) :: sv, ⟨hf, _, hSd⟩ =>
      have L := Made.le (B.add_made ((hx _ h2).1) (hr _ (Le.refl _)).1)
      rw [hy.2 M, (hx T (h2.trans (L.trans hT))).2 M, (hr T (L.trans hT)).2 M sv hSd, hf]
      (cases b <;> simp [occupied, Val.toInt, Val.toBool]); omega

theorem alignedV_nil_left {s : SmtSort} {V : α → Val → Prop} {T : TermTable} {M : SolverModel} {qs : List (Tm s)}
    {sv : List (Bool × List Val)} {ys : List α} (h : AlignedV (ss := ss) T M E V [] qs sv ys) : ys = [] := by
  match qs, sv, ys, h with
  | [], [], [], _ => rfl

theorem alignedV_nil_right {s : SmtSort} {V : α → Val → Prop} {T : TermTable} {M : SolverModel} {S : List (Slot ss)}
    {sv : List (Bool × List Val)} {ys : List α} (h : AlignedV (s := s) T M E V S [] sv ys) : ys = [] := by
  match S, sv, ys, h with
  | [], [], [], _ => rfl

theorem countT_made : {st : TermTable} → {S : List (Slot ss)} → {qs : List (Tm .bool)} → SlotsValid st S →
    QsValid st qs → Made st (countT S qs st) fun T r => r.Valid T ∧
      ∀ M sv ys, Aligned T M E P S qs sv ys → T.den M r.id = .int (ys.filter P).length
  | st, (f, xs) :: S, q :: qs, hS, hq => by
    have hS' := slotsValid_cons.1 hS
    simp only [countT]
    refine Made.bind' (B.and_made hS'.1.1 (hq q List.mem_cons_self)) fun c st1 h1 hc => ?_
    refine Made.bind' (oneIf_made (hc _ (Le.refl _)).1) fun x st2 h2 hx => ?_
    have l2 := h1.trans h2
    refine Made.bind' (countT_made (hS'.2.le l2) (QsValid.le (fun q' h' => hq q' (List.mem_cons_of_mem _ h')) l2))
      fun r st3 h3 hr => ?_
    have hm := B.add_made ((hx _ h3).1) (hr _ (Le.refl _)).1
    refine hm.mono fun T y hT hy => ⟨hy.1, fun M sv ys hA => ?_⟩
    have L := hm.le.trans hT
    rw [hy.2 M, (hx T (h3.trans L)).2 M, (hc T (h2.trans (h3.trans L))).2 M]
    match sv, ys, hA with
    | (false, vs) :: sv, ys, ⟨hf, _, hA⟩ => rw [(hr T L).2 M sv ys hA, hf]; simp [Val.toInt, Val.toBool]
    | (true, vs) :: sv, y :: ys, ⟨hf, _, _, hqy, hA⟩ =>
      rw [(hr T L).2 M sv ys hA, hf, hqy]
      (cases hP : P y <;> simp [hP, Val.toInt, Val.toBool]); omega
  | _, [], _, _, _ => (B.int_made 0).mono fun T r _ h => ⟨h.1, fun M sv ys hA => by
      rw [h.2 M, alignedV_nil_left hA]; rfl⟩
  | _, _ :: _, [], _, _ => (B.int_made 0).mono fun T r _ h => ⟨h.1, fun M sv ys hA => by
      rw [h.2 M, alignedV_nil_right hA]; rfl⟩

theorem anySlotT_made : {st : TermTable} → {S : List (Slot ss)} → {qs : List (Tm .bool)} → SlotsValid st S →
    QsValid st qs → Made st (anySlotT S qs st) fun T r => r.Valid T ∧
      ∀ M sv ys, Aligned T M E P S qs sv ys → T.den M r.id = .bool (ys.any P)
  | st, (f, xs) :: S, q :: qs, hS, hq => by
    have hS' := slotsValid_cons.1 hS
    simp only [anySlotT]
    refine Made.bind' (B.and_made hS'.1.1 (hq q List.mem_cons_self)) fun c st1 h1 hc => ?_
    refine Made.bind' (anySlotT_made (hS'.2.le h1) (QsValid.le (fun q' h' => hq q' (List.mem_cons_of_mem _ h')) h1))
      fun r st2 h2 hr => ?_
    have hm := B.or_made ((hc _ h2).1) (hr _ (Le.refl _)).1
    refine hm.mono fun T y hT hy => ⟨hy.1, fun M sv ys hA => ?_⟩
    have L := hm.le.trans hT
    rw [hy.2 M, (hc T (h2.trans L)).2 M]
    match sv, ys, hA with
    | (false, vs) :: sv, ys, ⟨hf, _, hA⟩ => rw [(hr T L).2 M sv ys hA, hf]; simp [Val.toBool]
    | (true, vs) :: sv, y :: ys, ⟨hf, _, _, hqy, hA⟩ => rw [(hr T L).2 M sv ys hA, hf, hqy]; simp [Val.toBool]
  | _, [], _, _, _ => (B.lit_made false).mono fun T r _ h => ⟨h.1, fun M sv ys hA => by
      rw [h.2 M, alignedV_nil_left hA]; rfl⟩
  | _, _ :: _, [], _, _ => (B.lit_made false).mono fun T r _ h => ⟨h.1, fun M sv ys hA => by
      rw [h.2 M, alignedV_nil_right hA]; rfl⟩

theorem allSlotT_made : {st : TermTable} → {S : List (Slot ss)} → {qs : List (Tm .bool)} → SlotsValid st S →
    QsValid st qs → Made st (allSlotT S qs st) fun T r => r.Valid T ∧ ∀ M,
      (T.Holds M r ↔ GuardsHold T M S qs) ∧ ∀ sv ys, Aligned T M E P S qs sv ys → T.den M r.id = .bool (ys.all P)
  | st, (f, xs) :: S, q :: qs, hS, hq => by
    have hS' := slotsValid_cons.1 hS
    simp only [allSlotT]
    refine Made.bind' (B.not_made hS'.1.1) fun nf st1 h1 hnf => ?_
    refine Made.bind' (B.or_made (hnf _ (Le.refl _)).1 ((hq q List.mem_cons_self).le h1)) fun c st2 h2 hc => ?_
    have l2 := h1.trans h2
    refine Made.bind' (allSlotT_made (hS'.2.le l2) (QsValid.le (fun q' h' => hq q' (List.mem_cons_of_mem _ h')) l2))
      fun r st3 h3 hr => ?_
    have hm := B.and_made ((hc _ h3).1) (hr _ (Le.refl _)).1
    refine hm.mono fun T y hT hy => ⟨hy.1, fun M => ?_⟩
    have L := hm.le.trans hT
    have ec : T.den M c.id = .bool (!(T.den M f.id).toBool || (T.den M q.id).toBool) := by
      rw [(hc T (h3.trans L)).2 M, (hnf T (h2.trans (h3.trans L))).2 M]; rfl
    refine ⟨?_, fun sv ys hA => ?_⟩
    · have e2 := ((hr T L).2 M).1
      simp only [TermTable.Holds] at e2
      simp only [TermTable.Holds, hy.2 M, ec, GuardsHold, toBool_bool, Bool.and_eq_true, ← e2]
      refine and_congr ?_ Iff.rfl
      cases (T.den M f.id).toBool <;> cases (T.den M q.id).toBool <;> simp
    · rw [hy.2 M, ec]
      match sv, ys, hA with
      | (false, vs) :: sv, ys, ⟨hf, _, hA⟩ => rw [((hr T L).2 M).2 sv ys hA, hf]; simp [Val.toBool]
      | (true, vs) :: sv, y :: ys, ⟨hf, _, _, hqy, hA⟩ =>
        rw [((hr T L).2 M).2 sv ys hA, hf, hqy]; simp [Val.toBool]
  | _, [], _, _, _ => (B.lit_made true).mono fun T r _ h => ⟨h.1, fun M =>
      ⟨by simp [TermTable.Holds, h.2 M, Val.toBool, GuardsHold], fun sv ys hA => by
        rw [h.2 M, alignedV_nil_left hA]; rfl⟩⟩
  | _, _ :: _, [], _, _ => (B.lit_made true).mono fun T r _ h => ⟨h.1, fun M =>
      ⟨by simp [TermTable.Holds, h.2 M, Val.toBool, GuardsHold], fun sv ys hA => by
        rw [h.2 M, alignedV_nil_right hA]; rfl⟩⟩

theorem mem_zipWith_of {α β γ : Type} {f : α → β → γ} {c : γ} : {as : List α} → {bs : List β} →
    c ∈ List.zipWith f as bs → ∃ a ∈ as, ∃ b ∈ bs, c = f a b
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl⟩
    · obtain ⟨a', ha, b', hb, e⟩ := mem_zipWith_of h
      exact ⟨a', List.mem_cons_of_mem _ ha, b', List.mem_cons_of_mem _ hb, e⟩


theorem filterSlots_made : {st : TermTable} → {S : List (Slot ss)} → {qs : List (Tm .bool)} → SlotsValid st S →
    QsValid st qs → Made st (filterSlots S qs st) fun T S' => SlotsValid T S' ∧ ∀ M sv ys,
      Aligned T M E P S qs sv ys → ∃ sv', SlotsDen T M S' sv' ∧ Holds2 E (ys.filter P) sv' ∧ sv'.map (·.2) = sv.map (·.2)
  | st, (f, xs) :: S, q :: qs, hS, hq => by
    have hS' := slotsValid_cons.1 hS
    simp only [filterSlots]
    refine Made.bind' (B.and_made hS'.1.1 (hq q List.mem_cons_self)) fun c st1 h1 hc => ?_
    refine Made.bind' (filterSlots_made (hS'.2.le h1) (QsValid.le (fun q' h' => hq q' (List.mem_cons_of_mem _ h')) h1))
      fun r st2 h2 hr => Made.pure' fun T hT => ⟨slotsValid_cons.2 ⟨⟨(hc T (h2.trans hT)).1,
        hS'.1.2.le (h1.trans (h2.trans hT))⟩, (hr T hT).1⟩, fun M sv ys hA => ?_⟩
    have ec := (hc T (h2.trans hT)).2 M
    match sv, ys, hA with
    | (false, vs) :: sv, ys, ⟨hf, hx, hA⟩ =>
      obtain ⟨sv', h1', h2', h3'⟩ := (hr T hT).2 M sv ys hA
      exact ⟨(false, vs) :: sv', ⟨by rw [ec, hf]; rfl, hx, h1'⟩, by simpa [Holds2, occupied] using h2',
        by simp [h3']⟩
    | (true, vs) :: sv, y :: ys, ⟨hf, hx, he, hqy, hA⟩ =>
      obtain ⟨sv', h1', h2', h3'⟩ := (hr T hT).2 M sv ys hA
      refine ⟨(P y, vs) :: sv', ⟨by rw [ec, hf, hqy]; rfl, hx, h1'⟩, ?_, by simp [h3']⟩
      cases hP : P y <;> simp only [Holds2, occupied, List.filter_cons, hP] at h2' ⊢
      · simpa using h2'
      · simpa [Ir.Forall2] using ⟨he, h2'⟩
  | _, [], qs, _, _ => Made.pure' fun T _ => ⟨slotsValid_nil, fun M sv ys hA => by
      match qs, sv, ys, hA with
      | [], [], [], _ => exact ⟨[], trivial, by simp [Holds2, occupied, Ir.Forall2], rfl⟩⟩
  | _, _ :: _, [], _, _ => Made.pure' fun T _ => ⟨slotsValid_nil, fun M sv ys hA => by
      match sv, hA with
      | [], h => exact h.elim
      | (false, _) :: _, h => exact h.elim
      | (true, _) :: _, h => exact (by cases ys <;> exact h.elim)⟩

theorem sumSlotT_made {g : α → Int} : {st : TermTable} → {S : List (Slot ss)} → {qs : List (Tm .int)} →
    SlotsValid st S → QsValid st qs → Made st (sumSlotT S qs st) fun T r => r.Valid T ∧
      ∀ M sv ys, AlignedV T M E (fun y v => v = .int (g y)) S qs sv ys → T.den M r.id = .int (ys.map g).sum
  | st, (f, xs) :: S, q :: qs, hS, hq => by
    have hS' := slotsValid_cons.1 hS
    simp only [sumSlotT]
    refine Made.bind' (B.int_made 0) fun z st1 h1 hz => ?_
    refine Made.bind' (B.ite_made (hS'.1.1.le h1) ((hq q List.mem_cons_self).le h1) (hz _ (Le.refl _)).1)
      fun c st2 h2 hc => ?_
    have l2 := h1.trans h2
    refine Made.bind' (sumSlotT_made (g := g) (hS'.2.le l2) (QsValid.le (fun q' h' => hq q' (List.mem_cons_of_mem _ h')) l2))
      fun r st3 h3 hr => ?_
    have hm := B.add_made ((hc _ h3).1) (hr _ (Le.refl _)).1
    refine hm.mono fun T y hT hy => ⟨hy.1, fun M sv ys hA => ?_⟩
    have L := hm.le.trans hT
    rw [hy.2 M, (hc T (h3.trans L)).2 M, (hz T (h2.trans (h3.trans L))).2 M]
    match sv, ys, hA with
    | (false, vs) :: sv, ys, ⟨hf, _, hA⟩ => rw [(hr T L).2 M sv ys hA, hf]; simp [Val.toInt]
    | (true, vs) :: sv, y :: ys, ⟨hf, _, _, hqy, hA⟩ =>
      rw [(hr T L).2 M sv ys hA, hf, hqy]; simp [Val.toInt]
  | _, [], _, _, _ => (B.int_made 0).mono fun T r _ h => ⟨h.1, fun M sv ys hA => by
      rw [h.2 M, alignedV_nil_left hA]; rfl⟩
  | _, _ :: _, [], _, _ => (B.int_made 0).mono fun T r _ h => ⟨h.1, fun M sv ys hA => by
      rw [h.2 M, alignedV_nil_right hA]; rfl⟩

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
