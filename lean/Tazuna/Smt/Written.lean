import Tazuna.Smt.State

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

def andAll : List (Tm .bool) → B (Tm .bool)
  | [] => tt
  | c :: cs => do B.andT c (← andAll cs)

def guardT (f c : Tm .bool) : B (Tm .bool) := fun st =>
  if st.litAt? c.id = some (.bool true) then tt st else (do B.or (← B.not f) c) st

/-- `ite c a b`, or `true` when both branches are; the condition is built only when it is read. -/
def iteT (c : B (Tm .bool)) (a b : Tm .bool) : B (Tm .bool) := fun st =>
  if st.litAt? a.id = some (.bool true) ∧ st.litAt? b.id = some (.bool true) then tt st else (do B.ite (← c) a b) st

def sizeLeT {ss : List SmtSort} (n : Option Nat) (k : Nat) (S : List (Slot ss)) : B (Tm .bool) :=
  match n with
  | some n => if n < k then do B.le (← sizeT S) (← B.int n) else tt
  | none => tt

def asking (cs : List (Tm .bool)) : B (List (Tm .bool)) := fun st => (cs.filter fun c => st.litAt? c.id != some (.bool true), st)

def slotsCapT {ss : List SmtSort} (top : Option Nat) (k : Nat) (S : List (Slot ss)) (item : SlotItems ss → B (Tm .bool)) :
    B (Tm .bool) := do
  B.andT (← sizeLeT top k S) (← andAll (← S.mapM fun sl => do guardT sl.1 (← item sl.2)))

section
variable (L : Layout)

/-- The bound of each field `j, j + 1, …` of constructor `k` of `x`, by `f`; a field's selector is built only when its
bound reads it. -/
def capFieldsWith (d k : Nat) : (ts : List Ty) → ((t : Ty) → t ∈ ts → B (Tm (L.sort t)) → B (Tm .bool)) →
    B (Tm (.dt d)) → Nat → B (Tm .bool)
  | [], _, _, _ => tt
  | t :: ts, f, x, j => do
    B.andT (← f t List.mem_cons_self (do B.sel d k j (← x)))
      (← capFieldsWith d k ts (fun u h => f u (List.mem_cons_of_mem _ h)) x (j + 1))

/-- The bound of the fields of whichever constructor `k, k + 1, …` `x` is, by `f`. -/
def capAltsWith (d : Nat) : Nat → (vs : List (Alt Ty)) →
    ((a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → B (Tm (L.sort t)) → B (Tm .bool)) → B (Tm (.dt d)) → B (Tm .bool)
  | _, [], _, _ => tt
  | k, a :: vs, f, x => do
    iteT (do B.is d k (← x)) (← capFieldsWith L d k a.tys (f a List.mem_cons_self) x 0)
      (← capAltsWith d (k + 1) vs (fun b h => f b (List.mem_cons_of_mem _ h)) x)

def capT (T : TypeTable) (n : Option Nat) : (t : Ty) → B (Tm (L.sort t)) → B (Tm .bool)
  | .list t, x => match L.coll? (.list t) [t] with
    | some (_, k, dt) => do slotsCapT n k (← slotsOf (L.dtOf (.list t)) dt k [L.sort t] (← x)) fun xs => capT T n t (pure xs.1)
    | none => tt
  | .bag t, x => match L.coll? (.bag t) [t] with
    | some (_, k, dt) => do slotsCapT n k (← slotsOf (L.dtOf (.bag t)) dt k [L.sort t] (← x)) fun xs => capT T n t (pure xs.1)
    | none => tt
  | .table k w, x => match L.coll? (.table k w) [k, w] with
    | some (_, m, dt) => do
      slotsCapT n m (← slotsOf (L.dtOf (.table k w)) dt m [L.sort k, L.sort w] (← x)) fun xs => do
        B.andT (← capT T n k (pure xs.1)) (← capT T n w (pure xs.2.1))
    | none => tt
  | .tuple ts, x => match L.find? (.tuple ts) with
    | some _ => capFieldsWith L (L.dtOf (.tuple ts)) 0 ts (fun t _ y => capT T n t y) x 0
    | none => tt
  | .adt i a, x => match L.find? (.adt i a) with
    | some _ => capAltsWith L (L.dtOf (.adt i a)) 0 (TypeDecl.altsAt T i a) (fun _ _ t _ y => capT T n t y) x
    | none => tt
  | _, _ => tt
termination_by t => t.size T

def namedT (T : TypeTable) (n : Option Nat) (m : Nat) : (t : Ty) → B (Tm (L.sort t)) → B (Tm .bool)
  | .list t, x => match L.coll? (.list t) [t] with
    | some (_, k, dt) => do
      slotsCapT (some m) k (← slotsOf (L.dtOf (.list t)) dt k [L.sort t] (← x)) fun xs => capT L T n t (pure xs.1)
    | none => tt
  | .bag t, x => match L.coll? (.bag t) [t] with
    | some (_, k, dt) => do
      slotsCapT (some m) k (← slotsOf (L.dtOf (.bag t)) dt k [L.sort t] (← x)) fun xs => capT L T n t (pure xs.1)
    | none => tt
  | .table k w, x => match L.coll? (.table k w) [k, w] with
    | some (_, m', dt) => do
      slotsCapT (some m) m' (← slotsOf (L.dtOf (.table k w)) dt m' [L.sort k, L.sort w] (← x)) fun xs => do
        B.andT (← capT L T n k (pure xs.1)) (← capT L T n w (pure xs.2.1))
    | none => tt
  | t, x => capT L T n t x

def fieldBoundT (T : TypeTable) (w : Written) (j : Nat) (t : Ty) (x : B (Tm (L.sort t))) : B (Tm .bool) :=
  match w.fields.lookup j with
  | some m => namedT L T w.maxItems m t x
  | none => capT L T w.maxItems t x

def fieldsRT (T : TypeTable) (w : Written) (d k : Nat) : List Ty → B (Tm (.dt d)) → Nat → B (Tm .bool)
  | [], _, _ => tt
  | t :: ts, x, j => do B.andT (← fieldBoundT L T w j t (do B.sel d k j (← x))) (← fieldsRT T w d k ts x (j + 1))

def altsRT (T : TypeTable) (w : Written) (d : Nat) : Nat → List (Alt Ty) → B (Tm (.dt d)) → B (Tm .bool)
  | _, [], _ => tt
  | k, ⟨_, fs⟩ :: vs, x => do
    iteT (do B.is d k (← x)) (← fieldsRT L T w d k (fs.map Field.ty) x 0) (← altsRT T w d (k + 1) vs x)

def dataT (T : TypeTable) (w : Written) : (t : Ty) → B (Tm (L.sort t)) → B (Tm .bool)
  | .adt i a, x => match L.find? (.adt i a) with
    | some _ => altsRT L T w (L.dtOf (.adt i a)) 0 (TypeDecl.altsAt T i a) x
    | none => tt
  | t, x => capT L T w.maxItems t x

def instancesT (w : Written) {d e : Ty} : (ms : List (MachineV T d e)) → PerMachine (fun m => Tm (L.sort m.table)) ms → B (Tm .bool)
  | [], .nil => tt
  | m :: ms, .cons x xs => do
    let c ← match L.coll? m.table [m.key, m.state] with
      | some (_, k, dt) => do
        slotsCapT (w.machine m.name) k (← slotsOf (L.dtOf m.table) dt k [L.sort m.key, L.sort m.state] x) fun ys => do
          B.andT (← capT L T w.maxItems m.key (pure ys.1)) (← capT L T w.maxItems m.state (pure ys.2.1))
      | none => tt
    B.andT c (← instancesT w ms xs)

def inputT {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} : SymInput L v lf n → B (Tm .bool)
  | .command i caller payload => do
    B.andT (← capT L T L.written.maxItems v.caller (B.var _ caller))
      (← capT L T L.written.maxItems (v.commands.get i).payload (B.var _ payload))
  | .query i caller payload => do
    B.andT (← capT L T L.written.maxItems v.caller (B.var _ caller))
      (← capT L T L.written.maxItems (v.queries.get i).payload (B.var _ payload))
  | .response k _ _ value =>
    capT L T L.written.maxItems (responseTy lf.shapes[k].result lf.shapes[k].rejection) (B.var _ value)
  | .event i value => capT L T L.written.maxItems (v.subscriptions.get i).event (B.var _ value)
  | .clock _ => tt
  | .timer j k => capT L T L.written.maxItems (v.machines.get j).key (B.var _ k)

end

section
variable {M : SolverModel} {L : Layout}

theorem relDAlts_ctor (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (y : (Ty.semAltsWith Dsl.base T vs).1) → (v : Val) →
    RelStructureFreeAlts L d k vs y v → ∃ k' vals, k ≤ k' ∧ v = .ctor d k' vals
  | k, _ :: _, .inl _, _, ⟨vals, hv, _⟩ => ⟨k, vals, Nat.le_refl k, hv⟩
  | k, _ :: vs, .inr y, v, h => by
    obtain ⟨k', vals, hk, hv⟩ := relDAlts_ctor d (k + 1) vs y v h
    exact ⟨k', vals, by omega, hv⟩

theorem all_perm {α : Type} {P : α → Bool} {ys xs : List α} (h : ys.Perm xs) :
    (∀ y ∈ ys, P y = true) ↔ xs.all P = true := by
  rw [List.all_eq_true]
  exact ⟨fun hy x hx => hy x (h.mem_iff.2 hx), fun hx y hy => hx y (h.mem_iff.1 hy)⟩

theorem andAll_made : {st : TermTable} → {cs : List (Tm .bool)} → (∀ c ∈ cs, c.Valid st) →
    Made st (andAll cs st) fun X r => r.Valid X ∧ ∀ M, (X.Holds M r ↔ ∀ c ∈ cs, X.Holds M c)
  | st, [], _ => tt_made.mono fun X r _ h => ⟨h.1, fun M => iff_of_true (holds_of_true h.2 M) (by simp)⟩
  | st, c :: cs, h => by
    show Made st ((andAll cs >>= fun r => B.andT c r) st) _
    refine Made.bind' (andAll_made fun x hx => h x (List.mem_cons_of_mem _ hx)) fun r st1 h1 hr => ?_
    have hm := B.andT_holds ((h c List.mem_cons_self).le h1) (hr _ (TermTable.Le.refl _)).1
    refine hm.mono fun X a hX ha => ⟨ha.1, fun M => ?_⟩
    rw [ha.2 M, (hr X (hm.le.trans hX)).2 M]
    simp

open TermTable in
theorem guardT_made {f c : Tm .bool} {st : TermTable} (hf : f.Valid st) (hc : c.Valid st) :
    Made st (guardT f c st) fun X r => r.Valid X ∧
      ∀ M b, X.den M f.id = .bool b → (X.Holds M r ↔ (b = true → X.Holds M c)) := by
  simp only [guardT]
  split
  · rename_i h
    exact tt_made.mono fun X r hX hr => ⟨hr.1, fun M _ _ => iff_of_true (holds_of_true hr.2 M) fun _ =>
      (Holds.le (tt_made.le.trans hX) hc.1).2 (holds_of_lit h M)⟩
  · refine Made.bind' (B.not_made hf) fun n st1 h1 hn => ?_
    have hm := B.or_made (hn _ (Le.refl _)).1 (hc.le h1)
    refine hm.mono fun X r hX hr => ⟨hr.1, fun M b hb => ?_⟩
    have e : X.den M r.id = .bool (!(X.den M f.id).toBool || (X.den M c.id).toBool) := by
      rw [hr.2 M, (hn X (hm.le.trans hX)).2 M]; rfl
    exact holds_or_not e hb

open TermTable in
/-- `iteT` on a lazily built condition of value `w`. -/
theorem iteT_made {c : B (Tm .bool)} {a b : Tm .bool} {w : SolverModel → Val} {st : TermTable} (hc : BuildsVal st c w)
    (ha : a.Valid st) (hb : b.Valid st) :
    Made st (iteT c a b st) fun X r => r.Valid X ∧
      ∀ M, (X.Holds M r ↔ if (w M).toBool then X.Holds M a else X.Holds M b) := by
  simp only [iteT]
  split
  · rename_i h
    refine tt_made.mono fun X r hX hr => ⟨hr.1, fun M => iff_of_true (holds_of_true hr.2 M) ?_⟩
    have l := tt_made.le.trans hX
    split
    · exact (Holds.le l ha.1).2 (holds_of_lit h.1 M)
    · exact (Holds.le l hb.1).2 (holds_of_lit h.2 M)
  · refine Made.bind' (hc st (Le.refl _)) fun y st1 h1 hy => ?_
    have hm := B.ite_made (hy _ (Le.refl _)).1 (ha.le h1) (hb.le h1)
    refine hm.mono fun X r hX hr => ⟨hr.1, fun M => ?_⟩
    simp only [Holds, hr.2 M, (hy X (hm.le.trans hX)).2 M]
    split <;> rfl

theorem buildsVal_bindSel {s : SmtSort} {st : TermTable} {d k j : Nat} {x : B (Tm (.dt d))} {w : SolverModel → Val}
    (hx : BuildsVal st x w) : BuildsVal st (do B.sel (s := s) d k j (← x)) fun M => M.sel d k j (w M) := fun st' h' => by
  refine Made.bind' (hx st' h') fun y st1 h1 hy => ?_
  have hm := B.sel_made (s := s) (k := k) (j := j) (hy _ (TermTable.Le.refl _)).1
  exact hm.mono fun X r hX hr => ⟨hr.1, fun M => by rw [hr.2 M, (hy X (hm.le.trans hX)).2 M]⟩

theorem buildsVal_bindIs {st : TermTable} {d k : Nat} {x : B (Tm (.dt d))} {w : SolverModel → Val}
    (hx : BuildsVal st x w) : BuildsVal st (do B.is d k (← x)) fun M => .bool ((w M).is d k) := fun st' h' => by
  refine Made.bind' (hx st' h') fun y st1 h1 hy => ?_
  have hm := B.is_made (k := k) (hy _ (TermTable.Le.refl _)).1
  exact hm.mono fun X r hX hr => ⟨hr.1, fun M => by rw [hr.2 M, (hy X (hm.le.trans hX)).2 M]⟩

theorem sizeLeT_made {ss : List SmtSort} {S : List (Slot ss)} {st : TermTable} (hS : SlotsValid st S)
    (n : Option Nat) (k : Nat) :
    Made st (sizeLeT n k S st) fun X r => r.Valid X ∧ ∀ M sv, SlotsDen X M S sv → sv.length = k →
      (X.Holds M r ↔ Written.le n (occupied sv).length = true) := by
  cases n with
  | none => exact tt_made.mono fun X r _ h => ⟨h.1, fun M _ _ _ => by simp [holds_of_true h.2 M, Written.le]⟩
  | some n =>
    simp only [sizeLeT, Written.le, decide_eq_true_eq]
    split
    · refine Made.bind' (sizeT_made hS) fun sz st1 h1 hsz => ?_
      refine Made.bind' (B.int_made n) fun ni st2 h2 hni => ?_
      have hm := B.le_made ((hsz _ h2).1) (hni _ (TermTable.Le.refl _)).1
      refine hm.mono fun X r hX hr => ⟨hr.1, fun M sv hSD _ => ?_⟩
      have l2 := hm.le.trans hX
      simp only [TermTable.Holds, hr.2 M, (hsz X (h2.trans l2)).2 M sv hSD, (hni X l2).2 M, Val.toBool, Val.toInt,
        decide_eq_true_eq]
      omega
    · exact tt_made.mono fun X r _ h => ⟨h.1, fun M sv _ hk => by
        have hle : (occupied sv).length ≤ k := hk ▸ List.length_filterMap_le _ sv
        simp only [holds_of_true h.2 M, true_iff]; omega⟩

/-- The guarded checks over slots hold exactly where each occupied slot's value satisfies `P`. -/
theorem guards_holds {α : Type} {ss : List SmtSort} {X : TermTable} {M : SolverModel} {E : α → List Val → Prop}
    {P : α → Prop} : (S : List (Slot ss)) → (sv : List (Bool × List Val)) → SlotsDen X M S sv →
    (cs : List (Tm .bool)) → Forall2 (fun (sl : Slot ss) c => (X.den M sl.1.id = .bool false → X.Holds M c) ∧
      (X.den M sl.1.id = .bool true → ∀ y, E y (sl.2.dens X M) → (X.Holds M c ↔ P y))) S cs →
    (ys : List α) → Holds2 E ys sv → ((∀ c ∈ cs, X.Holds M c) ↔ ∀ y ∈ ys, P y)
  | [], [], _, [], _, ys, hh => by
    cases ys with
    | nil => simp
    | cons _ _ => simp [Holds2, occupied, Forall2] at hh
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hxs, hS⟩, c :: cs, ⟨hc, hcs⟩, ys, hh => by
    simp only [List.mem_cons, forall_eq_or_imp]
    cases b with
    | false =>
      have hh' : Holds2 E ys sv := by simpa [Holds2, occupied] using hh
      rw [guards_holds S sv hS cs hcs ys hh']
      exact ⟨fun h => h.2, fun h => ⟨hc.1 hf, h⟩⟩
    | true =>
      cases ys with
      | nil => simp [Holds2, occupied, Forall2] at hh
      | cons y ys =>
        have hh0 : E y vs ∧ Holds2 E ys sv := by simpa [Holds2, occupied, Forall2] using hh
        rw [guards_holds S sv hS cs hcs ys hh0.2, hc.2 hf y (by rw [hxs]; exact hh0.1)]
        simp
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => h.elim
  | [], [], _, _ :: _, h, _, _ | _ :: _, _ :: _, _, [], h, _, _ => h.elim

theorem slotsCapT_made {α : Type} {ss : List SmtSort} {E : α → List Val → Prop} {item : SlotItems ss → B (Tm .bool)}
    {P : α → Prop} {top : Option Nat} {k : Nat} {S : List (Slot ss)} {st : TermTable} (hS : SlotsValid st S)
    (hitem : ∀ sl ∈ S, ∀ st' : TermTable, st.Le st' → Made st' (item sl.2 st') fun X c => c.Valid X ∧
      ∀ M y, E y (sl.2.dens X M) → (X.Holds M c ↔ P y)) :
    Made st (slotsCapT top k S item st) fun X r => r.Valid X ∧ ∀ M sv ys, SlotsDen X M S sv → sv.length = k →
      Holds2 E ys sv → (X.Holds M r ↔ Written.le top ys.length = true ∧ ∀ y ∈ ys, P y) := by
  unfold slotsCapT
  refine Made.bind' (sizeLeT_made hS top k) fun sz st1 h1 hsz => ?_
  refine Made.bind' (Made.mapM (R := fun (sl : Slot ss) X c => c.Valid X ∧ ∀ M,
      (X.den M sl.1.id = .bool false → X.Holds M c) ∧
      (X.den M sl.1.id = .bool true → ∀ y, E y (sl.2.dens X M) → (X.Holds M c ↔ P y))) S
    fun sl hsl st' h' => ?_) fun cs st2 h2 hcs => ?_
  · refine Made.bind' (hitem sl hsl st' (h1.trans h')) fun ic st3 h3 hic => ?_
    have hm := guardT_made ((hS sl hsl).1.le (h1.trans (h'.trans h3))) (hic _ (TermTable.Le.refl _)).1
    refine hm.mono fun X r hX hr => ⟨hr.1, fun M => ⟨fun hf => (hr.2 M false hf).2 (by simp), fun hf y hy => ?_⟩⟩
    rw [hr.2 M true hf, (hic X (hm.le.trans hX)).2 M y hy]
    simp
  refine Made.bind' (andAll_made fun c hc => by
    obtain ⟨_, -, h⟩ := forall2_mem_right (hcs _ (TermTable.Le.refl _)) c hc
    exact h.1) fun al st3 h3 hal => ?_
  have hm := B.andT_holds ((hsz _ (h2.trans h3)).1) (hal _ (TermTable.Le.refl _)).1
  refine hm.mono fun X r hX hr => ⟨hr.1, fun M sv ys hSD hk hh => ?_⟩
  have l3 := hm.le.trans hX
  rw [hr.2 M, (hsz X (h2.trans (h3.trans l3))).2 M sv hSD hk, (hal X l3).2 M,
    guards_holds S sv hSD cs (forall2_imp (fun _ _ h => h.2 M) (hcs X (h3.trans l3))) ys hh, holds2_length hh]

/-- A bound check over the slots of a collection value: exact for its items' bound given each item's. -/
theorem capSlots_made {ss : List SmtSort} {α : Type} {E : α → List Val → Prop} {Q : α → Prop} {D dt n : Nat}
    {top : Option Nat} {st : TermTable} {y : Tm (.dt D)} (hy : y.Valid st) {item : SlotItems ss → B (Tm .bool)}
    (hitem : ∀ (xs : SlotItems ss) {st' : TermTable}, xs.Valid st' → Made st' (item xs st') fun X c => c.Valid X ∧
      ∀ M e, E e (xs.dens X M) → (X.Holds M c ↔ Q e)) :
    Made st ((slotsOf D dt n ss y >>= fun S => slotsCapT top n S item) st) fun X c => c.Valid X ∧ ∀ M sv es,
      X.den M y.id = slotsVal D dt sv → sv.length = n → (∀ p ∈ sv, p.2.length = ss.length) → Holds2 E es sv →
      (X.Holds M c ↔ Written.le top es.length = true ∧ ∀ e ∈ es, Q e) := by
  refine Made.bind' (slotsOf_made hy) fun S st1 h1 hS => ?_
  have hS1 := hS _ (TermTable.Le.refl _)
  have hm := slotsCapT_made (E := E) (P := Q) (top := top) (k := n) hS1.1 fun sl hsl st' h' =>
    hitem sl.2 ((hS1.1 sl hsl).2.le h')
  exact hm.mono fun X c hX hc => ⟨hc.1, fun M sv es hyv hl hw hh =>
    hc.2 M sv es ((hS X (hm.le.trans hX)).2.2 M sv hyv hl hw) hl hh⟩

variable (L) in
/-- What a bound check of a value of type `t` claims at `X`: built there, and in every model where the value `w` is
that of a structure-free `y`, it holds exactly where `P t y` does. -/
def CapClaim (P : (t : Ty) → t.den0 T → Bool) (t : Ty) (w : SolverModel → Val) (X : TermTable) (c : Tm .bool) : Prop :=
  c.Valid X ∧ ∀ M (y : t.den0 T), RelStructureFree L t y (w M) → (X.Holds M c ↔ P t y = true)

theorem item1_made {t : Ty} {g : B (Tm (L.sort t)) → B (Tm .bool)} {P : (t : Ty) → t.den0 T → Bool}
    (hg : ∀ {st' : TermTable} {y' : B (Tm (L.sort t))} {w' : SolverModel → Val}, BuildsVal st' y' w' →
      Made st' (g y' st') (CapClaim L P t w'))
    (xs : SlotItems [L.sort t]) {st : TermTable} (hxs : xs.Valid st) :
    Made st (g (pure xs.1) st) fun X c => c.Valid X ∧ ∀ M (e : t.den0 T),
      (∃ z, xs.dens X M = [z] ∧ RelStructureFree L t e z) → (X.Holds M c ↔ P t e = true) := by
  have hm := hg (buildsVal_pure hxs.1)
  refine hm.mono fun X c hX hc => ⟨hc.1, fun M e ⟨z, hz, hez⟩ => hc.2 M e ?_⟩
  obtain ⟨a, ⟨⟩⟩ := xs
  simp only [SlotItems.dens, List.cons.injEq, and_true] at hz
  change RelStructureFree L t e (st.den M a.id)
  rw [← TermTable.den_le (hm.le.trans hX) M hxs.1.1, hz]
  exact hez

theorem item2_made {k w : Ty} {g1 : B (Tm (L.sort k)) → B (Tm .bool)} {g2 : B (Tm (L.sort w)) → B (Tm .bool)}
    {P : (t : Ty) → t.den0 T → Bool}
    (h1 : ∀ {st' : TermTable} {y' : B (Tm (L.sort k))} {w' : SolverModel → Val}, BuildsVal st' y' w' →
      Made st' (g1 y' st') (CapClaim L P k w'))
    (h2 : ∀ {st' : TermTable} {y' : B (Tm (L.sort w))} {w' : SolverModel → Val}, BuildsVal st' y' w' →
      Made st' (g2 y' st') (CapClaim L P w w'))
    (xs : SlotItems [L.sort k, L.sort w]) {st : TermTable} (hxs : xs.Valid st) :
    Made st ((do B.andT (← g1 (pure xs.1)) (← g2 (pure xs.2.1))) st) fun X c => c.Valid X ∧
      ∀ M (e : k.den0 T × w.den0 T), (∃ zk zv, xs.dens X M = [zk, zv] ∧ RelStructureFree L k e.1 zk ∧
        RelStructureFree L w e.2 zv) → (X.Holds M c ↔ (P k e.1 && P w e.2) = true) := by
  refine Made.bind' (h1 (buildsVal_pure hxs.1)) fun c1 st1 l1 hc1 => ?_
  refine Made.bind' (h2 (buildsVal_pure (hxs.2.1.le l1))) fun c2 st2 l2 hc2 => ?_
  have hm := B.andT_holds ((hc1 _ l2).1) (hc2 _ (TermTable.Le.refl _)).1
  refine hm.mono fun X c hX hc => ⟨hc.1, fun M e ⟨zk, zv, hz, hk, hv⟩ => ?_⟩
  have lX := hm.le.trans hX
  obtain ⟨a, b, ⟨⟩⟩ := xs
  simp only [SlotItems.dens, List.cons.injEq, and_true] at hz
  rw [hc.2 M, (hc1 X (l2.trans lX)).2 M e.1 (by change RelStructureFree L k e.1 (st.den M a.id); rw [← TermTable.den_le (l1.trans (l2.trans lX)) M hxs.1.1, hz.1]; exact hk),
    (hc2 X lX).2 M e.2 (by change RelStructureFree L w e.2 (st1.den M b.id); rw [← TermTable.den_le (l2.trans lX) M (hxs.2.1.le l1).1, hz.2]; exact hv), Bool.and_eq_true]

theorem capFieldsWith_made {P : (t : Ty) → t.den0 T → Bool} (d k : Nat) : (ts : List Ty) →
    {f : (t : Ty) → t ∈ ts → B (Tm (L.sort t)) → B (Tm .bool)} → {x : B (Tm (.dt d))} → {w : SolverModel → Val} →
    {st : TermTable} → (∀ t (h : t ∈ ts) (y : B (Tm (L.sort t))) w' (st' : TermTable), st.Le st' →
      BuildsVal st' y w' → Made st' (f t h y st') (CapClaim L P t w')) → BuildsVal st x w → (j : Nat) →
    Made st (capFieldsWith L d k ts f x j st) fun X c => c.Valid X ∧ ∀ M vals, w M = .ctor d k vals →
      ∀ y : (Ty.semsWith Dsl.base T ts).1, RelStructureFrees L ts y (vals.drop j) →
      (X.Holds M c ↔ Dens.all ts y (fun t _ z => P t z) = true)
  | [], f, x, w, st, _, _, j => by
    rw [capFieldsWith]
    exact tt_made.mono fun X c _ h => ⟨h.1, fun M _ _ _ _ => iff_of_true (holds_of_true h.2 M) rfl⟩
  | t :: ts, f, x, w, st, hf, hx, j => by
    rw [capFieldsWith]
    refine Made.bind' (hf t List.mem_cons_self _ _ st (TermTable.Le.refl _)
      (buildsVal_bindSel (s := L.sort t) (k := k) (j := j) hx)) fun c st1 h1 hc => ?_
    refine Made.bind' (capFieldsWith_made d k ts (fun u h y w' st' h' hy => hf u (List.mem_cons_of_mem _ h) y w' st'
      (h1.trans h') hy) (hx.le h1) (j + 1)) fun r st2 h2 hr => ?_
    have hm := B.andT_holds ((hc _ h2).1) (hr _ (TermTable.Le.refl _)).1
    refine hm.mono fun X a hX ha => ⟨ha.1, fun M vals hw y hy => ?_⟩
    have l2 := hm.le.trans hX
    obtain ⟨y0, ys⟩ := y
    obtain ⟨v, vs, hd, hv, hvs⟩ := hy
    have hj : vals[j]? = some v := by
      have := List.getElem?_drop (xs := vals) (i := j) (j := 0); rw [hd] at this; simpa using this.symm
    have hj1 : vals.drop (j + 1) = vs := by rw [← List.drop_drop, hd]; rfl
    have hsel : M.sel d k j (w M) = v := by rw [hw]; simp [hj]
    rw [ha.2 M, (hc X (h2.trans l2)).2 M y0 (by simp only [hsel]; exact hv),
      (hr X l2).2 M vals hw ys (by rw [hj1]; exact hvs)]
    simp only [Dens.all, Bool.and_eq_true]

theorem capAltsWith_made {P : (t : Ty) → t.den0 T → Bool} (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) →
    {f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → B (Tm (L.sort t)) → B (Tm .bool)} →
    {x : B (Tm (.dt d))} → {w : SolverModel → Val} → {st : TermTable} →
    (∀ a (ha : a ∈ vs) t (h : t ∈ a.tys) (y : B (Tm (L.sort t))) w' (st' : TermTable), st.Le st' →
      BuildsVal st' y w' → Made st' (f a ha t h y st') (CapClaim L P t w')) → BuildsVal st x w →
    Made st (capAltsWith L d k vs f x st) fun X c => c.Valid X ∧ ∀ M (y : (Ty.semAltsWith Dsl.base T vs).1),
      RelStructureFreeAlts L d k vs y (w M) → (X.Holds M c ↔ Dens.all _ (Alts.view y).2 (fun t _ z => P t z) = true)
  | _, [], f, x, w, st, _, _ => by
    rw [capAltsWith]
    exact tt_made.mono fun X c _ h => ⟨h.1, fun M y _ => nomatch y⟩
  | k, a :: vs, f, x, w, st, hf, hx => by
    rw [capAltsWith]
    refine Made.bind' (capFieldsWith_made d k a.tys (hf a List.mem_cons_self) hx 0) fun cf st1 h1 hcf => ?_
    refine Made.bind' (capAltsWith_made d (k + 1) vs (fun b hb t ht y w' st' h' hy =>
      hf b (List.mem_cons_of_mem _ hb) t ht y w' st' (h1.trans h') hy) (hx.le h1)) fun ca st2 h2 hca => ?_
    have hm := iteT_made (buildsVal_bindIs (k := k) (hx.le (h1.trans h2))) ((hcf _ h2).1) (hca _ (TermTable.Le.refl _)).1
    refine hm.mono fun X c hX hc => ⟨hc.1, fun M y hy => ?_⟩
    have l2 := hm.le.trans hX
    rw [hc.2 M]
    cases y with
    | inl y =>
      obtain ⟨vals, hv, hr⟩ := hy
      simp only [hv, Val.is, beq_self_eq_true, Bool.and_self, toBool_bool, ite_true]
      exact (hcf X (h2.trans l2)).2 M vals hv y (by simpa using hr)
    | inr y =>
      obtain ⟨k', vals, hk, hv⟩ := relDAlts_ctor d (k + 1) vs y _ hy
      have hne : ((w M).is d k) = false := by simp [hv, Val.is]; omega
      simp only [hne, toBool_bool, Bool.false_eq_true, ite_false]
      exact (hca X l2).2 M y hy

/-- The bound check over a list's slots, from its items' checks `g`. -/
theorem listCap_made {t : Ty} {d k dt : Nat} (hc : L.coll? (.list t) [t] = some (d, k, dt))
    {g : B (Tm (L.sort t)) → B (Tm .bool)} {P : (t : Ty) → t.den0 T → Bool}
    (hg : ∀ {st' : TermTable} {y' : B (Tm (L.sort t))} {w' : SolverModel → Val}, BuildsVal st' y' w' →
      Made st' (g y' st') (CapClaim L P t w')) (top : Option Nat) {st : TermTable} {x : B (Tm (L.sort (.list t)))}
    {w : SolverModel → Val} (hx : BuildsVal st x w) :
    Made st ((do slotsCapT top k (← slotsOf (L.dtOf (.list t)) dt k [L.sort t] (← x)) fun xs => g (pure xs.1)) st)
      fun X c => c.Valid X ∧ ∀ M (xs : List (t.den0 T)), RelStructureFree L (.list t) xs (w M) →
        (X.Holds M c ↔ (Written.le top xs.length && xs.all (P t)) = true) := by
  refine Made.bind' (hx st (TermTable.Le.refl _)) fun y st1 h1 hy => ?_
  have hm := capSlots_made (E := fun (e : t.den0 T) vs => ∃ z, vs = [z] ∧ RelStructureFree L t e z)
    (Q := fun e => P t e = true) (top := top) (dt := dt) (n := k) (hy _ (TermTable.Le.refl _)).1
    fun xs _ hxs => item1_made hg xs hxs
  refine hm.mono fun X c hX hc' => ⟨hc'.1, fun M xs hrel => ?_⟩
  obtain ⟨d', k', dt', sv, hc2, hl, hv, hw, hh⟩ := (RelWith_list L).1 hrel
  rw [hc] at hc2
  obtain ⟨rfl, rfl, rfl⟩ : d = d' ∧ k = k' ∧ dt = dt' := by simpa using hc2
  have e := Layout.dtOf_eq (Layout.coll?_eq.1 hc).1
  rw [hc'.2 M sv xs (by rw [(hy X (hm.le.trans hX)).2 M, hv, e]) hl (by simpa using hw) hh, Bool.and_eq_true,
    ← all_perm (List.Perm.refl xs)]

/-- The bound check over a bag's slots, from its items' checks `g`. -/
theorem bagCap_made {t : Ty} {d k dt : Nat} (hc : L.coll? (.bag t) [t] = some (d, k, dt))
    {g : B (Tm (L.sort t)) → B (Tm .bool)} {P : (t : Ty) → t.den0 T → Bool}
    (hg : ∀ {st' : TermTable} {y' : B (Tm (L.sort t))} {w' : SolverModel → Val}, BuildsVal st' y' w' →
      Made st' (g y' st') (CapClaim L P t w')) (top : Option Nat) {st : TermTable} {x : B (Tm (L.sort (.bag t)))}
    {w : SolverModel → Val} (hx : BuildsVal st x w) :
    Made st ((do slotsCapT top k (← slotsOf (L.dtOf (.bag t)) dt k [L.sort t] (← x)) fun xs => g (pure xs.1)) st)
      fun X c => c.Valid X ∧ ∀ M (xs : List (t.den0 T)), RelStructureFree L (.bag t) xs (w M) →
        (X.Holds M c ↔ (Written.le top xs.length && xs.all (P t)) = true) := by
  refine Made.bind' (hx st (TermTable.Le.refl _)) fun y st1 h1 hy => ?_
  have hm := capSlots_made (E := fun (e : t.den0 T) vs => ∃ z, vs = [z] ∧ RelStructureFree L t e z)
    (Q := fun e => P t e = true) (top := top) (dt := dt) (n := k) (hy _ (TermTable.Le.refl _)).1
    fun xs _ hxs => item1_made hg xs hxs
  refine hm.mono fun X c hX hc' => ⟨hc'.1, fun M xs hrel => ?_⟩
  obtain ⟨d', k', dt', sv, hc2, hl, hv, hw, ys, hp, hh⟩ := (RelWith_bag L).1 hrel
  rw [hc] at hc2
  obtain ⟨rfl, rfl, rfl⟩ : d = d' ∧ k = k' ∧ dt = dt' := by simpa using hc2
  have e := Layout.dtOf_eq (Layout.coll?_eq.1 hc).1
  rw [hc'.2 M sv ys (by rw [(hy X (hm.le.trans hX)).2 M, hv, e]) hl (by simpa using hw) hh, Bool.and_eq_true,
    ← all_perm hp, hp.length_eq]

/-- The bound check over a table's slots, from its keys' checks `g1` and values' checks `g2`. -/
theorem tableCap_made {k w : Ty} {d m dt : Nat} (hc : L.coll? (.table k w) [k, w] = some (d, m, dt))
    {g1 : B (Tm (L.sort k)) → B (Tm .bool)} {g2 : B (Tm (L.sort w)) → B (Tm .bool)} {P : (t : Ty) → t.den0 T → Bool}
    (h1 : ∀ {st' : TermTable} {y' : B (Tm (L.sort k))} {w' : SolverModel → Val}, BuildsVal st' y' w' →
      Made st' (g1 y' st') (CapClaim L P k w'))
    (h2 : ∀ {st' : TermTable} {y' : B (Tm (L.sort w))} {w' : SolverModel → Val}, BuildsVal st' y' w' →
      Made st' (g2 y' st') (CapClaim L P w w')) (top : Option Nat) {st : TermTable} {y : Tm (L.sort (.table k w))}
    (hy : y.Valid st) :
    Made st ((do slotsCapT top m (← slotsOf (L.dtOf (.table k w)) dt m [L.sort k, L.sort w] y) fun xs => do
        B.andT (← g1 (pure xs.1)) (← g2 (pure xs.2.1))) st)
      fun X c => c.Valid X ∧ ∀ M (tb : (Ty.table k w).den0 T), RelStructureFree L (.table k w) tb (X.den M y.id) →
        (X.Holds M c ↔ (Written.le top tb.1.length && tb.1.all fun e => P k e.1 && P w e.2) = true) := by
  have hm := capSlots_made (E := fun (e : k.den0 T × w.den0 T) vs => ∃ zk zv, vs = [zk, zv] ∧
      RelStructureFree L k e.1 zk ∧ RelStructureFree L w e.2 zv)
    (Q := fun e => (P k e.1 && P w e.2) = true) (top := top) (dt := dt) (n := m) hy
    fun xs _ hxs => item2_made h1 h2 xs hxs
  refine hm.mono fun X c hX hc' => ⟨hc'.1, fun M tb hrel => ?_⟩
  obtain ⟨d', m', dt', sv, hc2, hl, hv, hw, ys, hp, hh⟩ := (RelWith_table L).1 hrel
  rw [hc] at hc2
  obtain ⟨rfl, rfl, rfl⟩ : d = d' ∧ m = m' ∧ dt = dt' := by simpa using hc2
  have e := Layout.dtOf_eq (Layout.coll?_eq.1 hc).1
  rw [hc'.2 M sv ys (by rw [hv, e]) hl (by simpa using hw) hh, Bool.and_eq_true, ← all_perm hp, hp.length_eq]

theorem capT_made (n : Option Nat) : (t : Ty) → {st : TermTable} → {x : B (Tm (L.sort t))} →
    {w : SolverModel → Val} → BuildsVal st x w →
    Made st (capT L T n t x st) (CapClaim (T := T) L (fun t y => Ty.maxItemsOk n t y) t w)
  | .list t, st, x, w, hx => by
    rw [capT]
    rcases hc : L.coll? _ _ with _ | ⟨d, k, dt⟩
    · exact tt_made.mono fun X c _ h => ⟨h.1, fun M xs hrel => by
        obtain ⟨d', k', dt', sv, hc2, -⟩ := (RelWith_list L).1 hrel
        rw [hc] at hc2; cases hc2⟩
    · exact (listCap_made hc (fun hb => capT_made n t hb) n hx).mono fun X c _ h => ⟨h.1, fun M xs hr => by
        rw [h.2 M xs hr]; simp only [Ty.maxItemsOk]⟩
  | .bag t, st, x, w, hx => by
    rw [capT]
    rcases hc : L.coll? _ _ with _ | ⟨d, k, dt⟩
    · exact tt_made.mono fun X c _ h => ⟨h.1, fun M xs hrel => by
        obtain ⟨d', k', dt', sv, hc2, -⟩ := (RelWith_bag L).1 hrel
        rw [hc] at hc2; cases hc2⟩
    · exact (bagCap_made hc (fun hb => capT_made n t hb) n hx).mono fun X c _ h => ⟨h.1, fun M xs hr => by
        rw [h.2 M xs hr]; simp only [Ty.maxItemsOk]⟩
  | .table k w, st, x, wv, hx => by
    rw [capT]
    rcases hc : L.coll? _ _ with _ | ⟨d, m, dt⟩
    · exact tt_made.mono fun X c _ h => ⟨h.1, fun M xs hrel => by
        obtain ⟨d', k', dt', sv, hc2, -⟩ := (RelWith_table L).1 hrel
        rw [hc] at hc2; cases hc2⟩
    · refine Made.bind' (hx st (TermTable.Le.refl _)) fun y st1 h1 hy => ?_
      have hm := tableCap_made (P := fun t y => Ty.maxItemsOk n t y) hc (fun hb => capT_made n k hb)
        (fun hb => capT_made n w hb) n (hy _ (TermTable.Le.refl _)).1
      exact hm.mono fun X c hX h => ⟨h.1, fun M tb hr => by
        rw [h.2 M tb (by rw [(hy X (hm.le.trans hX)).2 M]; exact hr)]; simp only [Ty.maxItemsOk]⟩
  | .tuple ts, st, x, w, hx => by
    rw [capT]
    rcases hf : L.find? _ with _ | ⟨d, m⟩
    rotate_left
    · have e := Layout.dtOf_eq hf
      refine (capFieldsWith_made (P := fun t y => Ty.maxItemsOk n t y) _ 0 ts
        (fun t _ y w' st' _ hy => capT_made n t hy) hx 0).mono fun X c _ hc => ⟨hc.1, fun M y hrel => ?_⟩
      obtain ⟨d', m', vals, hf', hv, hr⟩ := (RelWith_tuple L).1 hrel
      rw [hf] at hf'
      obtain ⟨rfl, rfl⟩ : d = d' ∧ m = m' := by simpa using hf'
      simp only [Ty.maxItemsOk_tuple]
      exact hc.2 M vals (by rw [hv, e]) y (by simpa using hr)
    · exact tt_made.mono fun X c _ h => ⟨h.1, fun M y hrel => by
        obtain ⟨d', m', vals, hf', -⟩ := (RelWith_tuple L).1 hrel
        rw [hf] at hf'; cases hf'⟩
  | .adt i a, st, x, w, hx => by
    rw [capT]
    rcases hf : L.find? _ with _ | ⟨d, m⟩
    rotate_left
    · have e := Layout.dtOf_eq hf
      refine (capAltsWith_made (P := fun t y => Ty.maxItemsOk n t y) _ 0 _
        (fun _ _ t _ y w' st' _ hy => capT_made n t hy) hx).mono fun X c _ hc => ⟨hc.1, fun M y hrel => ?_⟩
      obtain ⟨d', m', hf', hr⟩ := (RelWith_adt L).1 hrel
      rw [hf] at hf'
      obtain ⟨rfl, rfl⟩ : d = d' ∧ m = m' := by simpa using hf'
      simp only [Ty.maxItemsOk_adt]
      exact hc.2 M (Adt.toAlts y) (by rw [e]; exact hr)
    · exact tt_made.mono fun X c _ h => ⟨h.1, fun M y hrel => by
        obtain ⟨d', m', hf', -⟩ := (RelWith_adt L).1 hrel
        rw [hf] at hf'; cases hf'⟩
  | .int, _, _, _, _ | .str, _, _, _, _ | .point _, _, _, _, _ | .span, _, _, _, _ | .bool, _, _, _, _
  | .id, _, _, _, _ | .dsl .., _, _, _, _ | .fn .., _, _, _, _ | .param _, _, _, _, _ => by
    simp only [capT]
    exact tt_made.mono fun X c _ h => ⟨h.1, fun M y _ => by simp [holds_of_true h.2 M, Ty.maxItemsOk]⟩
termination_by t => t.size T

theorem namedT_made (n : Option Nat) (m : Nat) : (t : Ty) → {st : TermTable} → {x : B (Tm (L.sort t))} →
    {w : SolverModel → Val} → BuildsVal st x w →
    Made st (namedT L T n m t x st) (CapClaim (T := T) L (fun t y => Ty.named n m t y) t w)
  | .list t, st, x, w, hx => by
    rw [namedT]
    rcases hc : L.coll? _ _ with _ | ⟨d, k, dt⟩
    · exact tt_made.mono fun X c _ h => ⟨h.1, fun M xs hrel => by
        obtain ⟨d', k', dt', sv, hc2, -⟩ := (RelWith_list L).1 hrel
        rw [hc] at hc2; cases hc2⟩
    · exact (listCap_made hc (fun hb => capT_made n t hb) (some m) hx).mono fun X c _ h => ⟨h.1, fun M xs hr => by
        rw [h.2 M xs hr]; simp only [Ty.named, Written.le]⟩
  | .bag t, st, x, w, hx => by
    rw [namedT]
    rcases hc : L.coll? _ _ with _ | ⟨d, k, dt⟩
    · exact tt_made.mono fun X c _ h => ⟨h.1, fun M xs hrel => by
        obtain ⟨d', k', dt', sv, hc2, -⟩ := (RelWith_bag L).1 hrel
        rw [hc] at hc2; cases hc2⟩
    · exact (bagCap_made hc (fun hb => capT_made n t hb) (some m) hx).mono fun X c _ h => ⟨h.1, fun M xs hr => by
        rw [h.2 M xs hr]; simp only [Ty.named, Written.le]⟩
  | .table k w, st, x, wv, hx => by
    rw [namedT]
    rcases hc : L.coll? _ _ with _ | ⟨d, m', dt⟩
    · exact tt_made.mono fun X c _ h => ⟨h.1, fun M xs hrel => by
        obtain ⟨d', k', dt', sv, hc2, -⟩ := (RelWith_table L).1 hrel
        rw [hc] at hc2; cases hc2⟩
    · refine Made.bind' (hx st (TermTable.Le.refl _)) fun y st1 h1 hy => ?_
      have hm := tableCap_made (T := T) (P := fun t y => Ty.maxItemsOk n t y) hc (fun hb => capT_made n k hb)
        (fun hb => capT_made n w hb) (some m) (hy _ (TermTable.Le.refl _)).1
      exact hm.mono fun X c hX h => ⟨h.1, fun M tb hr => by
        rw [h.2 M tb (by rw [(hy X (hm.le.trans hX)).2 M]; exact hr)]; simp only [Ty.named, Written.le]⟩
  | .tuple _, _, _, _, hx | .adt .., _, _, _, hx | .int, _, _, _, hx | .str, _, _, _, hx | .point _, _, _, _, hx
  | .span, _, _, _, hx | .bool, _, _, _, hx | .id, _, _, _, hx | .dsl .., _, _, _, hx | .fn .., _, _, _, hx
  | .param _, _, _, _, hx => by
    simp only [namedT]
    exact capT_made n _ hx

theorem fieldBoundT_made (w : Written) (j : Nat) (t : Ty) {st : TermTable} {x : B (Tm (L.sort t))}
    {wv : SolverModel → Val} (hx : BuildsVal st x wv) :
    Made st (fieldBoundT L T w j t x st) (CapClaim (T := T) L (fun t y => w.field j t y) t wv) := by
  unfold fieldBoundT
  cases hl : w.fields.lookup j with
  | some m => exact (namedT_made w.maxItems m t hx).mono fun X c _ h => ⟨h.1, fun M y hy => by
      rw [h.2 M y hy]; simp [Written.field, hl]⟩
  | none => exact (capT_made w.maxItems t hx).mono fun X c _ h => ⟨h.1, fun M y hy => by
      rw [h.2 M y hy]; simp [Written.field, hl]⟩

theorem fieldsRT_made (w : Written) (d k : Nat) : (ts : List Ty) → {x : B (Tm (.dt d))} → {wv : SolverModel → Val} →
    {st : TermTable} → BuildsVal st x wv → (j : Nat) →
    Made st (fieldsRT L T w d k ts x j st) fun X c => c.Valid X ∧ ∀ M vals, wv M = .ctor d k vals →
      ∀ y : (Ty.semsWith Dsl.base T ts).1, RelStructureFrees L ts y (vals.drop j) →
      (X.Holds M c ↔ w.fieldsFrom j ts y = true)
  | [], x, wv, st, _, j => by
    rw [fieldsRT]
    exact tt_made.mono fun X c _ h => ⟨h.1, fun M _ _ _ _ => iff_of_true (holds_of_true h.2 M) rfl⟩
  | t :: ts, x, wv, st, hx, j => by
    rw [fieldsRT]
    refine Made.bind' (fieldBoundT_made w j t (buildsVal_bindSel (s := L.sort t) (k := k) (j := j) hx))
      fun c st1 h1 hc => ?_
    refine Made.bind' (fieldsRT_made w d k ts (hx.le h1) (j + 1)) fun r st2 h2 hr => ?_
    have hm := B.andT_holds ((hc _ h2).1) (hr _ (TermTable.Le.refl _)).1
    refine hm.mono fun X a hX ha => ⟨ha.1, fun M vals hw y hy => ?_⟩
    have l2 := hm.le.trans hX
    obtain ⟨y0, ys⟩ := y
    obtain ⟨v, vs, hd, hv, hvs⟩ := hy
    have hj : vals[j]? = some v := by
      have := List.getElem?_drop (xs := vals) (i := j) (j := 0); rw [hd] at this; simpa using this.symm
    have hj1 : vals.drop (j + 1) = vs := by rw [← List.drop_drop, hd]; rfl
    have hsel : M.sel d k j (wv M) = v := by rw [hw]; simp [hj]
    rw [ha.2 M, (hc X (h2.trans l2)).2 M y0 (by simp only [hsel]; exact hv),
      (hr X l2).2 M vals hw ys (by rw [hj1]; exact hvs)]
    simp only [Written.fieldsFrom, Bool.and_eq_true]

theorem altsRT_made (w : Written) (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → {x : B (Tm (.dt d))} →
    {wv : SolverModel → Val} → {st : TermTable} → BuildsVal st x wv →
    Made st (altsRT L T w d k vs x st) fun X c => c.Valid X ∧ ∀ M (y : (Ty.semAltsWith Dsl.base T vs).1),
      RelStructureFreeAlts L d k vs y (wv M) → (X.Holds M c ↔ w.alts vs y = true)
  | _, [], x, wv, st, _ => by
    rw [altsRT]
    exact tt_made.mono fun X c _ h => ⟨h.1, fun M y _ => nomatch y⟩
  | k, ⟨_, fs⟩ :: vs, x, wv, st, hx => by
    rw [altsRT]
    refine Made.bind' (fieldsRT_made w d k (fs.map Field.ty) hx 0) fun cf st1 h1 hcf => ?_
    refine Made.bind' (altsRT_made w d (k + 1) vs (hx.le h1)) fun ca st2 h2 hca => ?_
    have hm := iteT_made (buildsVal_bindIs (k := k) (hx.le (h1.trans h2))) ((hcf _ h2).1)
      (hca _ (TermTable.Le.refl _)).1
    refine hm.mono fun X c hX hc => ⟨hc.1, fun M y hy => ?_⟩
    have l2 := hm.le.trans hX
    rw [hc.2 M]
    cases y with
    | inl y =>
      obtain ⟨vals, hv, hr⟩ := hy
      simp only [hv, Val.is, beq_self_eq_true, Bool.and_self, toBool_bool, ite_true, Written.alts]
      exact (hcf X (h2.trans l2)).2 M vals hv y (by simpa using hr)
    | inr y =>
      obtain ⟨k', vals, hk, hv⟩ := relDAlts_ctor d (k + 1) vs y _ hy
      have hne : ((wv M).is d k) = false := by simp [hv, Val.is]; omega
      simp only [hne, toBool_bool, Bool.false_eq_true, ite_false, Written.alts]
      exact (hca X l2).2 M y hy

theorem dataT_made (w : Written) : (t : Ty) → {st : TermTable} → {x : B (Tm (L.sort t))} →
    {wv : SolverModel → Val} → BuildsVal st x wv →
    Made st (dataT L T w t x st) (CapClaim (T := T) L (fun t y => w.data t y) t wv)
  | .adt i a, st, x, wv, hx => by
    rw [dataT]
    rcases hf : L.find? _ with _ | ⟨d, m⟩
    · exact tt_made.mono fun X c _ h => ⟨h.1, fun M y hrel => by
        obtain ⟨d', m', hf', -⟩ := (RelWith_adt L).1 hrel
        rw [hf] at hf'; cases hf'⟩
    · have e := Layout.dtOf_eq hf
      refine (altsRT_made w _ 0 _ hx).mono fun X c _ hc => ⟨hc.1, fun M y hrel => ?_⟩
      obtain ⟨d', m', hf', hr⟩ := (RelWith_adt L).1 hrel
      rw [hf] at hf'
      obtain ⟨rfl, rfl⟩ : d = d' ∧ m = m' := by simpa using hf'
      exact hc.2 M (Adt.toAlts y) (by rw [e]; exact hr)
  | .tuple _, _, _, _, hx | .list _, _, _, _, hx | .bag _, _, _, _, hx | .table .., _, _, _, hx
  | .int, _, _, _, hx | .str, _, _, _, hx | .point _, _, _, _, hx | .span, _, _, _, hx | .bool, _, _, _, hx
  | .id, _, _, _, hx | .dsl .., _, _, _, hx | .fn .., _, _, _, hx | .param _, _, _, _, hx => by
    simp only [dataT]
    exact capT_made w.maxItems _ hx

theorem instancesOf_all {d e : Ty} (m : MachineV T d e) (tbl : m.table.den0 T)
    (Q : m.key.den0 T → m.state.den0 T → Bool) :
    (instancesOf m tbl).length = tbl.1.length ∧
      ((instancesOf m tbl).all (fun i => Q i.key i.state) = true ↔ ∀ e ∈ tbl.1, Q e.1 e.2 = true) := by
  have hp := List.mergeSort_perm (tbl.1.map fun (k, x) => instOf m k x) (keyLE m)
  refine ⟨by simp [instancesOf, hp.length_eq], ?_⟩
  rw [instancesOf, List.all_eq_true]
  constructor
  · intro h e he
    exact h (instOf m e.1 e.2) (hp.mem_iff.2 (List.mem_map.2 ⟨e, he, rfl⟩))
  · intro h i hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 hi)
    exact h e he

theorem instancesT_made (w : Written) {v : ServiceV T} : (ms : List (MachineV T v.data v.event)) →
    (xs : PerMachine (fun m => Tm (L.sort m.table)) ms) → {st : TermTable} → (∀ p ∈ xs.toSigma, p.2.Valid st) →
    Made st (instancesT L w ms xs st) fun X c => c.Valid X ∧ ∀ M (sms : Step.Machines ms),
      MachinesRel X M L ms xs sms → (X.Holds M c ↔ w.instances ms sms = true)
  | [], .nil, st, _ => by
    rw [instancesT]
    exact tt_made.mono fun X c _ h => ⟨h.1, fun M sms _ => by
      cases sms; exact iff_of_true (holds_of_true h.2 M) rfl⟩
  | m :: ms, .cons x xs, st, hv => by
    rw [instancesT]
    have hx : x.Valid st := hv ⟨_, x⟩ List.mem_cons_self
    have rest : ∀ c st1, st.Le st1 → (∀ X, st1.Le X → c.Valid X ∧ ∀ M (tb : m.table.den0 T),
        RelStructureFree L (.table m.key m.state) tb (X.den M x.id) →
        (X.Holds M c ↔ (Written.le (w.machine m.name) tb.1.length && tb.1.all fun e =>
          Ty.maxItemsOk w.maxItems m.key e.1 && Ty.maxItemsOk w.maxItems m.state e.2) = true)) →
        Made st1 ((do B.andT c (← instancesT L w ms xs)) st1) fun X c => c.Valid X ∧ ∀ M (sms : Step.Machines (m :: ms)),
          MachinesRel X M L (m :: ms) (.cons x xs) sms → (X.Holds M c ↔ w.instances (m :: ms) sms = true) := by
      intro c st1 h1 hc
      refine Made.bind' (instancesT_made w ms xs fun p hp => (hv p (List.mem_cons_of_mem _ hp)).le h1)
        fun r st2 h2 hr => ?_
      have hm := B.andT_holds ((hc _ h2).1) (hr _ (TermTable.Le.refl _)).1
      refine hm.mono fun X a hX ha => ⟨ha.1, fun M sms hrel => ?_⟩
      have l2 := hm.le.trans hX
      cases sms with
      | cons insts sms =>
      obtain ⟨⟨tbl, hrl, rfl⟩, hrest⟩ := hrel
      have hD : RelStructureFree L (.table m.key m.state) tbl (X.den M x.id) :=
        relV_up _ m.table_isStructureFree tbl _ hrl
      obtain ⟨hlen, hall⟩ := instancesOf_all m tbl fun a b =>
        Ty.maxItemsOk w.maxItems m.key a && Ty.maxItemsOk w.maxItems m.state b
      rw [ha.2 M, (hc X (h2.trans l2)).2 M tbl hD, (hr X l2).2 M sms hrest]
      simp only [Written.instances, instancesIn_val, Bool.and_eq_true, hlen, hall, List.all_eq_true]
    rcases hcl : L.coll? m.table [m.key, m.state] with _ | ⟨d, k, dt⟩
    · refine Made.bind' tt_made fun c st1 h1 hc => rest c st1 h1 fun X hX => ⟨(hc X hX).1, fun M tb hrel => ?_⟩
      obtain ⟨d', k', dt', sv, hc2, -⟩ := (RelWith_table L).1 hrel
      rw [MachineV.table] at hcl
      rw [hcl] at hc2; cases hc2
    · exact Made.bind' (x := slotsOf (L.dtOf m.table) dt k [L.sort m.key, L.sort m.state] x >>= fun S =>
          slotsCapT (w.machine m.name) k S fun ys => do
            B.andT (← capT L T w.maxItems m.key (pure ys.1)) (← capT L T w.maxItems m.state (pure ys.2.1)))
        (tableCap_made (T := T) (P := fun t y => Ty.maxItemsOk w.maxItems t y) hcl
          (fun hb => capT_made w.maxItems m.key hb) (fun hb => capT_made w.maxItems m.state hb) _ hx) rest

variable (L) in
/-- Whether the data and the machines' tables stay within the written bounds. -/
def boundsT {v : ServiceV T} {t : TermTable} (data : TmIn t (L.sort v.data)) (tables : TablesIn L v.machines t) :
    Grown t (TmIn · .bool) :=
  (B.grown _ (dataT_made (T := T) L.written v.data (buildsVal_pure data.valid))).bind fun h1 c1 =>
  (B.grown _ (instancesT_made L.written v.machines tables.val fun p hp => (tables.valid p hp).le h1)).bind
    fun h2 c2 =>
  G.andT ⟨c1.val.id, (c1.holds _ h2).1⟩ ⟨c2.val.id, (c2.holds _ (.refl _)).1⟩

theorem boundsT_keeps {v : ServiceV T} {t : TermTable} (data : TmIn t (L.sort v.data))
    (tables : TablesIn L v.machines t) :
    (boundsT L data tables).Keeps fun X c => ∀ M (r : v.data.den0 T) (sms : Step.Machines v.machines),
      RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree r) (X.den M data.id) →
      MachinesRel X M L v.machines tables.val sms →
      (X.Holds M c.tm ↔ (L.written.data v.data r && L.written.instances v.machines sms) = true) := by
  unfold boundsT
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t1} h1 c1 hc1 => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t2} h2 c2 hc2 => ?_
  refine (G.andT_holds _ _).mono fun X hX hc M r sms hr hms => ?_
  have l2 : t2.Le X := TermTable.Le.trans (Grown.le _) hX
  have hr' := relV_up _ v.data_isStructureFree r _ hr
  erw [TermTable.den_le (h1.trans (h2.trans l2)) M data.valid.1] at hr'
  rw [hc M, TmIn.tm_mk, TmIn.tm_mk, (hc1 X (h2.trans l2)).2 M r hr', (hc2 X l2).2 M sms hms, Bool.and_eq_true]

theorem inputT_made {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {hc : v.caller.isStructureFree T = true}
    (inp : SymInput L v lf n) {st : TermTable} :
    Made st (inputT L inp st) fun X c => c.Valid X ∧ ∀ M (x : Input v), inp.decode M L hc = some x →
      (X.Holds M c ↔ L.written.input x = true) := by
  have var := fun {t : Ty} {k : Nat} {st : TermTable} =>
    (show BuildsVal st (B.var (L.sort t) k) fun M => M.vars k from fun st' _ =>
      (B.var_made _ k).mono fun _ _ _ h => h)
  cases inp with
  | command i sc si =>
    rw [inputT]
    refine Made.bind' (capT_made L.written.maxItems v.caller var) fun c1 st1 h1 hc1 => ?_
    refine Made.bind' (capT_made L.written.maxItems _ var) fun c2 st2 h2 hc2 => ?_
    have hm := B.andT_holds ((hc1 _ h2).1) (hc2 _ (TermTable.Le.refl _)).1
    refine hm.mono fun X c hX hcX => ⟨hcX.1, fun M x h => ?_⟩
    have l2 := hm.le.trans hX
    obtain ⟨cl, y, rfl, e1, e2⟩ := decode_command h
    rw [hcX.2 M, (hc1 X (h2.trans l2)).2 M _ (relV_up _ _ _ _ e1), (hc2 X l2).2 M _ (relV_up _ _ _ _ e2)]
    simp [Written.input]
  | query i sc si =>
    rw [inputT]
    refine Made.bind' (capT_made L.written.maxItems v.caller var) fun c1 st1 h1 hc1 => ?_
    refine Made.bind' (capT_made L.written.maxItems _ var) fun c2 st2 h2 hc2 => ?_
    have hm := B.andT_holds ((hc1 _ h2).1) (hc2 _ (TermTable.Le.refl _)).1
    refine hm.mono fun X c hX hcX => ⟨hcX.1, fun M x h => ?_⟩
    have l2 := hm.le.trans hX
    obtain ⟨cl, y, rfl, e1, e2⟩ := decode_query h
    rw [hcX.2 M, (hc1 X (h2.trans l2)).2 M _ (relV_up _ _ _ _ e1), (hc2 X l2).2 M _ (relV_up _ _ _ _ e2)]
    simp [Written.input]
  | response k j to value =>
    rw [inputT]
    refine (capT_made L.written.maxItems _ var).mono fun X c _ hcX => ⟨hcX.1, fun M x h => ?_⟩
    obtain ⟨ht, _, y, rfl, -, e1⟩ := decode_response h
    rw [hcX.2 M _ (relV_up _ ht _ _ e1)]
    rfl
  | event i sv =>
    rw [inputT]
    refine (capT_made L.written.maxItems _ var).mono fun X c _ hcX => ⟨hcX.1, fun M x h => ?_⟩
    obtain ⟨y, rfl, e1⟩ := decode_event h
    rw [hcX.2 M _ (relV_up _ _ _ _ e1)]
    rfl
  | clock a =>
    rw [inputT]
    exact tt_made.mono fun X c _ h => ⟨h.1, fun M x hd => by
      obtain ⟨_, rfl, -⟩ := decode_clock hd
      exact iff_of_true (holds_of_true h.2 M) rfl⟩
  | timer j k =>
    rw [inputT]
    refine (capT_made L.written.maxItems _ var).mono fun X c _ hcX => ⟨hcX.1, fun M x h => ?_⟩
    obtain ⟨t, rfl, ht⟩ := decode_timer h
    obtain ⟨rfl, e1⟩ := ht
    rw [hcX.2 M _ (relV_up _ _ _ _ e1)]
    rfl

end

end Tazuna.Smt
