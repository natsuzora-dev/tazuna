import Tazuna.Smt.Term
import Tazuna.Semantics.Forall2

/-! Bags and tables as slots. A collection of type `c` is a value of datatype `d` with one constructor holding `n`
slots, the slot count its layout gives `c`; each slot is a tuple `(occupied, item...)` of datatype `dt`, with one item
term for a bag and a key and a value for a table. The collection is the items of the occupied slots, in any order:
bags and tables have no order a spec can observe. Operations work slot by slot, so their terms stay quantifier-free;
an insertion takes the first free slot, and its condition says one was free. -/

namespace Tazuna.Smt

open Tazuna.Ir (Forall2)

/-- A slot's item terms, one of each sort in `ss` (as `Codes` holds one code per type), so reading an item needs no
fallback and each item is a term of its sort. -/
@[reducible] def SlotItems : List SmtSort → Type
  | [] => Unit
  | s :: ss => TTerm s × SlotItems ss

@[simp] noncomputable def SlotItems.raws : {ss : List SmtSort} → SlotItems ss → List Term
  | [], _ => []
  | _ :: _, (a, xs) => a.raw :: xs.raws

/-- The items' values in the model. -/
@[simp] def SlotItems.denotes (M : Model) : {ss : List SmtSort} → SlotItems ss → List Val
  | [], _ => []
  | _ :: _, (a, xs) => a.denote M :: SlotItems.denotes M xs

@[simp] theorem SlotItems.raws_denotes (M : Model) : {ss : List SmtSort} → (xs : SlotItems ss) →
    Term.denotes M xs.raws = SlotItems.denotes M xs
  | [], _ => rfl
  | _ :: _, (_, xs) => by simp [Term.denotes, SlotItems.raws_denotes M xs]

theorem SlotItems.length_denotes (M : Model) : {ss : List SmtSort} → (xs : SlotItems ss) →
    (SlotItems.denotes M xs).length = ss.length
  | [], _ => rfl
  | _ :: _, (_, xs) => by simp [SlotItems.length_denotes M xs]

/-- The items with their sorts, as a constructor takes its arguments. -/
@[simp] def SlotItems.sigmas : {ss : List SmtSort} → SlotItems ss → List (Σ s, TTerm s)
  | [], _ => []
  | s :: _, (a, xs) => ⟨s, a⟩ :: xs.sigmas

@[simp] theorem SlotItems.raws_sigmas : {ss : List SmtSort} → (xs : SlotItems ss) → xs.sigmas.map (·.2.raw) = xs.raws
  | [], _ => rfl
  | _ :: _, (_, xs) => by simp [SlotItems.raws_sigmas xs]

@[simp] theorem SlotItems.map_sigmas {M : Model} {ss : List SmtSort} (xs : SlotItems ss) :
    xs.sigmas.map (·.2.denote M) = SlotItems.denotes M xs := by
  rw [← TTerm.map_raw_denotes, SlotItems.raws_sigmas, SlotItems.raws_denotes]

/-- `if c then a else b`, item by item. -/
@[simp] def SlotItems.ite (c : TTerm .bool) : {ss : List SmtSort} → SlotItems ss → SlotItems ss → SlotItems ss
  | [], _, _ => ()
  | _ :: _, (a, xs), (b, ys) => (TTerm.ite c a b, SlotItems.ite c xs ys)

/-- Fields `j`, `j + 1`, ... of constructor `k` of the datatype `dt` of `x`, field `j + i` read at sort `ss[i]`. -/
@[simp] def SlotItems.sels (dt k : Nat) (x : TTerm (.dt dt)) : (ss : List SmtSort) → Nat → SlotItems ss
  | [], _ => ()
  | s :: ss, j => (TTerm.sel (s := s) dt k j x, SlotItems.sels dt k x ss (j + 1))

theorem SlotItems.raws_sels (dt k : Nat) (x : TTerm (.dt dt)) : (ss : List SmtSort) → (j : Nat) →
    (SlotItems.sels dt k x ss j).raws = (List.range ss.length).map fun i => Term.sel dt k (i + j) x.raw
  | [], _ => rfl
  | s :: ss, j => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [SlotItems.sels, SlotItems.raws, TTerm.raw, Nat.zero_add, SlotItems.raws_sels dt k x ss (j + 1)]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    congr 1
    omega

/-- The items at an equal sort list. -/
def SlotItems.cast {ss ss' : List SmtSort} (h : ss = ss') (xs : SlotItems ss) : SlotItems ss' := h ▸ xs

@[simp] theorem SlotItems.denotes_cast (M : Model) {ss ss' : List SmtSort} (h : ss = ss') (xs : SlotItems ss) :
    SlotItems.denotes M (xs.cast h) = SlotItems.denotes M xs := by
  subst h; rfl

/-- A slot's occupied flag and its item terms. -/
abbrev Slot (ss : List SmtSort) := TTerm .bool × SlotItems ss

/-- The condition that always holds. -/
def tt : TTerm .bool := .bool true

/-- The `n` slots of the collection `s`, each with items of sorts `ss`. They select from `s` `n * (ss.length + 1)`
times, so `s` is shared. -/
def slotsOf (d dt n : Nat) (ss : List SmtSort) (s : TTerm (.dt d)) : List (Slot ss) :=
  (List.range n).map fun i =>
    let x : TTerm (.dt dt) := .sel d 0 i s.share
    (.sel dt 0 0 x, SlotItems.sels dt 0 x ss 1)

/-- A slot as a value of the slot datatype `dt`: its flag, then its items. -/
def slotTerm {ss : List SmtSort} (dt : Nat) (sl : Slot ss) : Σ s, TTerm s := ⟨.dt dt, .ctor dt 0 (⟨.bool, sl.1⟩ :: sl.2.sigmas)⟩

/-- The collection holding these slots, shared: the next operation on it selects each slot. -/
def slotsTerm {ss : List SmtSort} (d dt : Nat) (S : List (Slot ss)) : TTerm (.dt d) :=
  TTerm.share (.ctor d 0 (S.map (slotTerm dt)))

@[simp] def sumT : List (TTerm .int) → TTerm .int
  | [] => .int 0
  | a :: r => .add a (sumT r)

@[simp] def anyT : List (TTerm .bool) → TTerm .bool
  | [] => .bool false
  | a :: r => .or a (anyT r)

@[simp] def allT : List (TTerm .bool) → TTerm .bool
  | [] => .bool true
  | a :: r => .and a (allT r)

/-- The slots with `x` in the first free one, after the pending flag `p` (whether `x` still waits for a slot); the
second result is whether it still waits after the last slot. The flags are shared: each slot's flag holds every
earlier slot's, and its `here` guards every item. -/
def insertSlots {ss : List SmtSort} (x : SlotItems ss) : TTerm .bool → List (Slot ss) → List (Slot ss) × TTerm .bool
  | p, [] => ([], p)
  | p, (f, ys) :: S =>
    let here := TTerm.share (.and p (.not f))
    let (S', p') := insertSlots x (TTerm.share (.and p f)) S
    ((.or f here, SlotItems.ite here x ys) :: S', p')

/-- The slots `T` with the items of each occupied slot of `S` in the first free slot in turn, shared after each
insertion; the second result is that each found one. -/
def moveAll {ss : List SmtSort} (d dt : Nat) : List (Slot ss) → List (Slot ss) → List (Slot ss) × TTerm .bool
  | T, [] => (T, .bool true)
  | T, (f, xs) :: S =>
    let (T', p) := insertSlots xs f T
    let (T'', c) := moveAll d dt (slotsOf d dt T'.length ss (slotsTerm d dt T')) S
    (T'', .and (.not p) c)

/-- The slots `S` carried into `n` slots of the collection datatype `d`: padded with free slots holding `dflt` when
they fit, else moved one by one into `n` free slots, with the condition that the occupied ones fit. -/
def resizeSlots {ss : List SmtSort} (d dt : Nat) (dflt : SlotItems ss) (n : Nat) (S : List (Slot ss)) :
    List (Slot ss) × TTerm .bool :=
  if S.length ≤ n then (S ++ List.replicate (n - S.length) (.bool false, dflt), .bool true)
  else moveAll d dt (List.replicate n (.bool false, dflt)) S

/-! What slots denote: each slot's flag a Bool and its items values; the collection is the items of the occupied
ones. -/

/-- The item values of the occupied slots. -/
def occupied (sv : List (Bool × List Val)) : List (List Val) :=
  sv.filterMap fun (b, vs) => if b then some vs else none

/-- The slot terms denote these flags and items. -/
def SlotsDen {ss : List SmtSort} (M : Model) : List (Slot ss) → List (Bool × List Val) → Prop
  | [], [] => True
  | (f, xs) :: S, (b, vs) :: sv => f.denote M = .bool b ∧ SlotItems.denotes M xs = vs ∧ SlotsDen M S sv
  | _, _ => False

/-- A collection value with these slots. -/
def slotsVal (d dt : Nat) (sv : List (Bool × List Val)) : Val := .ctor d 0 (sv.map fun (b, vs) => .ctor dt 0 (.bool b :: vs))

section
variable {M : Model} {ss : List SmtSort}

theorem denotes_eq_map (ts : List Term) : Term.denotes M ts = ts.map (Term.denote M) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.denotes, ih]

-- SMT-LIB leaves a selector on a field its constructor lacks to the model, and the default stands for that value.
set_option linter.tazuna.silentDefault false in
theorem sel_ctor {s : SmtSort} {x : TTerm s} {d k : Nat} {vs : List Val} (j : Nat) (h : x.denote M = .ctor d k vs) :
    (Term.sel d k j x.raw).denote M = vs[j]?.getD default := by
  simp [Term.denote, h]

set_option linter.tazuna.silentDefault false in
theorem sel_ctorT {s : SmtSort} {d k : Nat} {x : TTerm (.dt d)} {vs : List Val} (j : Nat) (h : x.denote M = .ctor d k vs) :
    (TTerm.sel (s := s) d k j x).denote M = vs[j]?.getD default := by
  simp [TTerm.denote, h]

theorem slotsDen_length : {S : List (Slot ss)} → {sv : List (Bool × List Val)} → SlotsDen M S sv → S.length = sv.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, _, h⟩ => by simp [slotsDen_length h]

/-- The slot term at index `m` of the collection `s`. -/
def slotAt (d dt : Nat) (ss : List SmtSort) (s : TTerm (.dt d)) (m : Nat) : Slot ss :=
  let x : TTerm (.dt dt) := .sel d 0 m s
  (.sel dt 0 0 x, SlotItems.sels dt 0 x ss 1)

theorem slotsOf_den (d dt : Nat) (ss : List SmtSort) (s : TTerm (.dt d)) (sv : List (Bool × List Val))
    (hs : s.denote M = slotsVal d dt sv) (hw : ∀ p ∈ sv, p.2.length = ss.length) :
    SlotsDen M (slotsOf d dt sv.length ss s) sv := by
  have key : ∀ (s : TTerm (.dt d)) (k : Nat) (rest : List (Bool × List Val)), (∀ p ∈ rest, p.2.length = ss.length) →
      (∀ i (h : i < rest.length), (TTerm.sel (s := .dt dt) d 0 (k + i) s).denote M = .ctor dt 0 (.bool rest[i].1 :: rest[i].2)) →
      SlotsDen M ((List.range rest.length).map fun i => slotAt d dt ss s (k + i)) rest := by
    intro s k rest
    induction rest generalizing k with
    | nil => intro _ _; trivial
    | cons p rest ih =>
      intro hw' hi
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      have h0 : (TTerm.sel (s := .dt dt) d 0 (k + 0) s).denote M = .ctor dt 0 (.bool p.1 :: p.2) := hi 0 (by simp)
      refine ⟨show (TTerm.sel (s := .bool) dt 0 0 (TTerm.sel d 0 (k + 0) s)).denote M = _ by rw [sel_ctorT 0 h0]; rfl, ?_, ?_⟩
      · show SlotItems.denotes M (SlotItems.sels dt 0 (TTerm.sel d 0 (k + 0) s) ss 1) = _
        rw [← SlotItems.raws_denotes, SlotItems.raws_sels, denotes_eq_map, List.map_map]
        have hl := hw' p (by simp)
        apply List.ext_getElem (by simp [hl])
        intro j h1 h2
        simp only [List.getElem_map, List.getElem_range, Function.comp]
        erw [sel_ctor (j + 1) h0]
        simp [h2]
      · have e : ((fun i => slotAt d dt ss s (k + i)) ∘ Nat.succ) = fun i => slotAt d dt ss s (k + 1 + i) := by
          funext i; simp only [Function.comp]; congr 1; omega
        rw [e]
        exact ih (k + 1) (fun q hq => hw' q (by simp [hq])) (fun i h => by
          have := hi (i + 1) (by simp; omega)
          rw [show k + 1 + i = k + (i + 1) by omega]
          simpa using this)
  have := key s.share 0 sv hw (fun i h => by simp [TTerm.denote, hs, slotsVal, h])
  simpa [slotsOf, slotAt] using this

theorem denotes_slots (dt : Nat) : {S : List (Slot ss)} → {sv : List (Bool × List Val)} → SlotsDen M S sv →
    (S.map (slotTerm dt)).map (·.2.denote M) = sv.map fun (b, vs) => .ctor dt 0 (.bool b :: vs)
  | [], [], _ => rfl
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hx, h⟩ => by
    simp only [List.map_cons, slotTerm, TTerm.denotes, TTerm.denote, hf, hx, denotes_slots dt h, TTerm.denotes_eq_map, SlotItems.map_sigmas]

theorem slotsTerm_den (d dt : Nat) {S : List (Slot ss)} {sv : List (Bool × List Val)} (h : SlotsDen M S sv) :
    (slotsTerm d dt S).denote M = slotsVal d dt sv := by
  simp only [slotsTerm, TTerm.denote_share, slotsVal, TTerm.denote, denotes_slots dt h, TTerm.denotes_eq_map]

/-- The number of occupied slots. -/
def sizeT (S : List (Slot ss)) : TTerm .int := sumT (S.map fun (f, _) => .ite f (.int 1) (.int 0))
def countT (S : List (Slot ss)) (qs : List (TTerm .bool)) : TTerm .int :=
  sumT (List.zipWith (fun (f, _) q => .ite (.and f q) (.int 1) (.int 0)) S qs)
def anySlotT (S : List (Slot ss)) (qs : List (TTerm .bool)) : TTerm .bool :=
  anyT (List.zipWith (fun (f, _) q => .and f q) S qs)
def allSlotT (S : List (Slot ss)) (qs : List (TTerm .bool)) : TTerm .bool :=
  allT (List.zipWith (fun (f, _) q => .or (.not f) q) S qs)
def filterSlots (S : List (Slot ss)) (qs : List (TTerm .bool)) : List (Slot ss) :=
  List.zipWith (fun (f, xs) q => (.and f q, xs)) S qs

theorem sizeT_den : {S : List (Slot ss)} → {sv : List (Bool × List Val)} → SlotsDen M S sv →
    (sizeT S).denote M = .int (occupied sv).length
  | [], [], _ => rfl
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, _, h⟩ => by
    have := sizeT_den h
    simp only [sizeT, sumT, List.map_cons, TTerm.denote, hf, Val.toBool, Val.toInt] at this ⊢
    rw [this]; cases b
    · simp [occupied]
    · simp [occupied]; omega

/-- The slots denote `sv`; the occupied ones hold the items `ys` in order, related by `E`, and there each `q`, the
term of a function at the slot's item, denotes a value that `V` relates to the item. Every operation that applies a
function slot by slot rests on this relation. -/
def AlignedV {α : Type} {s : SmtSort} (M : Model) (E : α → List Val → Prop) (V : α → Val → Prop) :
    List (Slot ss) → List (TTerm s) → List (Bool × List Val) → List α → Prop
  | [], [], [], [] => True
  | (f, xs) :: S, _ :: qs, (false, vs) :: sv, ys =>
    f.denote M = .bool false ∧ SlotItems.denotes M xs = vs ∧ AlignedV M E V S qs sv ys
  | (f, xs) :: S, q :: qs, (true, vs) :: sv, y :: ys =>
    f.denote M = .bool true ∧ SlotItems.denotes M xs = vs ∧ E y vs ∧ V y (q.denote M) ∧ AlignedV M E V S qs sv ys
  | _, _, _, _ => False

/-- `AlignedV` for a predicate: each `q` denotes `P` of its item. -/
abbrev Aligned {α : Type} (M : Model) (E : α → List Val → Prop) (P : α → Bool) :=
  AlignedV (ss := ss) (s := .bool) M E (fun y v => v = .bool (P y))

/-- Occupied slots hold the items `ys` in order, related by `E`. -/
def Holds2 {α : Type} (E : α → List Val → Prop) (ys : List α) (sv : List (Bool × List Val)) : Prop :=
  Forall2 E ys (occupied sv)

section
variable {α : Type} {E : α → List Val → Prop} {P : α → Bool}

theorem countT_den : {S : List (Slot ss)} → {qs : List (TTerm .bool)} → {sv : List (Bool × List Val)} → {ys : List α} →
    Aligned M E P S qs sv ys → (countT S qs).denote M = .int (ys.filter P).length
  | [], [], [], [], _ => rfl
  | (f, xs) :: S, q :: qs, (false, vs) :: sv, ys, ⟨hf, _, h⟩ => by
    have := countT_den h
    simp only [countT, sumT, List.zipWith_cons_cons, TTerm.denote, hf, Val.toBool, Val.toInt] at this ⊢
    rw [this]; simp
  | (f, xs) :: S, q :: qs, (true, vs) :: sv, y :: ys, ⟨hf, _, _, hq, h⟩ => by
    have := countT_den h
    simp only [countT, sumT, List.zipWith_cons_cons, TTerm.denote, hf, hq, Val.toBool, Val.toInt] at this ⊢
    rw [this]; cases hP : P y
    · simp [hP]
    · simp [hP]; omega

theorem anySlotT_den : {S : List (Slot ss)} → {qs : List (TTerm .bool)} → {sv : List (Bool × List Val)} → {ys : List α} →
    Aligned M E P S qs sv ys → (anySlotT S qs).denote M = .bool (ys.any P)
  | [], [], [], [], _ => rfl
  | (f, xs) :: S, q :: qs, (false, vs) :: sv, ys, ⟨hf, _, h⟩ => by
    have := anySlotT_den h
    simp only [anySlotT, anyT, List.zipWith_cons_cons, TTerm.denote, hf, Val.toBool] at this ⊢
    rw [this]; simp
  | (f, xs) :: S, q :: qs, (true, vs) :: sv, y :: ys, ⟨hf, _, _, hq, h⟩ => by
    have := anySlotT_den h
    simp only [anySlotT, anyT, List.zipWith_cons_cons, TTerm.denote, hf, hq, Val.toBool] at this ⊢
    rw [this]; simp

theorem allSlotT_den : {S : List (Slot ss)} → {qs : List (TTerm .bool)} → {sv : List (Bool × List Val)} → {ys : List α} →
    Aligned M E P S qs sv ys → (allSlotT S qs).denote M = .bool (ys.all P)
  | [], [], [], [], _ => rfl
  | (f, xs) :: S, q :: qs, (false, vs) :: sv, ys, ⟨hf, _, h⟩ => by
    have := allSlotT_den h
    simp only [allSlotT, allT, List.zipWith_cons_cons, TTerm.denote, hf, Val.toBool] at this ⊢
    rw [this]; simp
  | (f, xs) :: S, q :: qs, (true, vs) :: sv, y :: ys, ⟨hf, _, _, hq, h⟩ => by
    have := allSlotT_den h
    simp only [allSlotT, allT, List.zipWith_cons_cons, TTerm.denote, hf, hq, Val.toBool] at this ⊢
    rw [this]; simp

theorem filterSlots_den : {S : List (Slot ss)} → {qs : List (TTerm .bool)} → {sv : List (Bool × List Val)} → {ys : List α} →
    Aligned M E P S qs sv ys → ∃ sv', SlotsDen M (filterSlots S qs) sv' ∧ Holds2 E (ys.filter P) sv' ∧
      sv'.map (·.2) = sv.map (·.2)
  | [], [], [], [], _ => ⟨[], trivial, by simp [Holds2, occupied, Forall2], rfl⟩
  | (f, xs) :: S, q :: qs, (false, vs) :: sv, ys, ⟨hf, hx, h⟩ => by
    obtain ⟨sv', h1, h2, h3⟩ := filterSlots_den h
    exact ⟨(false, vs) :: sv', ⟨by simp [TTerm.denote, hf, Val.toBool], hx, h1⟩, by simpa [Holds2, occupied] using h2,
      by simp [h3]⟩
  | (f, xs) :: S, q :: qs, (true, vs) :: sv, y :: ys, ⟨hf, hx, he, hq, h⟩ => by
    obtain ⟨sv', h1, h2, h3⟩ := filterSlots_den h
    refine ⟨(P y, vs) :: sv', ⟨by simp [TTerm.denote, hf, hq, Val.toBool], hx, h1⟩, ?_, by simp [h3]⟩
    cases hP : P y <;> simp only [Holds2, occupied, List.filter_cons, hP] at h2 ⊢
    · simpa using h2
    · simpa [Forall2] using ⟨he, h2⟩

end

/-- The guards of per-slot conditions: each must hold where its slot is occupied. -/
def guardsT (S : List (Slot ss)) (cs : List (TTerm .bool)) : TTerm .bool := allT (List.zipWith (fun (f, _) c => .or (.not f) c) S cs)

/-- What inserting `xv` into the slots `sv` gives, with whether it still waits for a slot. -/
def insertVals (xv : List Val) : Bool → List (Bool × List Val) → List (Bool × List Val) × Bool
  | p, [] => ([], p)
  | p, (b, vs) :: sv =>
    let here := p && !b
    let (sv', p') := insertVals xv (p && b) sv
    ((b || here, if here then xv else vs) :: sv', p')

theorem items_ite (c : TTerm .bool) (cb : Bool) (hc : c.denote M = .bool cb) : {ss : List SmtSort} →
    (x ys : SlotItems ss) → SlotItems.denotes M (SlotItems.ite c x ys) = if cb then SlotItems.denotes M x else SlotItems.denotes M ys
  | [], _, _ => by cases cb <;> rfl
  | _ :: _, (a, x), (b, ys) => by
    simp only [SlotItems.ite, SlotItems.denotes, items_ite c cb hc x ys, TTerm.denote, hc, Val.toBool]
    cases cb <;> rfl

theorem insertSlots_den (x : SlotItems ss) (xv : List Val) (hx : SlotItems.denotes M x = xv) :
    {S : List (Slot ss)} → {sv : List (Bool × List Val)} → (p : TTerm .bool) → (pb : Bool) → p.denote M = .bool pb →
    SlotsDen M S sv →
    SlotsDen M (insertSlots x p S).1 (insertVals xv pb sv).1 ∧
      (insertSlots x p S).2.denote M = .bool (insertVals xv pb sv).2
  | [], [], p, pb, hp, _ => ⟨trivial, hp⟩
  | (f, ys) :: S, (b, vs) :: sv, p, pb, hp, ⟨hf, hy, h⟩ => by
    have hpf : (TTerm.share (.and p f)).denote M = .bool (pb && b) := by simp [TTerm.denote, hp, hf, Val.toBool]
    obtain ⟨ih1, ih2⟩ := insertSlots_den x xv hx (pb := pb && b) _ hpf h
    refine ⟨⟨?_, ?_, ih1⟩, ih2⟩
    · simp [TTerm.denote, hf, hp, Val.toBool]
    · have hhere : (TTerm.share (.and p (.not f))).denote M = .bool (pb && !b) := by
        simp [TTerm.denote, hp, hf, Val.toBool]
      rw [items_ite _ _ hhere x ys, hx, hy]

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

/-- The result of the first occupied slot whose hit holds, or `dflt`: of the sort of the default and of every candidate. -/
@[simp] def TTerm.pickT {s : SmtSort} (dflt : TTerm s) : List (TTerm .bool × TTerm .bool × TTerm s) → TTerm s
  | [] => dflt
  | (f, h, r) :: rest => .ite (.and f h) r (TTerm.pickT dflt rest)

theorem aligned_of {α : Type} {s : SmtSort} {E : α → List Val → Prop} {V : α → Val → Prop}
    (G : Slot ss → TTerm s × TTerm .bool → Prop)
    (hG : ∀ sl r y, G sl r → sl.1.denote M = .bool true → E y (SlotItems.denotes M sl.2) → (r.2.denote M).toBool = true →
      V y (r.1.denote M)) :
    {S : List (Slot ss)} → {sv : List (Bool × List Val)} → {ys : List α} → {R : List (TTerm s × TTerm .bool)} →
    SlotsDen M S sv → Holds2 E ys sv → Forall2 G S R → ((guardsT S (R.map (·.2))).denote M).toBool = true →
    AlignedV M E V S (R.map (·.1)) sv ys
  | [], [], [], [], _, _, _, _ => trivial
  | [], [], _ :: _, [], _, h, _, _ => nomatch h
  | (f, xs) :: S, (false, vs) :: sv, ys, r :: R, ⟨hf, hx, h⟩, he, ⟨_, hR⟩, hg => by
    simp only [guardsT, allT, List.map_cons, List.zipWith_cons_cons, TTerm.denote, hf, Val.toBool, Bool.and_eq_true] at hg
    exact ⟨hf, hx, aligned_of G hG h (by simpa [Holds2, occupied] using he) hR hg.2⟩
  | (f, xs) :: S, (true, vs) :: sv, y :: ys, r :: R, ⟨hf, hx, h⟩, he, ⟨hr, hR⟩, hg => by
    simp only [guardsT, allT, List.map_cons, List.zipWith_cons_cons, TTerm.denote, hf, Val.toBool, Bool.and_eq_true, Bool.not_true, Bool.false_or] at hg
    simp only [Holds2, occupied, ite_true, List.filterMap_cons, Forall2] at he
    exact ⟨hf, hx, he.1, hG _ r y hr hf (by rw [hx]; exact he.1) hg.1,
      aligned_of G hG h he.2 hR hg.2⟩
  | (_, _) :: _, (true, _) :: _, [], _, _, he, _, _ => by
    simp [Holds2, occupied, Forall2] at he

theorem anyT_denote : (ts : List (TTerm .bool)) →
    (anyT ts).denote M = .bool (ts.any fun t => (t.denote M).toBool)
  | [] => rfl
  | t :: ts => by simp [anyT, TTerm.denote, anyT_denote ts, Val.toBool]

theorem allT_denote : (ts : List (TTerm .bool)) →
    (allT ts).denote M = .bool (ts.all fun t => (t.denote M).toBool)
  | [] => rfl
  | t :: ts => by simp [allT, TTerm.denote, allT_denote ts, Val.toBool]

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

theorem aligned_map {α : Type} {s : SmtSort} {E : α → List Val → Prop} {V : α → Val → Prop} (Q : SlotItems ss → TTerm s)
    (hQ : ∀ y (xs : SlotItems ss), E y (SlotItems.denotes M xs) → V y ((Q xs).denote M)) :
    {S : List (Slot ss)} → {sv : List (Bool × List Val)} → {ys : List α} → SlotsDen M S sv → Holds2 E ys sv →
    AlignedV M E V S (S.map fun sl => Q sl.2) sv ys
  | [], [], [], _, _ => trivial
  | [], [], _ :: _, _, h => nomatch h
  | (f, xs) :: S, (false, vs) :: sv, ys, ⟨hf, hx, h⟩, he =>
    ⟨hf, hx, aligned_map Q hQ h (by simpa [Holds2, occupied] using he)⟩
  | (f, xs) :: S, (true, vs) :: sv, y :: ys, ⟨hf, hx, h⟩, he => by
    simp only [Holds2, occupied, ite_true, List.filterMap_cons, Forall2] at he
    exact ⟨hf, hx, he.1, hQ y xs (by rw [hx]; exact he.1), aligned_map Q hQ h he.2⟩
  | (_, _) :: _, (true, _) :: _, [], _, he => by simp [Holds2, occupied, Forall2] at he

theorem alignedV_mono {α : Type} {s : SmtSort} {E : α → List Val → Prop} {V V' : α → Val → Prop}
    (h : ∀ y v, V y v → V' y v) : {S : List (Slot ss)} → {qs : List (TTerm s)} → {sv : List (Bool × List Val)} → {ys : List α} →
    AlignedV M E V S qs sv ys → AlignedV M E V' S qs sv ys
  | [], [], [], [], _ => trivial
  | (_, _) :: _, _ :: _, (false, _) :: _, _, ⟨hf, hx, ha⟩ => ⟨hf, hx, alignedV_mono h ha⟩
  | (_, _) :: _, _ :: _, (true, _) :: _, _ :: _, ⟨hf, hx, he, hq, ha⟩ => ⟨hf, hx, he, h _ _ hq, alignedV_mono h ha⟩

theorem alignedV_mapq {α : Type} {s s' : SmtSort} {E : α → List Val → Prop} {V V' : α → Val → Prop}
    (Q : TTerm s → TTerm s')
    (hQ : ∀ y q, V y (q.denote M) → V' y ((Q q).denote M)) :
    {S : List (Slot ss)} → {qs : List (TTerm s)} → {sv : List (Bool × List Val)} → {ys : List α} →
    AlignedV M E V S qs sv ys → AlignedV M E V' S (qs.map Q) sv ys
  | [], [], [], [], _ => trivial
  | (_, _) :: _, _ :: _, (false, _) :: _, _, ⟨hf, hx, ha⟩ => ⟨hf, hx, alignedV_mapq Q hQ ha⟩
  | (_, _) :: _, _ :: _, (true, _) :: _, _ :: _, ⟨hf, hx, he, hq, ha⟩ => ⟨hf, hx, he, hQ _ _ hq, alignedV_mapq Q hQ ha⟩

/-- The sum of the Int terms of the occupied slots. -/
def sumSlotT (S : List (Slot ss)) (qs : List (TTerm .int)) : TTerm .int :=
  sumT (List.zipWith (fun (f, _) q => .ite f q (.int 0)) S qs)

theorem sumSlotT_den {α : Type} {E : α → List Val → Prop} {g : α → Int} :
    {S : List (Slot ss)} → {qs : List (TTerm .int)} → {sv : List (Bool × List Val)} → {ys : List α} →
    AlignedV M E (fun y v => v = .int (g y)) S qs sv ys → (sumSlotT S qs).denote M = .int (ys.map g).sum
  | [], [], [], [], _ => rfl
  | (f, xs) :: S, q :: qs, (false, vs) :: sv, ys, ⟨hf, _, h⟩ => by
    have := sumSlotT_den h
    simp only [sumSlotT, sumT, List.zipWith_cons_cons, TTerm.denote, hf, Val.toBool, Val.toInt] at this ⊢
    rw [this]; simp
  | (f, xs) :: S, q :: qs, (true, vs) :: sv, y :: ys, ⟨hf, _, _, hq, h⟩ => by
    have := sumSlotT_den h
    simp only [sumSlotT, sumT, List.zipWith_cons_cons, TTerm.denote, hf, hq, Val.toBool, Val.toInt] at this ⊢
    rw [this]; simp

/-- The slots with each one's items replaced by `N` of its items and its term in `qs`; flags stay. -/
def mapSlots {s : SmtSort} {ss' : List SmtSort} (N : SlotItems ss → TTerm s → SlotItems ss') (S : List (Slot ss))
    (qs : List (TTerm s)) : List (Slot ss') :=
  List.zipWith (fun (f, xs) q => (f, N xs q)) S qs

theorem mapSlots_den {α β : Type} {s : SmtSort} {E : α → List Val → Prop} {V : α → Val → Prop}
    {E' : β → List Val → Prop} {ss' : List SmtSort} (g : α → β) (N : SlotItems ss → TTerm s → SlotItems ss')
    (hN : ∀ y (xs : SlotItems ss) q, E y (SlotItems.denotes M xs) → V y (q.denote M) → E' (g y) (SlotItems.denotes M (N xs q))) :
    {S : List (Slot ss)} → {qs : List (TTerm s)} → {sv : List (Bool × List Val)} → {ys : List α} →
    AlignedV M E V S qs sv ys → ∃ sv', SlotsDen M (mapSlots N S qs) sv' ∧ sv'.length = sv.length ∧
      (∀ p ∈ sv', p.2.length = ss'.length) ∧ Holds2 E' (ys.map g) sv'
  | [], [], [], [], _ => ⟨[], trivial, rfl, by simp, by simp [Holds2, occupied, Forall2]⟩
  | (f, xs) :: S, q :: qs, (false, vs) :: sv, ys, ⟨hf, _, h⟩ => by
    obtain ⟨sv', h1, h2, h3, h4⟩ := mapSlots_den g N hN h
    refine ⟨(false, SlotItems.denotes M (N xs q)) :: sv', ⟨hf, rfl, h1⟩, by simp [h2], ?_, by simpa [Holds2, occupied] using h4⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by rw [SlotItems.length_denotes], h3⟩
  | (f, xs) :: S, q :: qs, (true, vs) :: sv, y :: ys, ⟨hf, hx, he, hq, h⟩ => by
    obtain ⟨sv', h1, h2, h3, h4⟩ := mapSlots_den g N hN h
    refine ⟨(true, SlotItems.denotes M (N xs q)) :: sv', ⟨hf, rfl, h1⟩, by simp [h2], ?_, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by rw [SlotItems.length_denotes], h3⟩
    · simp only [Holds2, occupied, ite_true, List.filterMap_cons, List.map_cons, Forall2] at h4 ⊢
      exact ⟨hN y xs q (hx ▸ he) hq, h4⟩

/-- `mapSlots_den` for records seen as slots: `N` makes from each record and its term a record of another kind with the
same flag. -/
theorem zipView_den {α β γ δ : Type} {s : SmtSort} {ss' : List SmtSort} {E : α → List Val → Prop} {V : α → Val → Prop}
    {E' : β → List Val → Prop} (g : α → β) (view : γ → Slot ss) (view' : δ → Slot ss') (N : γ → TTerm s → δ)
    (hf : ∀ c q, (view' (N c q)).1 = (view c).1)
    (hN : ∀ y c q, E y (SlotItems.denotes M (view c).2) → V y (q.denote M) →
      E' (g y) (SlotItems.denotes M (view' (N c q)).2)) :
    {S : List γ} → {qs : List (TTerm s)} → {sv : List (Bool × List Val)} → {ys : List α} →
    AlignedV M E V (S.map view) qs sv ys → ∃ sv', SlotsDen M ((List.zipWith N S qs).map view') sv' ∧
      sv'.length = sv.length ∧ (∀ p ∈ sv', p.2.length = ss'.length) ∧ Holds2 E' (ys.map g) sv'
  | [], [], [], [], _ => ⟨[], trivial, rfl, by simp, by simp [Holds2, occupied, Forall2]⟩
  | c :: S, q :: qs, (b, vs) :: sv, ys, h0 => by
    have hl : (SlotItems.denotes M (view' (N c q)).2).length = ss'.length := by
      rw [SlotItems.length_denotes]
    have hd : ∀ {sv' : List (Bool × List Val)}, (view c).1.denote M = .bool b →
        SlotsDen M ((List.zipWith N S qs).map view') sv' →
        SlotsDen M ((List.zipWith N (c :: S) (q :: qs)).map view') ((b, SlotItems.denotes M (view' (N c q)).2) :: sv') := by
      intro sv' hfc h
      have hfn : (view' (N c q)).1.denote M = .bool b := by rw [hf]; exact hfc
      show SlotsDen M (view' (N c q) :: (List.zipWith N S qs).map view') _
      revert hfn; generalize view' (N c q) = sl; intro hfn; exact ⟨hfn, rfl, h⟩
    cases b with
    | false =>
      obtain ⟨hfc, -, h⟩ : (view c).1.denote M = .bool false ∧ SlotItems.denotes M (view c).2 = vs ∧
          AlignedV M E V (S.map view) qs sv ys := by
        simp only [List.map_cons] at h0; revert h0; generalize view c = sl; intro h0; exact h0
      obtain ⟨sv', h1, h2, h3, h4⟩ := zipView_den g view view' N hf hN h
      refine ⟨_ :: sv', hd hfc h1, by simp [h2], ?_, by simpa [Holds2, occupied] using h4⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hl, h3⟩
    | true =>
      match ys, h0 with
      | y :: ys, h0 =>
        obtain ⟨hfc, hx, he, hq, h⟩ : (view c).1.denote M = .bool true ∧ SlotItems.denotes M (view c).2 = vs ∧ E y vs ∧
            V y (q.denote M) ∧ AlignedV M E V (S.map view) qs sv ys := by
          simp only [List.map_cons] at h0; revert h0; generalize view c = sl; intro h0; exact h0
        obtain ⟨sv', h1, h2, h3, h4⟩ := zipView_den g view view' N hf hN h
        refine ⟨_ :: sv', hd hfc h1, by simp [h2], ?_, ?_⟩
        · simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨hl, h3⟩
        · simp only [Holds2, occupied, ite_true, List.filterMap_cons, List.map_cons, Forall2] at h4 ⊢
          exact ⟨hN y c q (hx ▸ he) hq, h4⟩
      | [], h0 =>
        simp only [List.map_cons] at h0; revert h0; generalize view c = sl; intro h0; exact h0.elim

theorem slotsDen_append : {S : List (Slot ss)} → {sv : List (Bool × List Val)} → {T : List (Slot ss)} →
    {tv : List (Bool × List Val)} → SlotsDen M S sv → SlotsDen M T tv → SlotsDen M (S ++ T) (sv ++ tv)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨hf, hx, h⟩, h' => ⟨hf, hx, slotsDen_append h h'⟩

theorem occupied_append (sv tv : List (Bool × List Val)) : occupied (sv ++ tv) = occupied sv ++ occupied tv := by
  simp [occupied, List.filterMap_append]

/-- With nothing pending, inserting changes no slot. -/
theorem insertVals_false (xv : List Val) : (sv : List (Bool × List Val)) → insertVals xv false sv = (sv, false)
  | [] => rfl
  | (b, vs) :: sv => by simp [insertVals, insertVals_false xv sv]

theorem empty_den (xs : SlotItems ss) : (n : Nat) →
    SlotsDen M (List.replicate n (TTerm.bool false, xs)) (List.replicate n (false, SlotItems.denotes M xs))
  | 0 => trivial
  | n + 1 => ⟨rfl, rfl, empty_den xs n⟩

theorem occupied_empty (vs : List Val) (n : Nat) : occupied (List.replicate n (false, vs)) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, occupied]

end

end Tazuna.Smt
