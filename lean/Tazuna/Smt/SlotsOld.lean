import Tazuna.Smt.EncodeExact

/-! Temporary bridge while the machine side still reads slots by width: the width-indexed slots of untyped item terms
that `Slots` had before slot items were typed by their sorts, under `Old`, with `Slot.toOld` from the typed shape.
Deleted with its last caller. -/

namespace Tazuna.Smt.Old

open Tazuna.Ir

/-- A slot's item terms, as many as its width (Mathlib's `List.Vector` precedent: a list with its length in its type),
so reading an item needs no fallback. -/
abbrev SlotItems (w : Nat) := { xs : List Term // xs.length = w }

instance {w : Nat} : GetElem (SlotItems w) Nat Term fun _ i => i < w where
  getElem xs i h := xs.1[i]'(by rw [xs.2]; exact h)

@[simp] theorem SlotItems.getElem_mk {w : Nat} (xs : List Term) (h : xs.length = w) (i : Nat) (hi : i < w) :
    (⟨xs, h⟩ : SlotItems w)[i] = xs[i]'(by rw [h]; exact hi) := rfl

/-- A slot's occupied flag and its item terms. -/
abbrev Slot (w : Nat) := Term × SlotItems w

theorem SlotItems.one (xs : SlotItems 1) : ∃ a, xs = ⟨[a], rfl⟩ := by
  obtain ⟨_ | ⟨a, _ | _⟩, h⟩ := xs <;> simp at h
  exact ⟨a, rfl⟩

theorem SlotItems.two (xs : SlotItems 2) : ∃ a b, xs = ⟨[a, b], rfl⟩ := by
  obtain ⟨_ | ⟨a, _ | ⟨b, _ | _⟩⟩, h⟩ := xs <;> simp at h
  exact ⟨a, b, rfl⟩

/-- The `n` slots of the collection `s`, each with `w` item terms. They select from `s` `n * (w + 1)` times, so `s`
is shared. -/
def slotsOf (d dt n w : Nat) (s : Term) : List (Slot w) :=
  (List.range n).map fun i =>
    let x := Term.sel d 0 i s.share
    (.sel dt 0 0 x, ⟨(List.range w).map fun j => .sel dt 0 (j + 1) x, by simp⟩)

/-- The collection holding these slots, shared: the next operation on it selects each slot. -/
def slotsTerm {w : Nat} (d dt : Nat) (S : List (Slot w)) : Term :=
  Term.share (.ctor d 0 (S.map fun (f, xs) => .ctor dt 0 (f :: xs.1)))

/-- The slots with `x` in the first free one, after the pending flag `p` (whether `x` still waits for a slot); the
second result is whether it still waits after the last slot. The flags are shared: each slot's flag holds every
earlier slot's, and its `here` guards every item. -/
def insertSlots {w : Nat} (x : SlotItems w) : Term → List (Slot w) → List (Slot w) × Term
  | p, [] => ([], p)
  | p, (f, ys) :: S =>
    let here := Term.share (.and p (.not f))
    let (S', p') := insertSlots x (Term.share (.and p f)) S
    ((.or f here, ⟨List.zipWith (fun a b => Term.ite here a b) x.1 ys.1, by simp [x.2, ys.2]⟩) :: S', p')

/-- The slots `T` with the items of each occupied slot of `S` in the first free slot in turn, shared after each
insertion; the second result is that each found one. -/
def moveAll {w : Nat} (d dt : Nat) : List (Slot w) → List (Slot w) → List (Slot w) × Term
  | T, [] => (T, tt)
  | T, (f, xs) :: S =>
    let (T', p) := insertSlots xs f T
    let (T'', c) := moveAll d dt (slotsOf d dt T'.length w (slotsTerm d dt T')) S
    (T'', .and (.not p) c)

/-! What slots denote: each slot's flag a Bool and its items values; the collection is the items of the occupied
ones. -/

/-- The slot terms denote these flags and items. -/
def SlotsDen {w : Nat} (M : Model) : List (Slot w) → List (Bool × List Val) → Prop
  | [], [] => True
  | (f, xs) :: S, (b, vs) :: sv => f.denote M = .bool b ∧ Term.denotes M xs.1 = vs ∧ SlotsDen M S sv
  | _, _ => False

section
variable {M : Model} {w : Nat}

theorem slotsDen_length : {S : List (Slot w)} → {sv : List (Bool × List Val)} → SlotsDen M S sv → S.length = sv.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, _, h⟩ => by simp [slotsDen_length h]

/-- The slot term at index `m` of the collection `s`. -/
def slotAt (d dt w : Nat) (s : Term) (m : Nat) : Slot w :=
  (.sel dt 0 0 (.sel d 0 m s), ⟨(List.range w).map fun j => .sel dt 0 (j + 1) (.sel d 0 m s), by simp⟩)

theorem slotsOf_den (d dt w : Nat) (s : Term) (sv : List (Bool × List Val)) (hs : s.denote M = slotsVal d dt sv)
    (hw : ∀ p ∈ sv, p.2.length = w) : SlotsDen M (slotsOf d dt sv.length w s) sv := by
  have key : ∀ (s : Term) (hs : s.denote M = slotsVal d dt sv) (k : Nat) (rest : List (Bool × List Val)), (∀ p ∈ rest, p.2.length = w) →
      (∀ i (h : i < rest.length), (Term.sel d 0 (k + i) s).denote M = .ctor dt 0 (.bool rest[i].1 :: rest[i].2)) →
      SlotsDen M ((List.range rest.length).map fun i => slotAt d dt w s (k + i)) rest := by
    intro s _ k rest
    induction rest generalizing k with
    | nil => intro _ _; trivial
    | cons p rest ih =>
      intro hw' hi
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      have h0 : (Term.sel d 0 (k + 0) s).denote M = .ctor dt 0 (.bool p.1 :: p.2) := hi 0 (by simp)
      refine ⟨show (Term.sel dt 0 0 (Term.sel d 0 (k + 0) s)).denote M = _ by rw [sel_ctor 0 h0]; rfl, ?_, ?_⟩
      · show Term.denotes M ((List.range w).map fun j => Term.sel dt 0 (j + 1) (Term.sel d 0 (k + 0) s)) = _
        rw [denotes_eq_map, List.map_map]
        have hl := hw' p (by simp)
        apply List.ext_getElem (by simp [hl])
        intro j h1 h2
        simp only [List.getElem_map, List.getElem_range, Function.comp]
        rw [sel_ctor (j + 1) h0]
        simp [h2]
      · have e : ((fun i => slotAt d dt w s (k + i)) ∘ Nat.succ) = fun i => slotAt d dt w s (k + 1 + i) := by
          funext i; simp only [Function.comp]; congr 1; omega
        rw [e]
        exact ih (k + 1) (fun q hq => hw' q (by simp [hq])) (fun i h => by
          have := hi (i + 1) (by simp; omega)
          rw [show k + 1 + i = k + (i + 1) by omega]
          simpa using this)
  have := key s.share (by simp [hs]) 0 sv hw (fun i h => by simp [Term.denote, hs, slotsVal, h])
  simpa [slotsOf, slotAt] using this

theorem denotes_slots (dt : Nat) : {S : List (Slot w)} → {sv : List (Bool × List Val)} → SlotsDen M S sv →
    Term.denotes M (S.map fun (f, xs) => Term.ctor dt 0 (f :: xs.1)) = sv.map fun (b, vs) => .ctor dt 0 (.bool b :: vs)
  | [], [], _ => rfl
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hx, h⟩ => by
    simp only [List.map_cons, Term.denotes, Term.denote, hf, hx, denotes_slots dt h]

theorem slotsTerm_den (d dt : Nat) {S : List (Slot w)} {sv : List (Bool × List Val)} (h : SlotsDen M S sv) :
    (slotsTerm d dt S).denote M = slotsVal d dt sv := by
  simp only [slotsTerm, Term.denote_share, slotsVal, Term.denote, denotes_slots dt h]

/-- The number of occupied slots. -/
def sizeT (S : List (Slot w)) : Term := sumT (S.map fun (f, _) => .ite f (.int 1) (.int 0))
def countT (S : List (Slot w)) (qs : List Term) : Term :=
  sumT (List.zipWith (fun (f, _) q => .ite (.and f q) (.int 1) (.int 0)) S qs)
def anySlotT (S : List (Slot w)) (qs : List Term) : Term := anyT (List.zipWith (fun (f, _) q => .and f q) S qs)
theorem sizeT_den : {S : List (Slot w)} → {sv : List (Bool × List Val)} → SlotsDen M S sv →
    (sizeT S).denote M = .int (occupied sv).length
  | [], [], _ => rfl
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, _, h⟩ => by
    have := sizeT_den h
    simp only [sizeT, sumT, List.map_cons, Term.denote, hf, Val.toBool, Val.toInt] at this ⊢
    rw [this]; cases b
    · simp [occupied]
    · simp [occupied]; omega

/-- The slots denote `sv`; the occupied ones hold the items `ys` in order, related by `E`, and there each `q`, the
term of a function at the slot's item, denotes a value that `V` relates to the item. Every operation that applies a
function slot by slot rests on this relation. -/
def AlignedV {α : Type} (M : Model) (E : α → List Val → Prop) (V : α → Val → Prop) :
    List (Slot w) → List Term → List (Bool × List Val) → List α → Prop
  | [], [], [], [] => True
  | (f, xs) :: S, _ :: qs, (false, vs) :: sv, ys =>
    f.denote M = .bool false ∧ Term.denotes M xs = vs ∧ AlignedV M E V S qs sv ys
  | (f, xs) :: S, q :: qs, (true, vs) :: sv, y :: ys =>
    f.denote M = .bool true ∧ Term.denotes M xs = vs ∧ E y vs ∧ V y (q.denote M) ∧ AlignedV M E V S qs sv ys
  | _, _, _, _ => False

/-- `AlignedV` for a predicate: each `q` denotes `P` of its item. -/
abbrev Aligned {α : Type} (M : Model) (E : α → List Val → Prop) (P : α → Bool) :=
  AlignedV (w := w) M E (fun y v => v = .bool (P y))

section
variable {α : Type} {E : α → List Val → Prop} {P : α → Bool}

theorem anySlotT_den : {S : List (Slot w)} → {qs : List Term} → {sv : List (Bool × List Val)} → {ys : List α} →
    Aligned M E P S qs sv ys → (anySlotT S qs).denote M = .bool (ys.any P)
  | [], [], [], [], _ => rfl
  | (f, xs) :: S, q :: qs, (false, vs) :: sv, ys, ⟨hf, _, h⟩ => by
    have := anySlotT_den h
    simp only [anySlotT, anyT, List.zipWith_cons_cons, Term.denote, hf, Val.toBool] at this ⊢
    rw [this]; simp
  | (f, xs) :: S, q :: qs, (true, vs) :: sv, y :: ys, ⟨hf, _, _, hq, h⟩ => by
    have := anySlotT_den h
    simp only [anySlotT, anyT, List.zipWith_cons_cons, Term.denote, hf, hq, Val.toBool] at this ⊢
    rw [this]; simp

end

/-- The guards of per-slot conditions: each must hold where its slot is occupied. -/
def guardsT (S : List (Slot w)) (cs : List Term) : Term := allT (List.zipWith (fun (f, _) c => .or (.not f) c) S cs)

theorem zip_ite (c : Term) (cb : Bool) (hc : c.denote M = .bool cb) : (x ys : List Term) → x.length = ys.length →
    Term.denotes M (List.zipWith (fun a b => Term.ite c a b) x ys) =
      if cb then Term.denotes M x else Term.denotes M ys
  | [], [], _ => by cases cb <;> rfl
  | a :: x, b :: ys, hl => by
    simp only [List.zipWith_cons_cons, Term.denotes, zip_ite c cb hc x ys (by simpa using hl)]
    simp only [Term.denote, hc, Val.toBool]
    cases cb <;> rfl

theorem insertSlots_den (x : SlotItems w) (xv : List Val) (hx : Term.denotes M x.1 = xv) :
    {S : List (Slot w)} → {sv : List (Bool × List Val)} → (p : Term) → (pb : Bool) → p.denote M = .bool pb →
    SlotsDen M S sv →
    SlotsDen M (insertSlots x p S).1 (insertVals xv pb sv).1 ∧
      (insertSlots x p S).2.denote M = .bool (insertVals xv pb sv).2
  | [], [], p, pb, hp, _ => ⟨trivial, hp⟩
  | (f, ys) :: S, (b, vs) :: sv, p, pb, hp, ⟨hf, hy, h⟩ => by
    have hpf : (Term.share (.and p f)).denote M = .bool (pb && b) := by simp [Term.denote, hp, hf, Val.toBool]
    obtain ⟨ih1, ih2⟩ := insertSlots_den x xv hx (pb := pb && b) _ hpf h
    refine ⟨⟨?_, ?_, ih1⟩, ih2⟩
    · simp [Term.denote, hf, hp, Val.toBool]
    · have hhere : (Term.share (.and p (.not f))).denote M = .bool (pb && !b) := by
        simp [Term.denote, hp, hf, Val.toBool]
      rw [zip_ite _ _ hhere x.1 ys.1 (by rw [x.2, ys.2]), hx, hy]

theorem aligned_of {α : Type} {E : α → List Val → Prop} {V : α → Val → Prop} (G : Slot w → Term × Term → Prop)
    (hG : ∀ sl r y, G sl r → sl.1.denote M = .bool true → E y (Term.denotes M sl.2) → (r.2.denote M).toBool = true →
      V y (r.1.denote M)) :
    {S : List (Slot w)} → {sv : List (Bool × List Val)} → {ys : List α} → {R : List (Term × Term)} →
    SlotsDen M S sv → Holds2 E ys sv → Forall2 G S R → ((guardsT S (R.map (·.2))).denote M).toBool = true →
    AlignedV M E V S (R.map (·.1)) sv ys
  | [], [], [], [], _, _, _, _ => trivial
  | [], [], _ :: _, [], _, h, _, _ => nomatch h
  | (f, xs) :: S, (false, vs) :: sv, ys, r :: R, ⟨hf, hx, h⟩, he, ⟨_, hR⟩, hg => by
    simp only [guardsT, allT, List.map_cons, List.zipWith_cons_cons, Term.denote, hf, Val.toBool,
      Bool.and_eq_true] at hg
    exact ⟨hf, hx, aligned_of G hG h (by simpa [Holds2, occupied] using he) hR hg.2⟩
  | (f, xs) :: S, (true, vs) :: sv, y :: ys, r :: R, ⟨hf, hx, h⟩, he, ⟨hr, hR⟩, hg => by
    simp only [guardsT, allT, List.map_cons, List.zipWith_cons_cons, Term.denote, hf, Val.toBool,
      Bool.and_eq_true, Bool.not_true, Bool.false_or] at hg
    simp only [Holds2, occupied, ite_true, List.filterMap_cons, Forall2] at he
    exact ⟨hf, hx, he.1, hG _ r y hr hf (by rw [hx]; exact he.1) hg.1,
      aligned_of G hG h he.2 hR hg.2⟩
  | (_, _) :: _, (true, _) :: _, [], _, _, he, _, _ => by
    simp [Holds2, occupied, Forall2] at he

/-- `mapSlots_den` for records seen as slots: `N` makes from each record and its term a record of another kind with the
same flag. -/
theorem zipView_den {α β γ δ : Type} {w' : Nat} {E : α → List Val → Prop} {V : α → Val → Prop}
    {E' : β → List Val → Prop} (g : α → β) (view : γ → Slot w) (view' : δ → Slot w') (N : γ → Term → δ)
    (hf : ∀ c q, (view' (N c q)).1 = (view c).1)
    (hN : ∀ y c q, E y (Term.denotes M (view c).2.1) → V y (q.denote M) →
      E' (g y) (Term.denotes M (view' (N c q)).2.1)) :
    {S : List γ} → {qs : List Term} → {sv : List (Bool × List Val)} → {ys : List α} →
    AlignedV M E V (S.map view) qs sv ys → ∃ sv', SlotsDen M ((List.zipWith N S qs).map view') sv' ∧
      sv'.length = sv.length ∧ (∀ p ∈ sv', p.2.length = w') ∧ Holds2 E' (ys.map g) sv'
  | [], [], [], [], _ => ⟨[], trivial, rfl, by simp, by simp [Holds2, occupied, Forall2]⟩
  | c :: S, q :: qs, (b, vs) :: sv, ys, h0 => by
    have hl : (Term.denotes M (view' (N c q)).2.1).length = w' := by
      rw [denotes_eq_map, List.length_map, (view' (N c q)).2.2]
    have hd : ∀ {sv' : List (Bool × List Val)}, (view c).1.denote M = .bool b →
        SlotsDen M ((List.zipWith N S qs).map view') sv' →
        SlotsDen M ((List.zipWith N (c :: S) (q :: qs)).map view') ((b, Term.denotes M (view' (N c q)).2.1) :: sv') := by
      intro sv' hfc h
      have hfn : (view' (N c q)).1.denote M = .bool b := by rw [hf]; exact hfc
      show SlotsDen M (view' (N c q) :: (List.zipWith N S qs).map view') _
      revert hfn; generalize view' (N c q) = sl; intro hfn; exact ⟨hfn, rfl, h⟩
    cases b with
    | false =>
      obtain ⟨hfc, -, h⟩ : (view c).1.denote M = .bool false ∧ Term.denotes M (view c).2.1 = vs ∧
          AlignedV M E V (S.map view) qs sv ys := by
        simp only [List.map_cons] at h0; revert h0; generalize view c = sl; intro h0; exact h0
      obtain ⟨sv', h1, h2, h3, h4⟩ := zipView_den g view view' N hf hN h
      refine ⟨_ :: sv', hd hfc h1, by simp [h2], ?_, by simpa [Holds2, occupied] using h4⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hl, h3⟩
    | true =>
      match ys, h0 with
      | y :: ys, h0 =>
        obtain ⟨hfc, hx, he, hq, h⟩ : (view c).1.denote M = .bool true ∧ Term.denotes M (view c).2.1 = vs ∧ E y vs ∧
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

theorem slotsDen_append : {S : List (Slot w)} → {sv : List (Bool × List Val)} → {T : List (Slot w)} →
    {tv : List (Bool × List Val)} → SlotsDen M S sv → SlotsDen M T tv → SlotsDen M (S ++ T) (sv ++ tv)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨hf, hx, h⟩, h' => ⟨hf, hx, slotsDen_append h h'⟩

end

/-- A typed slot read as a width-indexed one: its flag's and items' raw terms. -/
def Slot.toOld {ss : List SmtSort} (sl : Tazuna.Smt.Slot ss) : Slot ss.length :=
  (sl.1.raw, ⟨sl.2.raws, sl.2.length_raws⟩)

theorem slotsDen_toOld {M : Model} {ss : List SmtSort} :
    {S : List (Tazuna.Smt.Slot ss)} → {sv : List (Bool × List Val)} →
    Tazuna.Smt.SlotsDen M S sv → SlotsDen M (S.map Slot.toOld) sv
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hf, hx, h⟩ => ⟨hf, hx, slotsDen_toOld h⟩

theorem slotsOf_toOld {M : Model} {d dt n w : Nat} {ss : List SmtSort} {s : Term} {sv : List (Bool × List Val)}
    (hw : ss.length = w) (h : Tazuna.Smt.SlotsDen M (Tazuna.Smt.slotsOf d dt n ss s) sv) :
    SlotsDen M (slotsOf d dt n w s) sv := by
  subst hw
  have e : (Tazuna.Smt.slotsOf d dt n ss s).map Slot.toOld = slotsOf d dt n ss.length s := by
    simp only [Tazuna.Smt.slotsOf, slotsOf, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Slot.toOld, TTerm.sel, Prod.mk.injEq, true_and]
    exact Subtype.ext (by simp [SlotItems.raws_sels])
  exact e ▸ slotsDen_toOld h

theorem table_mk {L : Layout} {M : Model} {k w : Ty} {x : (Ty.table k w).den} {d n dt : Nat}
    (hc : collD L (.table k w) [k, w] = .ok (d, n, dt)) {S : List (Slot 2)} {sv : List (Bool × List Val)}
    (hS : SlotsDen M S sv) (hl : sv.length = n) (hw : ∀ p ∈ sv, p.2.length = 2) {ys : List (k.den × w.den)}
    (hp : ys.Perm x.1) (hh : Holds2 (ETab L k w) ys sv) :
    Rel M L (.table k w) x ⟨(slotsTerm d dt S)⟩ :=
  ⟨d, n, dt, sv, collD_coll hc, hl, slotsTerm_den d dt hS, hw, ys, hp, hh⟩

def countEqT (eq : Term → Term → Term) (x : Term) (S : List (Slot 1)) : Term := countT S (S.map fun sl => eq x sl.2[0])

section
variable {M : Model}

theorem singleton_terms {xs : SlotItems 1} {z : Val} (h : Term.denotes M xs.1 = [z]) :
    ∃ x, xs = ⟨[x], rfl⟩ ∧ x.denote M = z := by
  obtain ⟨x, rfl⟩ := xs.one
  exact ⟨x, rfl, by simpa [Term.denotes] using h⟩

theorem pair_terms {xs : SlotItems 2} {a b : Val} (h : Term.denotes M xs.1 = [a, b]) :
    ∃ x y, xs = ⟨[x, y], rfl⟩ ∧ x.denote M = a ∧ y.denote M = b := by
  obtain ⟨x, y, rfl⟩ := xs.two
  simp only [Term.denotes, List.cons.injEq, and_true] at h; exact ⟨x, y, rfl, h.1, h.2⟩

theorem moveAll_rel {α : Type} {E : α → List Val → Prop} (d dt : Nat) {w : Nat} :
    {S : List (Slot w)} → {sv : List (Bool × List Val)} → {ys : List α} → SlotsDen M S sv →
    (∀ p ∈ sv, p.2.length = w) → Holds2 E ys sv → {T : List (Slot w)} → {tv : List (Bool × List Val)} →
    {zs : List α} → SlotsDen M T tv → (∀ p ∈ tv, p.2.length = w) → Holds2 E zs tv →
    Holds M (moveAll d dt T S).2 →
    ∃ tv' zs', SlotsDen M (moveAll d dt T S).1 tv' ∧ tv'.length = tv.length ∧ (∀ p ∈ tv', p.2.length = w) ∧
      zs'.Perm (ys ++ zs) ∧ Holds2 E zs' tv'
  | [], [], ys, _, _, hy, T, tv, zs, hT, htw, hz, _ => by
    have : ys = [] := by cases ys <;> simp_all [Holds2, occupied, Forall2]
    subst this; exact ⟨tv, zs, hT, rfl, htw, List.Perm.refl _, hz⟩
  | (f, xs) :: S, (b, vs) :: sv, ys, ⟨hf, hx, hS⟩, hw, hy, T, tv, zs, hT, htw, hz, hc => by
    simp only [moveAll] at hc ⊢
    obtain ⟨hc1, hc2⟩ := (holds_and _ _).1 hc
    have hvs : vs.length = w := hw (b, vs) (by simp)
    have hw' : ∀ p ∈ sv, p.2.length = w := fun q hq => hw q (by simp [hq])
    obtain ⟨h1, h2⟩ := insertSlots_den xs vs hx f b hf hT
    obtain ⟨hl1, hw1⟩ := insertVals_length vs w hvs b tv htw
    have hT1 := slotsOf_den d dt w _ _ (slotsTerm_den d dt h1) hw1
    rw [← slotsDen_length h1] at hT1
    have hp : (insertVals vs b tv).2 = false := by
      simp only [Holds, Term.denote, h2, Val.toBool] at hc1; simpa using hc1
    cases b with
    | false =>
      simp only [insertVals_false] at hT1 hw1 hl1
      obtain ⟨tv2, zs2, h3, h4, h5, h6, h7⟩ :=
        moveAll_rel d dt hS hw' (by simpa [Holds2, occupied] using hy) hT1 hw1 hz hc2
      exact ⟨tv2, zs2, h3, h4, h5, h6, h7⟩
    | true =>
      obtain ⟨y, ys', hey, hy'⟩ : ∃ y ys', ys = y :: ys' ∧ E y vs ∧ Holds2 E ys' sv := by
        cases ys with
        | nil => simp [Holds2, occupied, Forall2] at hy
        | cons y ys' => simp only [Holds2, occupied, ite_true, List.filterMap_cons, Forall2] at hy; exact ⟨y, ys', rfl, hy⟩
      obtain ⟨rfl, hey, hy'⟩ := hey
      obtain ⟨hocc, -⟩ := insertVals_occupied vs true tv
      rw [hp] at hocc
      simp only [and_self, ite_true, List.singleton_append] at hocc
      obtain ⟨zs1, hp1, hh1⟩ := forall2_perm hocc.symm (as := y :: zs) ⟨hy'.1, hz⟩
      obtain ⟨tv2, zs2, h3, h4, h5, h6, h7⟩ := moveAll_rel d dt hS hw' hy'.2 hT1 hw1 hh1 hc2
      refine ⟨tv2, zs2, h3, h4.trans hl1, h5, h6.trans ?_, h7⟩
      exact (List.Perm.append_left ys' hp1).trans List.perm_middle

theorem moveAll_exact (d dt : Nat) {w : Nat} : {S : List (Slot w)} → {sv : List (Bool × List Val)} →
    SlotsDen M S sv → (∀ p ∈ sv, p.2.length = w) → {T : List (Slot w)} → {tv : List (Bool × List Val)} →
    SlotsDen M T tv → (∀ p ∈ tv, p.2.length = w) →
    (Holds M (moveAll d dt T S).2 ↔ (occupied sv).length + (occupied tv).length ≤ tv.length)
  | [], [], _, _, T, tv, _, _ => by
    simp only [moveAll, occupied, List.filterMap_nil, List.length_nil, Nat.zero_add]
    exact ⟨fun _ => occupied_length_le tv, fun _ => holds_tt⟩
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hx, hS⟩, hw, T, tv, hT, htw => by
    simp only [moveAll]
    have hvs : vs.length = w := hw (b, vs) (by simp)
    have hw' : ∀ p ∈ sv, p.2.length = w := fun q hq => hw q (by simp [hq])
    obtain ⟨h1, h2⟩ := insertSlots_den xs vs hx f b hf hT
    obtain ⟨hl1, hw1⟩ := insertVals_length vs w hvs b tv htw
    have hT1 := slotsOf_den d dt w _ _ (slotsTerm_den d dt h1) hw1
    rw [← slotsDen_length h1] at hT1
    have ih := moveAll_exact d dt hS hw' hT1 hw1
    rw [holds_and, ih, hl1]
    obtain ⟨hocc, hp⟩ := insertVals_occupied vs b tv
    have hle := occupied_length_le tv
    cases b with
    | false =>
      simp only [insertVals_false] at hocc ⊢
      simp [Holds, Term.denote, h2, insertVals_false, Val.toBool, occupied]
    | true =>
      have hnot : Holds M (.not (insertSlots xs f T).2) ↔ (occupied tv).length < tv.length := by
        rw [occupied_lt_iff]
        simp only [Holds, Term.denote, h2, hp, Val.toBool, Bool.true_and]
        cases tv.all (·.1) <;> simp
      have hc : (occupied ((true, vs) :: sv)).length = (occupied sv).length + 1 := by simp [occupied]
      rw [hnot, hc]
      have hfit : ∀ (hlt : (occupied tv).length < tv.length),
          (occupied (insertVals vs true tv).1).length = (occupied tv).length + 1 := by
        intro hlt
        have hp' : (insertVals vs true tv).2 = false := by
          rw [hp]; simpa using (occupied_lt_iff tv).1 hlt
        rw [hp'] at hocc
        simp only [and_self, ite_true, List.singleton_append] at hocc
        rw [hocc.length_eq]; rfl
      constructor
      · rintro ⟨hlt, h⟩
        rw [hfit hlt] at h; omega
      · intro h
        have hlt : (occupied tv).length < tv.length := by omega
        exact ⟨hlt, by rw [hfit hlt]; omega⟩
  | [], _ :: _, h, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _ => h.elim

end

end Tazuna.Smt.Old
