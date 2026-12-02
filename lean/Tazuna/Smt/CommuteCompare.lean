import Tazuna.Smt.CodeInjective
import Tazuna.Smt.DecodeRel
import Tazuna.Smt.Fire
import Tazuna.Smt.Decide
import Tazuna.Smt.Verdict
import Tazuna.Semantics.StepReorder

/-! What the commute questions compare, and what a comparison that holds says of the two results. Records and instance
tables are compared by Gleam's `==` (`eqFn`), which reads bags and tables as multisets; the events two runs apply and
the requests they send, a request without its wire id, are compared as multisets of their values by `==` too, and the
own effects they queue as multisets of their codes, as `Step.Same` reads them. A multiset comparison names one slot of
the two runs by an index variable the question leaves free (`witT`): that slot's item occurs as often in one run as in
the other, counted by the comparison's item equality. The variable sits under the question's negation, so an unsat
answer holds the comparison at every index, which is multiset equality, as cvc5 reads a bag disequality through one
fresh element; and the comparison grows with the slots, not with their square. Each item equality reads its items'
codes as a relation `same` on codes does (`ItemsEq`), so what a comparison says depends on the codes alone, which no
index variable changes. A comparison that holds gives the relation the results are compared by with every counter
kept and the wire ids the runs sent matched one to one (`wire_match`); a request or own effect keeps kept functions,
which one code fixes only with the unique sites `P` they are records of (`eff_same`, `pendingOf_alike`). -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- The slots with only each item's second term: a request's entry without its wire id, an own effect without its
place in the queue. -/
def seconds (S : List (Slot 2)) : List (Slot 1) := S.map fun sl => (sl.1, ⟨[sl.2[1]], rfl⟩)

/-- The slots with each flag and item shared: a multiset comparison reads each of them once for every slot. -/
def shareSlots {w : Nat} (S : List (Slot w)) : List (Slot w) :=
  S.map fun sl => (sl.1.share, ⟨sl.2.1.map Term.share, by simp [sl.2.2]⟩)

mutual
/-- One past the largest variable the term reads; 0 where it reads none. -/
def Term.varBound : Term → Nat
  | .var n => n + 1
  | .int _ | .str _ | .bool _ => 0
  | .shared _ a | .not a | .len a | .is _ _ a | .sel _ _ _ a => a.varBound
  | .and a b | .or a b | .eq a b | .lt a b | .le a b | .add a b | .sub a b | .mul a b | .div a b | .mod a b
  | .cat a b | .slt a b => max a.varBound b.varBound
  | .ite c a b => max c.varBound (max a.varBound b.varBound)
  | .ctor _ _ args | .app _ args => Term.varBounds args
def Term.varBounds : List Term → Nat
  | [] => 0
  | t :: ts => max t.varBound (Term.varBounds ts)
end

/-- Shared terms with their `Term.varBound`. -/
abbrev VarsCache := SharedMap Nat

abbrev VarsCache.Ok (c : VarsCache) : Prop := SharedMap.Ok (fun t n => t.varBound = n) c

mutual
/-- `Term.varBound`, with each shared term read once, kept by its hash and confirmed by `Term.same`. -/
def Term.varBoundC : Term → VarsCache → Nat × VarsCache
  | .shared h t, c =>
    match c.find? h t with
    | some n => (n, c)
    | none => let (n, c) := t.varBoundC c; (n, c.add h t n)
  | .var n, c => (n + 1, c)
  | .int _, c | .str _, c | .bool _, c => (0, c)
  | .not a, c | .len a, c | .is _ _ a, c | .sel _ _ _ a, c => a.varBoundC c
  | .and a b, c | .or a b, c | .eq a b, c | .lt a b, c | .le a b, c | .add a b, c | .sub a b, c | .mul a b, c
  | .div a b, c | .mod a b, c | .cat a b, c | .slt a b, c =>
    let (x, c) := a.varBoundC c; let (y, c) := b.varBoundC c; (max x y, c)
  | .ite p a b, c =>
    let (x, c) := p.varBoundC c; let (y, c) := a.varBoundC c; let (z, c) := b.varBoundC c; (max x (max y z), c)
  | .ctor _ _ args, c | .app _ args, c => Term.varBoundsC args c
def Term.varBoundsC : List Term → VarsCache → Nat × VarsCache
  | [], c => (0, c)
  | t :: ts, c => let (x, c) := t.varBoundC c; let (y, c) := Term.varBoundsC ts c; (max x y, c)
end

/-- The item of the occupied slot at index `j` among `S`, whose first slot has index `i`; `d` where none is. -/
def indexItem (j d : Term) : Nat → List (Slot 1) → Term
  | _, [] => d
  | i, sl :: S => .ite (.and sl.1 (.eq j (.int i))) sl.2[0] (indexItem j d (i + 1) S)

/-- Whether the slot at index `j` among `S`, whose first slot has index `i`, is occupied. -/
def indexHit (j : Term) : Nat → List (Slot 1) → Term
  | _, [] => .bool false
  | i, sl :: S => .or (.and sl.1 (.eq j (.int i))) (indexHit j (i + 1) S)

/-- A multiset comparison of two runs' slots: the item equality `eq` the question counts by, and the relation `same` on
codes it reads (`ItemsEq`). -/
structure CmpBag where
  left : List (Slot 1)
  right : List (Slot 1)
  eq : Term → Term → Term
  same : Val → Val → Bool

/-- The multiset comparison at the index `j`: where the slot at index `j` among `left` then `right` is occupied, its
item occurs as often among `left`'s occupied slots as among `right`'s, by `eq`. Under every index this is multiset
equality of the items by `same` (`WitsOk`). -/
def witT (j : Term) (b : CmpBag) : Term :=
  match b.left ++ b.right with
  | [] => tt
  | s0 :: S =>
    let x := (indexItem j s0.2[0] 0 (s0 :: S)).share
    .or (.not (indexHit j 0 (s0 :: S))) (.eq (countEqT b.eq x b.left) (countEqT b.eq x b.right))

/-- The code of a value of the data type `t` read as the value's canonical term: codes of values `==` finds equal,
and only those, read alike (`dataKey_eq`). -/
def dataKey (L : Layout) (t : Ty) (z : Val) : Option ErlangTerm :=
  if h : t.isData = true then (decodeV L t z).map fun x => Ty.canon t (Ty.down t h x) else none

/-- Gleam's `==` on codes of values of the data type `t`. -/
abbrev sameData (L : Layout) (t : Ty) : Val → Val → Bool := fun p q => decide (dataKey L t p = dataKey L t q)

/-- The items of the slots whose flag holds in the model. -/
def codesOf (M : Model) (S : List (Slot 1)) : List Val :=
  S.filterMap fun sl => if (sl.1.denote M).toBool then some (sl.2[0].denote M) else none

/-- The flags and items of the slots. -/
def slotParts (S : List (Slot 1)) : List Term := S.flatMap fun sl => [sl.1, sl.2[0]]
mutual
theorem Term.varBoundC_ok : (t : Term) → (c : VarsCache) → c.Ok →
    (t.varBoundC c).1 = t.varBound ∧ (t.varBoundC c).2.Ok
  | .shared h t, c, hc => by
    unfold Term.varBoundC
    split
    · rename_i n hf; exact ⟨by simp [Term.varBound, SharedMap.find?_ok hc hf], hc⟩
    · have ih := Term.varBoundC_ok t c hc
      exact ⟨by simp [Term.varBound, ih.1], SharedMap.add_ok ih.2 h ih.1.symm⟩
  | .var _, c, hc | .int _, c, hc | .str _, c, hc | .bool _, c, hc => ⟨rfl, hc⟩
  | .not a, c, hc | .len a, c, hc | .is _ _ a, c, hc | .sel _ _ _ a, c, hc => by
    simpa [Term.varBoundC, Term.varBound] using Term.varBoundC_ok a c hc
  | .and a b, c, hc | .or a b, c, hc | .eq a b, c, hc | .lt a b, c, hc | .le a b, c, hc | .add a b, c, hc
  | .sub a b, c, hc | .mul a b, c, hc | .div a b, c, hc | .mod a b, c, hc | .cat a b, c, hc
  | .slt a b, c, hc => by
    have ha := Term.varBoundC_ok a c hc
    have hb := Term.varBoundC_ok b _ ha.2
    simp only [Term.varBoundC, Term.varBound]
    exact ⟨by rw [ha.1, hb.1], hb.2⟩
  | .ite p a b, c, hc => by
    have hp := Term.varBoundC_ok p c hc
    have ha := Term.varBoundC_ok a _ hp.2
    have hb := Term.varBoundC_ok b _ ha.2
    simp only [Term.varBoundC, Term.varBound]
    exact ⟨by rw [hp.1, ha.1, hb.1], hb.2⟩
  | .ctor _ _ args, c, hc | .app _ args, c, hc => by
    simpa [Term.varBoundC, Term.varBound] using Term.varBoundsC_ok args c hc
theorem Term.varBoundsC_ok : (ts : List Term) → (c : VarsCache) → c.Ok →
    (Term.varBoundsC ts c).1 = Term.varBounds ts ∧ (Term.varBoundsC ts c).2.Ok
  | [], c, hc => ⟨rfl, hc⟩
  | t :: ts, c, hc => by
    have ht := Term.varBoundC_ok t c hc
    have hs := Term.varBoundsC_ok ts _ ht.2
    simp only [Term.varBoundsC, Term.varBounds]
    exact ⟨by rw [ht.1, hs.1], hs.2⟩
end

theorem Term.varBoundsC_empty (ts : List Term) : (Term.varBoundsC ts {}).1 = Term.varBounds ts :=
  (Term.varBoundsC_ok ts {} SharedMap.ok_empty).1

theorem Term.varBound_le_of_mem {k : Nat} : {ts : List Term} → Term.varBounds ts ≤ k → ∀ {t}, t ∈ ts → t.varBound ≤ k
  | _ :: _, h, _, .head _ => by simp only [Term.varBounds, Nat.max_le] at h; exact h.1
  | _ :: _, h, _, .tail _ ht => by simp only [Term.varBounds, Nat.max_le] at h; exact Term.varBound_le_of_mem h.2 ht

mutual
/-- A term that reads only variables below `k` has one value in two models that differ only in the variables from
`k` on. -/
theorem Term.denote_vars (M : Model) {f : Nat → Val} {k : Nat} (hf : ∀ n < k, f n = M.vars n) :
    (t : Term) → t.varBound ≤ k → t.denote { M with vars := f } = t.denote M
  | .var n, h => by simp only [Term.varBound] at h; simp [Term.denote, hf n h]
  | .int _, _ | .str _, _ | .bool _, _ => rfl
  | .shared _ a, h | .not a, h | .len a, h | .is _ _ a, h => by
    simp only [Term.varBound] at h; simp [Term.denote, Term.denote_vars M hf a h]
  | .sel _ _ _ a, h => by
    simp only [Term.varBound] at h; simp only [Term.denote, Term.denote_vars M hf a h]
  | .and a b, h | .or a b, h | .eq a b, h | .lt a b, h | .le a b, h | .add a b, h | .sub a b, h | .mul a b, h
  | .div a b, h | .mod a b, h | .cat a b, h | .slt a b, h => by
    simp only [Term.varBound, Nat.max_le] at h
    simp [Term.denote, Term.denote_vars M hf a h.1, Term.denote_vars M hf b h.2]
  | .ite c a b, h => by
    simp only [Term.varBound, Nat.max_le] at h
    simp [Term.denote, Term.denote_vars M hf c h.1, Term.denote_vars M hf a h.2.1, Term.denote_vars M hf b h.2.2]
  | .ctor _ _ args, h | .app _ args, h => by
    simp only [Term.varBound] at h; simp [Term.denote, Term.denotes_vars M hf args h]
theorem Term.denotes_vars (M : Model) {f : Nat → Val} {k : Nat} (hf : ∀ n < k, f n = M.vars n) :
    (ts : List Term) → Term.varBounds ts ≤ k → Term.denotes { M with vars := f } ts = Term.denotes M ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Term.varBounds, Nat.max_le] at h
    simp [Term.denotes, Term.denote_vars M hf t h.1, Term.denotes_vars M hf ts h.2]
end

section
variable {M : Model} {L : Layout} {T : List TypeDecl}

theorem slotsDen_share {w : Nat} : {S : List (Slot w)} → {sv : List (Bool × List Val)} → SlotsDen M S sv →
    SlotsDen M (shareSlots S) sv
  | [], [], _ => trivial
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hx, h⟩ =>
    ⟨by simp [hf], by rw [← hx]; simp [denotes_eq_map], slotsDen_share h⟩

theorem seconds_den : {S : List (Slot 2)} → {sv : List (Bool × List Val)} → SlotsDen M S sv →
    ∃ sv', SlotsDen M (seconds S) sv' ∧
      Forall2 (fun vs vs' => ∃ a b, vs = [a, b] ∧ vs' = [b]) (occupied sv) (occupied sv')
  | [], [], _ => ⟨[], trivial, trivial⟩
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hx, h⟩ => by
    obtain ⟨sv', h1, h2⟩ := seconds_den h
    obtain ⟨a, c, rfl⟩ := xs.two
    refine ⟨(b, [c.denote M]) :: sv', ⟨hf, by simp [Term.denotes], h1⟩, ?_⟩
    simp only [Term.denotes] at hx
    cases b
    · simpa [occupied] using h2
    · simpa [occupied, Forall2, ← hx] using h2

/-- Items held one per slot, each a value `R` relates to its item. -/
theorem forall2_ones {α : Type} {R : α → Val → Prop} : {ys : List α} → {os : List (List Val)} →
    Forall2 (fun y vs => ∃ z, vs = [z] ∧ R y z) ys os →
    ∃ zs, Forall2 R ys zs ∧ Forall2 (fun z vs => vs = [z]) zs os
  | [], [], _ => ⟨[], trivial, trivial⟩
  | _ :: _, _ :: _, ⟨⟨z, rfl, hz⟩, h⟩ => by
    obtain ⟨zs, h1, h2⟩ := forall2_ones h
    exact ⟨z :: zs, ⟨hz, h1⟩, ⟨rfl, h2⟩⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem countBy_cons {α : Type} (f : α → α → Bool) (x y : α) (l : List α) :
    countBy f x (y :: l) = (if f x y then 1 else 0) + countBy f x l := by
  unfold countBy
  rw [List.filter_cons]
  split <;> (simp; try omega)

/-- The item equality `eq` reads the codes in `Z` as `same` reads them. -/
def ItemsEq (M : Model) (eq : Term → Term → Term) (same : Val → Val → Bool) (Z : List Val) : Prop :=
  ∀ a c : Term, a.denote M ∈ Z → c.denote M ∈ Z → (eq a c).denote M = .bool (same (a.denote M) (c.denote M))

/-- SMT-LIB's `=` reads every code as `Val.beq` does. -/
theorem itemsEq_eq (Z : List Val) : ItemsEq M .eq Val.beq Z := fun _ _ _ _ => rfl

/-- How often an item occurs among the occupied slots, as `countEqT` with an item equality that reads their codes as
`same` counts it. -/
theorem countEqT_same {eq : Term → Term → Term} {same : Val → Val → Bool} {Z : List Val} (hI : ItemsEq M eq same Z)
    {x : Term} (hx : x.denote M ∈ Z) : (S : List (Slot 1)) → (∀ y ∈ codesOf M S, y ∈ Z) →
    (countEqT eq x S).denote M = .int (countBy same (x.denote M) (codesOf M S))
  | [], _ => rfl
  | (f, xs) :: S, hS => by
    obtain ⟨t, rfl⟩ := xs.one
    have hc : codesOf M ((f, ⟨[t], rfl⟩) :: S) =
        if (f.denote M).toBool then t.denote M :: codesOf M S else codesOf M S := by
      cases hb : (f.denote M).toBool <;> simp [codesOf, hb]
    rw [hc] at hS ⊢
    have hS' : ∀ y ∈ codesOf M S, y ∈ Z := fun y hy => hS y (by split <;> simp [hy])
    have ih := countEqT_same hI hx S hS'
    simp only [countEqT, countT, List.map_cons, List.zipWith_cons_cons, sumT] at ih ⊢
    simp only [Term.denote, SlotItems.getElem_mk, List.getElem_cons_zero] at ih ⊢
    rw [ih]
    by_cases hb : (f.denote M).toBool = true
    · have ht : t.denote M ∈ Z := hS _ (by simp [hb])
      simp only [hb, ↓reduceIte, Bool.true_and, countBy_cons, hI x t hx ht]
      cases same (x.denote M) (t.denote M) <;> simp [Val.toBool, Val.toInt]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.not_eq_true] at hb
      simp only [Bool.false_and]
      show Val.int ((if false = true then Val.int 1 else Val.int 0).toInt + _) = _
      simp [Val.toInt]

theorem int_beq_int {n i : Nat} : (Val.int n == Val.int i) = (n == i) := by
  show Val.beq _ _ = _
  simp only [Val.beq, natCast_beq]

/-- Where the index `j` names an occupied slot of `S`, whose first slot has index `i`, `indexHit` holds and `indexItem`
reads that slot's item. -/
theorem indexHit_of {j : Term} {n : Nat} (hj : j.denote M = .int n) : (i : Nat) → (S : List (Slot 1)) → (sl : Slot 1) →
    i ≤ n → S[n - i]? = some sl → Holds M sl.1 →
    Holds M (indexHit j i S) ∧ ∀ d, (indexItem j d i S).denote M = sl.2[0].denote M
  | _, [], _, _, h, _ => by simp at h
  | i, s :: S, sl, hi, h, hf => by
    by_cases e : n = i
    · subst e
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      have hq : Holds M (.and s.1 (.eq j (.int n))) := by
        rw [holds_and]
        refine ⟨hf, ?_⟩
        simp [Holds, Term.denote, hj, Val.toBool, int_beq_int]
      refine ⟨(holds_or _ _).2 (.inl hq), fun d => ?_⟩
      have hq' : ((Term.and s.1 (.eq j (.int n))).denote M).toBool = true := hq
      simp only [indexItem, Term.denote] at hq' ⊢
      simp [hq']
    · have h' : S[n - (i + 1)]? = some sl := by
        rw [show n - i = (n - (i + 1)) + 1 by omega] at h
        simpa using h
      obtain ⟨h1, h2⟩ := indexHit_of hj (i + 1) S sl (by omega) h' hf
      refine ⟨(holds_or _ _).2 (.inr h1), fun d => ?_⟩
      have hq : ((Term.and s.1 (.eq j (.int i))).denote M).toBool = false := by
        simp [Term.denote, hj, Val.toBool, int_beq_int, e]
      simp only [indexItem, Term.denote] at hq ⊢
      simp only [hq, Bool.false_eq_true, ↓reduceIte]
      exact h2 d

/-- An occupied slot's item is among the slots' items. -/
theorem item_mem_codesOf {S : List (Slot 1)} {sl : Slot 1} (hs : sl ∈ S) (hf : Holds M sl.1) :
    sl.2[0].denote M ∈ codesOf M S :=
  List.mem_filterMap.2 ⟨sl, hs, by simp [show (sl.1.denote M).toBool = true from hf]⟩

theorem codesOf_append (A B : List (Slot 1)) : codesOf M (A ++ B) = codesOf M A ++ codesOf M B := by
  simp [codesOf, List.filterMap_append]

/-- Where the comparison holds at an index naming an occupied slot, and its item equality reads the items' codes as
`same` does, that slot's item occurs as often among `left`'s occupied slots as among `right`'s, by `same`. -/
theorem witT_holds {j : Term} {n : Nat} (hj : j.denote M = .int n) {b : CmpBag}
    (hI : ItemsEq M b.eq b.same (codesOf M (b.left ++ b.right))) (h : Holds M (witT j b))
    {sl : Slot 1} (hs : (b.left ++ b.right)[n]? = some sl) (hf : Holds M sl.1) :
    countBy b.same (sl.2[0].denote M) (codesOf M b.left) = countBy b.same (sl.2[0].denote M) (codesOf M b.right) := by
  have hmem : sl.2[0].denote M ∈ codesOf M (b.left ++ b.right) := item_mem_codesOf (List.mem_of_getElem? hs) hf
  have hsub : ∀ {S}, S = b.left ∨ S = b.right → ∀ y ∈ codesOf M S, y ∈ codesOf M (b.left ++ b.right) := by
    rintro S (rfl | rfl) y hy <;> rw [codesOf_append] <;> simp [hy]
  unfold witT at h
  split at h
  · rename_i he; rw [he] at hs; simp at hs
  · rename_i s0 S he
    rw [he] at hs
    obtain ⟨hh, hp⟩ := indexHit_of hj 0 (s0 :: S) sl (Nat.zero_le _) (by simpa using hs) hf
    simp only [holds_or, holds_not] at h
    have h := h.resolve_left fun h' => h' hh
    have hx : (indexItem j s0.2[0] 0 (s0 :: S)).share.denote M ∈ codesOf M (b.left ++ b.right) := by
      rw [Term.denote_share, hp]; exact hmem
    simp only [Holds, Term.denote, countEqT_same hI hx _ (hsub (.inl rfl)), countEqT_same hI hx _ (hsub (.inr rfl)),
      Term.denote_share, hp, Val.toBool] at h
    have h' : Val.beq (.int _) (.int _) = true := h
    simpa [Val.beq, natCast_beq] using h'

theorem Val.lawfulBEq : LawfulBEq Val where
  eq_of_beq := Val.eq_of_beq _ _
  rfl := Val.beq_refl _

/-- Items that each item of either list occurs as often in as in the other are the same multiset. -/
theorem perm_of_counts {ys zs : List Val} : (ys.Perm zs) ↔
    ∀ y ∈ ys ++ zs, countBy Val.beq y ys = countBy Val.beq y zs := by
  haveI := Val.lawfulBEq
  have hc : ∀ (y : Val) (l : List Val), countBy Val.beq y l = l.count y := fun y l => by
    rw [countBy, List.count_eq_countP, List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro z _
    cases hb : Val.beq y z
    · have e : z ≠ y := fun e => by subst e; rw [Val.beq_refl] at hb; cases hb
      exact (beq_eq_false_iff_ne.2 e).symm
    · rw [Val.eq_of_beq y z hb]; exact (beq_self_eq_true z).symm
  rw [List.perm_iff_count]
  simp only [hc]
  refine ⟨fun h y _ => h y, fun h y => ?_⟩
  by_cases hy : y ∈ ys ++ zs
  · exact h y hy
  · simp only [List.mem_append, not_or] at hy
    rw [List.count_eq_zero_of_not_mem hy.1, List.count_eq_zero_of_not_mem hy.2]

/-- An item of an occupied slot is the item of the slot at some index. -/
theorem mem_codesOf {S : List (Slot 1)} {y : Val} (h : y ∈ codesOf M S) :
    ∃ (n : Nat) (sl : Slot 1), S[n]? = some sl ∧ Holds M sl.1 ∧ sl.2[0].denote M = y := by
  obtain ⟨sl, hm, hy⟩ := List.mem_filterMap.1 h
  obtain ⟨n, hn, e⟩ := List.getElem_of_mem hm
  refine ⟨n, sl, by rw [List.getElem?_eq_getElem hn, e], ?_⟩
  by_cases hb : (sl.1.denote M).toBool = true
  · simp only [hb, ↓reduceIte, Option.some.injEq] at hy; exact ⟨hb, hy⟩
  · simp [hb] at hy

/-- Slots whose items an item of either occurs in a different number of times, by `same`, have an occupied slot, among
both lists', whose item does. -/
theorem mismatch_of {A B : List (Slot 1)} {same : Val → Val → Bool}
    (h : ¬ ∀ y ∈ codesOf M A ++ codesOf M B, countBy same y (codesOf M A) = countBy same y (codesOf M B)) :
    ∃ (n : Nat) (sl : Slot 1), (A ++ B)[n]? = some sl ∧ Holds M sl.1 ∧
      countBy same (sl.2[0].denote M) (codesOf M A) ≠ countBy same (sl.2[0].denote M) (codesOf M B) := by
  simp only [Classical.not_forall] at h
  obtain ⟨y, hy, hne⟩ := h
  rw [← codesOf_append] at hy
  obtain ⟨n, sl, hs, hf, rfl⟩ := mem_codesOf hy
  exact ⟨n, sl, hs, hf, hne⟩

/-- Codes that each code of either list occurs as often in as in the other, read through `g`, are the same multiset
once read through `g`. -/
theorem perm_keys {β : Type} [DecidableEq β] (g : Val → β) {ys zs : List Val}
    (h : ∀ y ∈ ys ++ zs, countBy (fun p q => decide (g p = g q)) y ys = countBy (fun p q => decide (g p = g q)) y zs) :
    (ys.map g).Perm (zs.map g) := by
  have hc : ∀ (y : Val) (l : List Val), countBy (fun p q => decide (g p = g q)) y l = (l.map g).count (g y) := fun y l => by
    rw [countBy, List.count, List.countP_map, List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro z _
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Function.comp_apply, beq_iff_eq]
    exact ⟨Eq.symm, Eq.symm⟩
  rw [List.perm_iff_count]
  intro c
  by_cases hm : ∃ y ∈ ys ++ zs, g y = c
  · obtain ⟨y, hy, rfl⟩ := hm
    rw [← hc, ← hc]; exact h y hy
  · simp only [List.mem_append, not_exists, not_and] at hm
    rw [List.count_eq_zero_of_not_mem fun hc' => by
          obtain ⟨y, hy, e⟩ := List.mem_map.1 hc'; exact hm y (.inl hy) e,
        List.count_eq_zero_of_not_mem fun hc' => by
          obtain ⟨y, hy, e⟩ := List.mem_map.1 hc'; exact hm y (.inr hy) e]

/-- The items of occupied slots that read only variables below `k` are the same in two models that differ only in
the variables from `k` on. -/
theorem codesOf_vars {f : Nat → Val} {k : Nat} (hf : ∀ n < k, f n = M.vars n) {S : List (Slot 1)}
    (hS : ∀ t ∈ slotParts S, t.varBound ≤ k) : codesOf { M with vars := f } S = codesOf M S := by
  induction S with
  | nil => rfl
  | cons sl S ih =>
    have h1 : sl.1.varBound ≤ k := hS _ (by simp [slotParts])
    have h2 : sl.2[0].varBound ≤ k := hS _ (by simp [slotParts])
    have ih := ih fun t ht => hS t (by
      simp only [slotParts, List.flatMap_cons, List.mem_append] at ht ⊢; exact .inr ht)
    simp only [codesOf, List.filterMap_cons] at ih ⊢
    rw [Term.denote_vars M hf _ h1, Term.denote_vars M hf _ h2, ih]

/-- Slots whose terms denote these flags and items hold these occupied items in order. -/
theorem codesOf_eq : {S : List (Slot 1)} → {sv : List (Bool × List Val)} → {ys : List Val} → SlotsDen M S sv →
    Holds2 (fun z vs => vs = [z]) ys sv → codesOf M S = ys
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, h => h.elim
  | (f, xs) :: S, (b, vs) :: sv, ys, ⟨hf, hx, h⟩, hh => by
    obtain ⟨t, rfl⟩ := xs.one
    simp only [Term.denotes] at hx
    cases b
    · simp only [Holds2, occupied, List.filterMap_cons, Bool.false_eq_true, ↓reduceIte] at hh
      simp only [codesOf, List.filterMap_cons, hf, Val.toBool, Bool.false_eq_true, ↓reduceIte]
      exact codesOf_eq h hh
    · obtain ⟨y, ys'⟩ := ys
      · simp [Holds2, occupied, Forall2] at hh
      simp only [Holds2, occupied, List.filterMap_cons, ↓reduceIte, Forall2] at hh
      simp only [codesOf, List.filterMap_cons, hf, Val.toBool, ↓reduceIte, SlotItems.getElem_mk,
        List.getElem_cons_zero]
      rw [← hx] at hh
      obtain ⟨e, hh⟩ := hh
      simp only [List.cons.injEq, and_true] at e
      rw [e]
      congr 1
      exact codesOf_eq h hh

/-- Slots whose occupied items are the same multiset hold items that are. -/
theorem perm_codes {A B : List (Slot 1)} {svA svB : List (Bool × List Val)} {ysA ysB : List Val}
    (hA : SlotsDen M A svA) (hB : SlotsDen M B svB) (hhA : Holds2 (fun z vs => vs = [z]) ysA svA)
    (hhB : Holds2 (fun z vs => vs = [z]) ysB svB) (h : (codesOf M A).Perm (codesOf M B)) : ysA.Perm ysB := by
  rwa [← codesOf_eq hA hhA, ← codesOf_eq hB hhB]

/-- Items whose codes are the same as multisets relate as multisets, where items of one code relate. -/
theorem multi_of_codes {α β δ : Type} {R : α → δ → Prop} {R' : β → δ → Prop} {r : α → β → Prop}
    (hr : ∀ x y z, R x z → R' y z → r x y) {xs : List α} {ys : List β} {zs zs' : List δ}
    (hx : Forall2 R xs zs) (hz : zs.Perm zs') (hy : Forall2 R' ys zs') : Multi r xs ys := by
  obtain ⟨ys', hp, h'⟩ := forall2_perm hz.symm hy
  exact ⟨ys', forall2_imp (fun x y ⟨z, h1, h2⟩ => hr x y z h1 h2) (forall2_comp hx (forall2_flip h')), hp⟩

theorem forall2_keys {α δ : Type} {R : α → Val → Prop} (g : Val → δ) : {xs : List α} → {zs : List Val} →
    Forall2 R xs zs → Forall2 (fun x k => ∃ z, R x z ∧ g z = k) xs (zs.map g)
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨⟨_, h, rfl⟩, forall2_keys g hs⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem dataKey_of {t : Ty} (hc : t.comparable = true) {X : t.den} {z : Val} (hX : RelV L t X z) :
    dataKey L t z = some (Ty.canon t (Ty.down t (Ty.isData_of_comparable t hc) X)) := by
  obtain ⟨Y, hY, hrel⟩ := decode_of_relV hc hX
  have hd := Ty.isData_of_comparable t hc
  simp only [dataKey, hd, ↓reduceDIte, hY, Option.map_some, Option.some.injEq]
  exact Ty.canonBy_rel (R := PartialBijection.refl) (fun {c c'} h => (h : c = c') ▸ rfl) rfl t _ _
    (Ty.rel0_down hd hrel)

/-- Codes of two values read alike exactly where Gleam's `==` finds the values equal. -/
theorem sameData_eq {t : Ty} (hc : t.comparable = true) {X Y : t.den} {za zb : Val} (hX : RelV L t X za)
    (hY : RelV L t Y zb) : sameData L t za zb = Ty.deq t X Y := by
  have hd := Ty.isData_of_comparable t hc
  simp only [sameData, dataKey_of hc hX, dataKey_of hc hY, Ty.deq_down hd]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Option.some.injEq]
  exact (Ty.canon_iff t hc _ _).symm

/-- Gleam's `==` reads codes of values as `sameData` does. -/
theorem itemsEq_data {t : Ty} (hc : t.comparable = true) {eq : Term → Term → Term} (heq : EqOk M L t eq)
    {Z : List Val} (hZ : ∀ z ∈ Z, ∃ X, RelV L t X z) : ItemsEq M eq (sameData L t) Z := fun a c ha hc' => by
  obtain ⟨X, hX⟩ := hZ _ ha
  obtain ⟨Y, hY⟩ := hZ _ hc'
  rw [heq X Y a c hX hY, sameData_eq hc hX hY]

/-- Values whose codes read alike are the same value, read as `==` reads it. -/
theorem relV_of_key {t : Ty} (hc : t.comparable = true) {X Y : t.den} {za zb : Val} (hX : RelV L t X za)
    (hY : RelV L t Y zb) (he : dataKey L t za = dataKey L t zb) : Ty.relV PartialBijection.refl t X Y := by
  have hd := Ty.isData_of_comparable t hc
  have hq : Ty.deq t X Y = true := by rw [← sameData_eq hc hX hY]; simp [sameData, he]
  rw [Ty.deq_down hd] at hq
  rw [← Ty.up_down t hd X, ← Ty.up_down t hd Y]
  exact Ty.relV_up_of hd (Ty.rel0_deq_right hc (Ty.rel0_refl t hc _) hq)

/-- Event slots whose occupied items occur alike, by `==`, hold events that are the same as multisets. -/
theorem events_multi {v : ServiceV} (hc : v.event.comparable = true) {S S' : List (Slot 1)}
    {evs evs' : List v.event.den0} (h : EventsRel M L S evs) (h' : EventsRel M L S' evs')
    (he : ∀ y ∈ codesOf M (shareSlots S) ++ codesOf M (shareSlots S'),
      countBy (sameData L v.event) y (codesOf M (shareSlots S)) =
        countBy (sameData L v.event) y (codesOf M (shareSlots S'))) :
    Multi (Ty.rel0 PartialBijection.refl v.event) evs evs' := by
  obtain ⟨sv, hS, hh⟩ := h
  obtain ⟨sv', hS', hh'⟩ := h'
  obtain ⟨zs, hz, hzo⟩ := forall2_ones hh
  obtain ⟨zs', hz', hzo'⟩ := forall2_ones hh'
  rw [codesOf_eq (slotsDen_share hS) hzo, codesOf_eq (slotsDen_share hS') hzo'] at he
  have hm := multi_of_codes (r := fun a b => Ty.rel0 PartialBijection.refl v.event (Ty.down _ v.event_data a)
      (Ty.down _ v.event_data b)) (fun _ _ _ ⟨_, h1, e1⟩ ⟨_, h2, e2⟩ =>
      Ty.rel0_down v.event_data (relV_of_key hc h1 h2 (e1.trans e2.symm)))
      (forall2_keys (dataKey L v.event) hz) (perm_keys (dataKey L v.event) he) (forall2_keys (dataKey L v.event) hz')
  exact Multi.of_map (fun a b h => by simpa [Ty.down_up] using h) hm

/-- Two stored values whose terms Gleam's `==` finds equal are the same value, read as `==` reads it. -/
theorem rel0_of_eqFn {t : Ty} (hd : t.isData = true) (hc : t.comparable = true) {x y : t.den0} {a b : Term}
    (hx : RelV L t (Ty.up t hd x) (a.denote M)) (hy : RelV L t (Ty.up t hd y) (b.denote M))
    {f : Term → Term → Term} (hf : eqFn L t = .ok f) (he : Holds M (f a b)) : Ty.rel0 PartialBijection.refl t x y := by
  have h := eqFn_ok t hf _ _ a b hx hy
  simp only [Holds, h, Val.toBool] at he
  rw [show Ty.deq t (Ty.up t hd x) (Ty.up t hd y) = Ty.deq0 t x y from Ty.deq_up t hd x y] at he
  exact Ty.rel0_deq_right hc (Ty.rel0_refl t hc x) he

theorem keysDistinct_instancesOf {r e : Ty} (m : MachineV r e) (tbl : m.table.den0) :
    Step.KeysDistinct (instancesOf T m tbl) := by
  have h := (instancesOf_ok (T := T) m tbl).2
  unfold KeysUnique instEntries at h
  unfold Step.KeysDistinct
  rw [List.pairwise_map] at h
  exact h.imp fun hab => hab.1

/-- Related instance tables hold related instances. -/
theorem insts_of_table {r e : Ty} {m : MachineV r e} {R : PartialBijection} {t t' : m.table.den0} (h : Ty.rel0 R m.table t t') :
    Step.Insts.Rel R (instancesOf T m t) (instancesOf T m t') := by
  have hm : Multi (Step.Instance.Rel R) (t.1.map fun (k, x) => instOf m k x) (t'.1.map fun (k, x) => instOf m k x) :=
    Multi.map (fun _ _ hab => ⟨hab.1, hab.2⟩) h
  refine ⟨((hm.perm_left (List.mergeSort_perm _ _).symm).perm_right (List.mergeSort_perm _ _).symm),
    keysDistinct_instancesOf m t, keysDistinct_instancesOf m t'⟩

/-! What the comparisons of the requests and own effects two orders leave say of them, with every id renamed to
itself: a kept function written at one site relates to itself under related captured values, so requests and own
effects with one code relate. -/

/-- Two pending requests that are the same up to `R` on ids, but for their wire ids. -/
def PendingAlike {e : Ty} (R : PartialBijection) (p q : Step.Pending e) : Prop :=
  Requester.Rel R p.requester q.requester ∧ p.external = q.external ∧ RequestV.Rel R p.request q.request

theorem ensuresFn_rel {R : PartialBijection} {i o : Ty} {j : Option Ty} :
    (k : Ensures (fun t => (Γ : List Ty) × DataSite Γ t) i o j) → {a b : (Ty.tuple k.capturedΓ).den0} →
    Ty.rel0 R (.tuple k.capturedΓ) a b → Ensures.Rel R (k.fn a) (k.fn b)
  | .command, _, _, _ => .command
  | .query ⟨_, s⟩, _, _, h => .query (s.fn_rel h)

theorem requesterShape_rel {R : PartialBijection} : {ks : List Ty} → (sd : RequesterShape ks) → {k k' : (Ty.tuple ks).den0} →
    Ty.rel0 R (.tuple ks) k k' → Requester.Rel R (sd.requester k) (sd.requester k')
  | _, .machine n _, (_, ()), (_, ()), h => .machine n (.mk h.1)
  | _, .reaction n, (), (), _ => .reaction n

/-- The pending requests a shape makes of related fields are alike. -/
theorem pendingShape_alike {R : PartialBijection} {e : Ty} (sh : PendingShape e) (i j : Nat) {x y : Ty.dens sh.fields}
    (h : Ty.relV R (.tuple sh.fields) x y) : PendingAlike R (sh.pending i x) (sh.pending j y) := by
  obtain ⟨hk, hi, he, ha, -⟩ := Ty.rel0_down sh.hdata h
  exact ⟨requesterShape_rel sh.requester hk, rfl, .mk _ _ _ _ hi (ensuresFn_rel sh.ensures he) (sh.onAnswer.fn_rel ha)⟩

/-- The pending requests related entries code are alike. -/
theorem pendingOf_alike {R : PartialBijection} {e : Ty} : (shs : List (PendingShape e)) → (i j : Nat) →
    {y y' : Ty.alts (shs.map PendingShape.fields)} →
    Ty.relAltsWith Dsl.val (Dsl.relV R) R (shs.map PendingShape.fields) y y' →
    PendingAlike R (pendingOf shs i y) (pendingOf shs j y')
  | sh :: _, i, j, .inl _, .inl _, h => pendingShape_alike sh i j h
  | _ :: shs, i, j, .inr _, .inr _, h => pendingOf_alike shs i j h
  | _ :: _, _, _, .inl _, .inr _, h | _ :: _, _, _, .inr _, .inl _, h => h.elim

/-- The requests a step writes from the wire id `n0` have the ids from `n0` on, one each, in order. -/
theorem writes_ids_range {ds : List (String × ExternalDeclaredV)} {e : Ty} : {effs : List (Requester × EffectV e)} → {n0 : Nat} →
    {ps : List (Step.Pending e)} → Forall2 (Step.Writes ds) (effs.zipIdx n0) ps →
    ps.map (·.id) = List.range' n0 ps.length
  | [], _, [], _ => rfl
  | _ :: _, _, _ :: _, ⟨⟨_, _, _, _, rfl⟩, h⟩ => by
    simp only [List.map_cons, List.length_cons, List.range'_succ]
    exact congrArg _ (writes_ids_range h)
  | [], _, _ :: _, h | _ :: _, _, [], h => h.elim

/-- Pairs whose first components are distinct give each first component one second component. -/
theorem fst_unique : {l : List (Nat × Nat)} → (l.map Prod.fst).Nodup → {a b b' : Nat} → (a, b) ∈ l → (a, b') ∈ l →
    b = b'
  | [], _, _, _, _, hb, _ => by simp at hb
  | p :: l, h, a, b, b', hb, hb' => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hb with e | hb1 <;> rcases List.mem_cons.1 hb' with e' | hb1'
    · exact (Prod.mk.inj (e.trans e'.symm)).2
    · exact absurd (List.mem_map_of_mem (f := Prod.fst) hb1') (by rw [← e] at h; exact h.1)
    · exact absurd (List.mem_map_of_mem (f := Prod.fst) hb1) (by rw [← e'] at h; exact h.1)
    · exact fst_unique h.2 hb1 hb1'

theorem forall2_zip_mem {α β : Type} {r : α → β → Prop} : {xs : List α} → {ys : List β} → Forall2 r xs ys →
    Forall2 (fun x y => r x y ∧ (x, y) ∈ xs.zip ys) xs ys
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ =>
    ⟨⟨h, List.mem_cons_self⟩, forall2_imp (fun _ _ h => ⟨h.1, List.mem_cons_of_mem _ h.2⟩) (forall2_zip_mem hs)⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- Requests alike as multisets, each list with distinct wire ids from `n0` on, relate one to one under a renaming of
wire ids that keeps every id below `n0` and nothing else below it. -/
theorem wire_match {e : Ty} {n0 : Nat} {xs ys : List (Step.Pending e)} (h : Multi (PendingAlike PartialBijection.refl) xs ys)
    (hx : (xs.map (·.id)).Nodup) (hy : (ys.map (·.id)).Nodup) (hxn : ∀ p ∈ xs, n0 ≤ p.id)
    (hyn : ∀ p ∈ ys, n0 ≤ p.id) :
    ∃ W : PartialBijection, W.shift = 0 ∧ (∀ i < n0, W.rel i i) ∧ (∀ {i j}, W.rel i j → i < n0 → j = i) ∧
      Multi (Step.Pending.Rel ⟨PartialBijection.refl, W⟩) xs ys := by
  obtain ⟨zs, hz, hzp⟩ := h
  have hl := forall2_length hz
  let ps : List (Nat × Nat) := (xs.zip zs).map fun pq => (pq.1.id, pq.2.id)
  have hfst : ps.map Prod.fst = xs.map (·.id) := by
    have := List.map_fst_zip (l₁ := xs) (l₂ := zs) (by omega)
    simp only [ps, List.map_map]
    conv => rhs; rw [← this, List.map_map]
    rfl
  have hsnd : (ps.map Prod.swap).map Prod.fst = zs.map (·.id) := by
    have := List.map_snd_zip (l₁ := xs) (l₂ := zs) (by omega)
    simp only [ps, List.map_map]
    conv => rhs; rw [← this, List.map_map]
    rfl
  have hzn : (zs.map (·.id)).Nodup := (hzp.map _).nodup_iff.2 hy
  have hpn : ∀ pr ∈ ps, n0 ≤ pr.1 ∧ n0 ≤ pr.2 := by
    intro pr hpr
    obtain ⟨⟨p, q⟩, hm, rfl⟩ := List.mem_map.1 hpr
    exact ⟨hxn p (List.of_mem_zip hm).1, hyn q (hzp.mem_iff.1 (List.of_mem_zip hm).2)⟩
  let W : PartialBijection := {
    rel := fun i j => (i < n0 ∧ j = i) ∨ (i, j) ∈ ps
    func := by
      rintro i j j' (⟨hi, rfl⟩ | h1) (⟨hi', rfl⟩ | h2)
      · rfl
      · have := (hpn _ h2).1; simp only at this; omega
      · have := (hpn _ h1).1; simp only at this; omega
      · exact fst_unique (hfst ▸ hx) h1 h2
    inj := by
      rintro i i' j (⟨hi, e⟩ | h1) (⟨hi', e'⟩ | h2)
      · omega
      · have := (hpn _ h2).2; simp only at this; omega
      · have := (hpn _ h1).2; simp only at this; omega
      · exact fst_unique (hsnd ▸ hzn) (List.mem_map_of_mem (f := Prod.swap) h1)
          (List.mem_map_of_mem (f := Prod.swap) h2) }
  refine ⟨W, rfl, fun i hi => .inl ⟨hi, rfl⟩, fun {i j} hij hi => ?_, zs, ?_, hzp⟩
  · rcases hij with ⟨-, rfl⟩ | hij
    · rfl
    · have := (hpn _ hij).1; simp only at this; omega
  · exact forall2_imp (fun p q ⟨ha, hm⟩ => ⟨.inr (List.mem_map_of_mem (f := fun pq : Step.Pending e × Step.Pending e =>
      (pq.1.id, pq.2.id)) hm), ha⟩) (forall2_zip_mem hz)

/-- Kept functions written at one site of the unique sites `P`, whose captured values have one code, relate. -/
theorem fun_same {P : List AnySite} (hP : SitesUnique P) {t : Ty} {f g : Fun t} (hf : f.asSite ∈ P)
    (hg : g.asSite ∈ P) (hs : f.source.site = g.source.site) {z : Val} (hzf : CapRel L f z) (hzg : CapRel L g z) :
    Fun.Rel PartialBijection.refl f g := by
  obtain ⟨e, hgf⟩ := Fun.eq_siteFn hP g f.toDataSite hg hf hs.symm
  obtain ⟨⟨Γ, ⟨site, G, defs, hΓ, hF, body⟩, env⟩, ht⟩ := f
  obtain ⟨⟨Γ', ⟨site', G', defs', hΓ', hF', body'⟩, env'⟩, ht'⟩ := g
  dsimp only at e hgf
  subst e
  rw [hgf]
  rw [hgf] at hzg
  exact DataSite.fn_rel ⟨⟨site, G, defs, hΓ, hF, body⟩, ht⟩ (relD_same _ hzf hzg)

/-- Two own commands or queries of the unique sites `P` with one code relate with every id renamed to itself. -/
theorem eff_same {P : List AnySite} (hP : SitesUnique P) {e : Ty} {x y : EffectV e} {z : Val}
    (hx : RelV L (.dsl .effect [e]) x z) (hy : RelV L (.dsl .effect [e]) y z) (hrx : x.Reach P) (hry : y.Reach P)
    (hown : x.isRequest = false) : EffectV.Rel PartialBijection.refl x y := by
  obtain _ | x := x
  · simp [EffectV.isRequest] at hown
  obtain ⟨d, n, hd, k, key, vals, hk, rfl, hh⟩ := (hx : EffRel L (EffectV.own x) z)
  obtain ⟨d', n', hd', hy⟩ := (hy : EffRel L y (.ctor d _ vals))
  rw [hd] at hd'
  cases hd'
  obtain _ | y := y
  · obtain ⟨k', key', vals', hk', e', -⟩ := hy
    have := (List.getElem?_eq_some_iff.1 hk').1
    simp only [Val.ctor.injEq] at e'
    omega
  obtain ⟨k', key', vals', hk', e', hh'⟩ := hy
  simp only [Val.ctor.injEq, true_and] at e'
  obtain ⟨hkk, rfl⟩ := e'
  obtain rfl : k' = k := by omega
  rw [hk] at hk'
  cases hk'
  refine .own ?_
  cases key with
  | command =>
    cases x with
    | command =>
      cases y with
      | command =>
        obtain ⟨rfl, rfl, rfl, rfl, hs, -, vi, va, rfl, hv, ha⟩ := hh
        obtain ⟨h1, h2, h3, h4, hs', -, vi', va', e, hv', ha'⟩ := hh'
        subst h1 h2 h3 h4
        simp only [List.cons.injEq, and_true] at e
        obtain ⟨rfl, rfl⟩ := e
        exact .command _ _ _ _ (relD_same _ hv hv') (fun_same hP hrx hry (hs.trans hs'.symm) ha ha')
      | _ => exact hh'.elim
    | _ => exact hh.elim
  | query =>
    cases x with
    | query =>
      cases y with
      | query =>
        obtain ⟨rfl, rfl, rfl, rfl, hs, -, vi, va, rfl, hv, ha⟩ := hh
        obtain ⟨h1, h2, h3, h4, hs', -, vi', va', e, hv', ha'⟩ := hh'
        subst h1 h2 h3 h4
        simp only [List.cons.injEq, and_true] at e
        obtain ⟨rfl, rfl⟩ := e
        exact .query _ _ _ _ (relD_same _ hv hv') (fun_same hP hrx hry (hs.trans hs'.symm) ha ha')
      | _ => exact hh'.elim
    | _ => exact hh.elim

/-- The entries of a pending table's slots, read without their wire ids, are codes of pending entries. -/
theorem news_entries {e : Ty} {shs : List (PendingShape e)} {zs : List ((Ty.dsl .fresh []).den × (pendingEntry shs).den)}
    {sv : List (Bool × List Val)} {sv' : List (Bool × List Val)}
    (hh : Holds2 (ETab L (.dsl .fresh []) (pendingEntry shs)) zs sv)
    (h2 : Forall2 (fun vs vs' => ∃ a b, vs = [a, b] ∧ vs' = [b]) (occupied sv) (occupied sv')) :
    ∃ es, Forall2 (fun z e => RelV L (pendingEntry shs) z.2 e) zs es ∧ Holds2 (fun z vs => vs = [z]) es sv' :=
  forall2_ones (forall2_imp (fun _ _ ⟨vs, ⟨ka, ea, e1, _, hea⟩, ⟨a, b, e2, e3⟩⟩ => by
    rw [e1, List.cons.injEq, List.cons.injEq] at e2
    obtain ⟨-, rfl, -⟩ := e2
    exact ⟨_, e3, hea⟩) (forall2_comp hh h2))

/-- The requests two runs send, read without their wire ids, are codes of pending entries. -/
theorem news_codes {e : Ty} {shs : List (PendingShape e)} {ds : List (String × ExternalDeclaredV)}
    {A C : List PendingSlot} {effsA effsC : List (Requester × EffectV e)} {nA nC : Nat}
    (hA : NewsRel M L shs ds A effsA nA) (hC : NewsRel M L shs ds C effsC nC) :
    ∀ z ∈ codesOf M (shareSlots (seconds (A.map (·.slot))) ++ shareSlots (seconds (C.map (·.slot)))),
      ∃ X, RelV L (pendingEntry shs) X z := by
  have one {A : List PendingSlot} {effs : List (Requester × EffectV e)} {n : Nat} (h : NewsRel M L shs ds A effs n) :
      ∀ z ∈ codesOf M (shareSlots (seconds (A.map (·.slot)))), ∃ X, RelV L (pendingEntry shs) X z := by
    obtain ⟨sv, zs, hS, -, hh, -⟩ := h
    obtain ⟨sv', hS', h2⟩ := seconds_den hS
    obtain ⟨es, hz, he⟩ := news_entries hh h2
    rw [codesOf_eq (slotsDen_share hS') he]
    intro z hzm
    obtain ⟨y, -, hy⟩ := forall2_mem_right hz z hzm
    exact ⟨_, hy⟩
  intro z hz
  rw [codesOf_append] at hz
  rcases List.mem_append.1 hz with hz | hz
  · exact one hA z hz
  · exact one hC z hz

/-- The events two runs apply are codes of events. -/
theorem events_codes {v : ServiceV} {S S' : List (Slot 1)} {evs evs' : List v.event.den0} (h : EventsRel M L S evs)
    (h' : EventsRel M L S' evs') : ∀ z ∈ codesOf M (shareSlots S ++ shareSlots S'), ∃ X, RelV L v.event X z := by
  have one {S : List (Slot 1)} {evs : List v.event.den0} (h : EventsRel M L S evs) :
      ∀ z ∈ codesOf M (shareSlots S), ∃ X, RelV L v.event X z := by
    obtain ⟨sv, hS, hh⟩ := h
    obtain ⟨zs, hz, hzo⟩ := forall2_ones hh
    rw [codesOf_eq (slotsDen_share hS) hzo]
    intro z hzm
    obtain ⟨X, -, hX⟩ := forall2_mem_right hz z hzm
    exact ⟨X, hX⟩
  intro z hz
  rw [codesOf_append] at hz
  rcases List.mem_append.1 hz with hz | hz
  · exact one h z hz
  · exact one h' z hz

/-- News slots whose occupied items are the same multiset, read without their wire ids, hold requests written from the first wire ids `nA`
and `nC` that are alike as multisets. -/
theorem news_multi {e : Ty} {shs : List (PendingShape e)} (hc : (pendingEntry shs).comparable = true)
    {ds : List (String × ExternalDeclaredV)} {A C : List PendingSlot}
    {effsA effsC : List (Requester × EffectV e)} {nA nC : Nat} (hA : NewsRel M L shs ds A effsA nA)
    (hC : NewsRel M L shs ds C effsC nC)
    (h : ∀ y ∈ codesOf M (shareSlots (seconds (A.map (·.slot)))) ++ codesOf M (shareSlots (seconds (C.map (·.slot)))),
      countBy (sameData L (pendingEntry shs)) y (codesOf M (shareSlots (seconds (A.map (·.slot))))) =
        countBy (sameData L (pendingEntry shs)) y (codesOf M (shareSlots (seconds (C.map (·.slot)))))) :
    ∃ psA psC, Forall2 (Step.Writes ds) (effsA.zipIdx nA) psA ∧ Forall2 (Step.Writes ds) (effsC.zipIdx nC) psC ∧
      Multi (PendingAlike PartialBijection.refl) psA psC := by
  obtain ⟨svA, zsA, hSA, -, hhA, xsA, hpA, hqA⟩ := hA
  obtain ⟨svC, zsC, hSC, -, hhC, xsC, hpC, hqC⟩ := hC
  have entries := @news_entries L e shs
  obtain ⟨svA', hSA', h2A⟩ := seconds_den hSA
  obtain ⟨svC', hSC', h2C⟩ := seconds_den hSC
  obtain ⟨esA, hzA, heA⟩ := entries hhA h2A
  obtain ⟨esC, hzC, heC⟩ := entries hhC h2C
  rw [codesOf_eq (slotsDen_share hSA') heA, codesOf_eq (slotsDen_share hSC') heC] at h
  have hz : Multi (fun zA zC => Ty.relV PartialBijection.refl (pendingEntry shs) zA.2 zC.2) zsA zsC :=
    multi_of_codes (r := fun zA zC => Ty.relV PartialBijection.refl (pendingEntry shs) zA.2 zC.2)
      (fun _ _ _ ⟨_, h1, e1⟩ ⟨_, h2, e2⟩ => relV_of_key hc h1 h2 (e1.trans e2.symm))
      (forall2_keys (dataKey L (pendingEntry shs)) hzA) (perm_keys (dataKey L (pendingEntry shs)) h)
      (forall2_keys (dataKey L (pendingEntry shs)) hzC)
  let pend (y : (Ty.dsl .fresh []).den × (pendingEntry shs).den) : Step.Pending e := pendingOf shs y.1 y.2
  obtain ⟨psA, hpsA, hwA⟩ := forall2_perm_left hpA (forall2_map_right pend (fun _ _ h => h.2) hqA)
  obtain ⟨psC, hpsC, hwC⟩ := forall2_perm_left hpC (forall2_map_right pend (fun _ _ h => h.2) hqC)
  exact ⟨psA, psC, hwA, hwC, ((hz.map (f := pend) (g := pend) fun _ _ h => pendingOf_alike shs _ _ h).perm_left
    hpsA).perm_right hpsC⟩

/-- Own slots whose occupied items are the same multiset, read without their places in the queue, hold own commands and queries of the
unique sites `P` that relate as multisets with every id renamed to itself. -/
theorem ownsE_multi {P : List AnySite} (hP : SitesUnique P) {e : Ty} {A C : List OwnSlot} {osA osC : List (EffectV e)}
    {qA qC : Nat} (hA : OwnRelE M L A osA qA) (hC : OwnRelE M L C osC qC)
    (h : (codesOf M (shareSlots (seconds (A.map (·.slot))))).Perm (codesOf M (shareSlots (seconds (C.map (·.slot))))))
    (hrA : ∀ x ∈ osA, x.isRequest = false ∧ x.Reach P) (hrC : ∀ x ∈ osC, x.Reach P) :
    Multi (EffectV.Rel PartialBijection.refl) osA osC := by
  obtain ⟨svA, zsA, hSA, -, hhA, hpA⟩ := hA
  obtain ⟨svC, zsC, hSC, -, hhC, hpC⟩ := hC
  have codes {zs : List (EffectV e × Nat)} {sv : List (Bool × List Val)} {sv' : List (Bool × List Val)}
      (hh : Holds2 (EOwn L e) zs sv)
      (h2 : Forall2 (fun vs vs' => ∃ a b, vs = [a, b] ∧ vs' = [b]) (occupied sv) (occupied sv')) :
      ∃ cs, Forall2 (fun z c => RelV L (.dsl .effect [e]) z.1 c) zs cs ∧ Holds2 (fun z vs => vs = [z]) cs sv' :=
    forall2_ones (forall2_imp (fun _ _ ⟨vs, ⟨zx, e1, hzx⟩, ⟨a, b, e2, e3⟩⟩ => by
      rw [e1, List.cons.injEq, List.cons.injEq] at e2
      obtain ⟨-, rfl, -⟩ := e2
      exact ⟨_, e3, hzx⟩) (forall2_comp hh h2))
  obtain ⟨svA', hSA', h2A⟩ := seconds_den hSA
  obtain ⟨svC', hSC', h2C⟩ := seconds_den hSC
  obtain ⟨csA, hzA, hcA⟩ := codes hhA h2A
  obtain ⟨csC, hzC, hcC⟩ := codes hhC h2C
  have hz : Multi (fun zA zC => ∃ z, RelV L (.dsl .effect [e]) zA.1 z ∧ RelV L (.dsl .effect [e]) zC.1 z) zsA zsC :=
    multi_of_codes (fun _ _ z h1 h2 => ⟨z, h1, h2⟩) hzA
      (perm_codes (slotsDen_share hSA') (slotsDen_share hSC') hcA hcC h) hzC
  have hmem {os : List (EffectV e)} {q : Nat} {zs : List (EffectV e × Nat)} (hp : zs.Perm (os.zipIdx q)) :
      ∀ z ∈ zs, z.1 ∈ os := fun z hz => by
    have := List.mem_map_of_mem (f := Prod.fst) (hp.mem_iff.1 hz)
    rwa [List.zipIdx_map_fst] at this
  have hm := hz.imp_mem (r' := fun zA zC => EffectV.Rel PartialBijection.refl zA.1 zC.1)
    fun zA hzA zC hzC ⟨_, h1, h2⟩ =>
      eff_same hP h1 h2 (hrA _ (hmem hpA zA hzA)).2 (hrC _ (hmem hpC zC hzC)) (hrA _ (hmem hpA zA hzA)).1
  have hfst {os : List (EffectV e)} {q : Nat} {zs : List (EffectV e × Nat)} (hp : zs.Perm (os.zipIdx q)) :
      (zs.map Prod.fst).Perm os := by
    have := hp.map Prod.fst
    rwa [List.zipIdx_map_fst] at this
  exact ((hm.map (f := Prod.fst) (g := Prod.fst) fun _ _ h => h).perm_left (hfst hpA)).perm_right (hfst hpC)

theorem owns_multi {P : List AnySite} (hP : SitesUnique P) {e : Ty} {A C : List OwnSlot} {osA osC : List (OwnEffectV e)}
    {qA qC : Nat} (hA : OwnRel M L A osA qA) (hC : OwnRel M L C osC qC)
    (h : (codesOf M (shareSlots (seconds (A.map (·.slot))))).Perm (codesOf M (shareSlots (seconds (C.map (·.slot))))))
    (hrA : ∀ x ∈ osA, x.Reach P) (hrC : ∀ x ∈ osC, x.Reach P) :
    Multi (OwnEffectV.Rel PartialBijection.refl) osA osC :=
  Multi.of_map (r' := EffectV.Rel PartialBijection.refl) (f := EffectV.own) (g := EffectV.own)
    (fun _ _ h => OwnEffectV.rel_iff.2 h) (ownsE_multi hP hA hC h
    (fun x hx => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      exact ⟨by cases o <;> rfl, hrA o ho⟩)
    (fun x hx => by obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx; exact hrC o ho))

end

end Tazuna.Smt
