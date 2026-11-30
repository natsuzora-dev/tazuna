import Tazuna.Smt.CodeInjective
import Tazuna.Smt.Fire
import Tazuna.Smt.Decide
import Tazuna.Smt.Verdict
import Tazuna.Semantics.StepRename

/-! What the commute questions compare, and what a comparison that holds says of the two results. Records and instance
tables are compared by Gleam's `==` (`eqFn`), which reads bags and tables as multisets; the events two runs apply, the
requests they send and the own effects they queue are compared as multisets of their codes, a request without its
wire id, as `Step.Same` reads them. A multiset comparison names one slot of the two runs by an index variable the
question leaves free (`witT`): that slot's item occurs as often in one run as in the other. The variable sits under the
question's negation, so an unsat answer holds the comparison at every index, which is multiset equality, as cvc5 reads
a bag disequality through one fresh element; and the comparison grows with the slots, not with their square. A
comparison that holds gives the relation the results are compared by with every counter kept and the wire ids the
runs sent matched one to one (`wire_match`); a request or own effect keeps kept functions, which one code fixes only
with the unique sites `P` they are records of (`eff_same`, `pendingOf_alike`). -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- The slots with only each item's second term: a request's entry without its wire id, an own effect without its
place in the queue. -/
def seconds (S : List (Slot 2)) : List (Slot 1) := S.map fun sl => (sl.1, ⟨[sl.2[1]], rfl⟩)

/-- The slots with each flag and item shared: a multiset comparison reads each of them once for every slot. -/
def shareSlots {w : Nat} (S : List (Slot w)) : List (Slot w) :=
  S.map fun sl => (sl.1.share, ⟨sl.2.1.map Term.share, by simp [sl.2.2]⟩)

mutual
/-- Whether every variable the term reads is below `k`. -/
def Term.varsLt (k : Nat) : Term → Bool
  | .var n => decide (n < k)
  | .int _ | .str _ | .bool _ | .ref _ => true
  | .shared _ a | .not a | .len a | .is _ _ a | .sel _ _ _ a => a.varsLt k
  | .and a b | .or a b | .eq a b | .lt a b | .le a b | .add a b | .sub a b | .mul a b | .div a b | .mod a b
  | .cat a b | .slt a b => a.varsLt k && b.varsLt k
  | .ite c a b => c.varsLt k && a.varsLt k && b.varsLt k
  | .ctor _ _ args | .app _ args => Term.varsLts k args
def Term.varsLts (k : Nat) : List Term → Bool
  | [] => true
  | t :: ts => t.varsLt k && Term.varsLts k ts
end

/-- Shared terms found to read only variables below the bound, by hash. -/
abbrev VarsCache := Std.HashMap UInt64 (List Term)

def VarsCache.Ok (k : Nat) (c : VarsCache) : Prop :=
  ∀ (h : UInt64) (l : List Term), c[h]? = some l → ∀ t ∈ l, t.varsLt k = true

-- A hash with no bucket has no terms.
set_option linter.tazuna.silentDefault false in
mutual
/-- Whether every variable the term reads is below `k`, as `Term.varsLt` says, with each shared term checked once
(`Term.refFreeC`). -/
def Term.varsLtC (k : Nat) : Term → VarsCache → Bool × VarsCache
  | .shared h t, c =>
    if (c.getD h []).any (·.same t) then (true, c)
    else let (b, c) := t.varsLtC k c; (b, if b then c.insert h (t :: c.getD h []) else c)
  | .var n, c => (decide (n < k), c)
  | .int _, c | .str _, c | .bool _, c | .ref _, c => (true, c)
  | .not a, c | .len a, c | .is _ _ a, c | .sel _ _ _ a, c => a.varsLtC k c
  | .and a b, c | .or a b, c | .eq a b, c | .lt a b, c | .le a b, c | .add a b, c | .sub a b, c | .mul a b, c
  | .div a b, c | .mod a b, c | .cat a b, c | .slt a b, c =>
    let (x, c) := a.varsLtC k c; if x then b.varsLtC k c else (false, c)
  | .ite p a b, c =>
    let (x, c) := p.varsLtC k c
    if x then (let (y, c) := a.varsLtC k c; if y then b.varsLtC k c else (false, c)) else (false, c)
  | .ctor _ _ args, c | .app _ args, c => Term.varsLtsC k args c
def Term.varsLtsC (k : Nat) : List Term → VarsCache → Bool × VarsCache
  | [], c => (true, c)
  | t :: ts, c => let (x, c) := t.varsLtC k c; if x then Term.varsLtsC k ts c else (false, c)
end

/-- The item of the occupied slot at index `j` among `S`, whose first slot has index `i`; `d` where none is. -/
def indexItem (j d : Term) : Nat → List (Slot 1) → Term
  | _, [] => d
  | i, sl :: S => .ite (.and sl.1 (.eq j (.int i))) sl.2[0] (indexItem j d (i + 1) S)

/-- Whether the slot at index `j` among `S`, whose first slot has index `i`, is occupied. -/
def indexHit (j : Term) : Nat → List (Slot 1) → Term
  | _, [] => .bool false
  | i, sl :: S => .or (.and sl.1 (.eq j (.int i))) (indexHit j (i + 1) S)

/-- The multiset comparison of `A` and `B` at the index `j`: where the slot at index `j` among `A` then `B` is
occupied, its item occurs as often among `A`'s occupied slots as among `B`'s. Under every index this is multiset
equality of the items (`bags_perm`). -/
def witT (j : Term) (A B : List (Slot 1)) : Term :=
  match A ++ B with
  | [] => tt
  | s0 :: S =>
    let x := (indexItem j s0.2[0] 0 (s0 :: S)).share
    .or (.not (indexHit j 0 (s0 :: S))) (.eq (countEqT .eq x A) (countEqT .eq x B))

/-- The items of the slots whose flag holds in the model. -/
def codesOf (M : Model) (S : List (Slot 1)) : List Val :=
  S.filterMap fun sl => if (sl.1.denote M).toBool then some (sl.2[0].denote M) else none

/-- The flags and items of the slots. -/
def slotParts (S : List (Slot 1)) : List Term := S.flatMap fun sl => [sl.1, sl.2[0]]

-- A hash with no bucket has no terms.
set_option linter.tazuna.silentDefault false in
theorem VarsCache.ok_insert {k : Nat} {c : VarsCache} (hc : c.Ok k) (h : UInt64) {t : Term} (ht : t.varsLt k = true) :
    VarsCache.Ok k (c.insert h (t :: c.getD h [])) := by
  intro h' l hl u hu
  by_cases hh : h = h'
  · subst hh
    simp only [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hl
    subst hl
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ht
    · rw [Std.HashMap.getD_eq_getD_getElem?] at hu
      cases hg : c[h]? with
      | none => simp [hg] at hu
      | some l => simp only [hg, Option.getD_some] at hu; exact hc h l hg u hu
  · simp only [Std.HashMap.getElem?_insert, beq_iff_eq, hh, ite_false] at hl
    exact hc h' l hl u hu

-- A hash with no bucket has no terms.
set_option linter.tazuna.silentDefault false in
theorem VarsCache.varsLt_of_any {k : Nat} {c : VarsCache} (hc : c.Ok k) {h : UInt64} {t : Term}
    (ha : (c.getD h []).any (·.same t) = true) : t.varsLt k = true := by
  obtain ⟨u, hu, hs⟩ := List.any_eq_true.1 ha
  rw [Std.HashMap.getD_eq_getD_getElem?] at hu
  cases hg : c[h]? with
  | none => simp [hg] at hu
  | some l => simp only [hg, Option.getD_some] at hu; rw [← Term.eq_of_same hs]; exact hc h l hg u hu

mutual
theorem Term.varsLtC_ok (k : Nat) : (t : Term) → (c : VarsCache) → c.Ok k →
    (t.varsLtC k c).1 = t.varsLt k ∧ (t.varsLtC k c).2.Ok k
  | .shared h t, c, hc => by
    unfold Term.varsLtC
    split
    · rename_i ha; exact ⟨by simp [Term.varsLt, VarsCache.varsLt_of_any hc ha], hc⟩
    · have ih := Term.varsLtC_ok k t c hc
      refine ⟨by simp [Term.varsLt, ih.1], ?_⟩
      simp only
      split
      · rename_i hb; exact VarsCache.ok_insert ih.2 h (ih.1 ▸ hb)
      · exact ih.2
  | .var _, c, hc | .int _, c, hc | .str _, c, hc | .bool _, c, hc | .ref _, c, hc => ⟨rfl, hc⟩
  | .not a, c, hc | .len a, c, hc | .is _ _ a, c, hc | .sel _ _ _ a, c, hc => by
    simpa [Term.varsLtC, Term.varsLt] using Term.varsLtC_ok k a c hc
  | .and a b, c, hc | .or a b, c, hc | .eq a b, c, hc | .lt a b, c, hc | .le a b, c, hc | .add a b, c, hc
  | .sub a b, c, hc | .mul a b, c, hc | .div a b, c, hc | .mod a b, c, hc | .cat a b, c, hc
  | .slt a b, c, hc => by
    have ha := Term.varsLtC_ok k a c hc
    simp only [Term.varsLtC, Term.varsLt]
    split
    · rename_i hx; have hb := Term.varsLtC_ok k b _ ha.2; simp [hb.1, ← ha.1, hx, hb.2]
    · rename_i hx; simp [← ha.1, hx, ha.2]
  | .ite p a b, c, hc => by
    have hp := Term.varsLtC_ok k p c hc
    simp only [Term.varsLtC, Term.varsLt]
    split
    · rename_i hx
      have ha := Term.varsLtC_ok k a _ hp.2
      split
      · rename_i hy; have hb := Term.varsLtC_ok k b _ ha.2; simp [hb.1, ← ha.1, ← hp.1, hx, hy, hb.2]
      · rename_i hy; simp [← ha.1, ← hp.1, hx, hy, ha.2]
    · rename_i hx; simp [← hp.1, hx, hp.2]
  | .ctor _ _ args, c, hc | .app _ args, c, hc => by
    simpa [Term.varsLtC, Term.varsLt] using Term.varsLtsC_ok k args c hc
theorem Term.varsLtsC_ok (k : Nat) : (ts : List Term) → (c : VarsCache) → c.Ok k →
    (Term.varsLtsC k ts c).1 = Term.varsLts k ts ∧ (Term.varsLtsC k ts c).2.Ok k
  | [], c, hc => ⟨rfl, hc⟩
  | t :: ts, c, hc => by
    have ht := Term.varsLtC_ok k t c hc
    simp only [Term.varsLtsC, Term.varsLts]
    split
    · rename_i hx; have hs := Term.varsLtsC_ok k ts _ ht.2; simp [hs.1, ← ht.1, hx, hs.2]
    · rename_i hx; simp [← ht.1, hx, ht.2]
end

theorem Term.varsLtsC_empty (k : Nat) (ts : List Term) : (Term.varsLtsC k ts {}).1 = Term.varsLts k ts :=
  (Term.varsLtsC_ok k ts {} (fun _ _ hl => by simp at hl)).1

theorem Term.varsLt_of_mem {k : Nat} : {ts : List Term} → Term.varsLts k ts = true → ∀ {t}, t ∈ ts → t.varsLt k = true
  | _ :: _, h, _, .head _ => by simp only [Term.varsLts, Bool.and_eq_true] at h; exact h.1
  | _ :: _, h, _, .tail _ ht => by simp only [Term.varsLts, Bool.and_eq_true] at h; exact Term.varsLt_of_mem h.2 ht

mutual
/-- A term that reads only variables below `k` has one value in two models that differ only in the variables from
`k` on. -/
theorem Term.denote_vars (M : Model) {f : Nat → Val} {k : Nat} (hf : ∀ n < k, f n = M.vars n) :
    (t : Term) → t.varsLt k = true → t.denote { M with vars := f } = t.denote M
  | .var n, h => by simp only [Term.varsLt, decide_eq_true_eq] at h; simp [Term.denote, hf n h]
  | .ref _, _ | .int _, _ | .str _, _ | .bool _, _ => rfl
  | .shared _ a, h | .not a, h | .len a, h | .is _ _ a, h => by
    simp only [Term.varsLt] at h; simp [Term.denote, Term.denote_vars M hf a h]
  | .sel _ _ _ a, h => by
    simp only [Term.varsLt] at h; simp only [Term.denote, Term.denote_vars M hf a h]
  | .and a b, h | .or a b, h | .eq a b, h | .lt a b, h | .le a b, h | .add a b, h | .sub a b, h | .mul a b, h
  | .div a b, h | .mod a b, h | .cat a b, h | .slt a b, h => by
    simp only [Term.varsLt, Bool.and_eq_true] at h
    simp [Term.denote, Term.denote_vars M hf a h.1, Term.denote_vars M hf b h.2]
  | .ite c a b, h => by
    simp only [Term.varsLt, Bool.and_eq_true] at h
    simp [Term.denote, Term.denote_vars M hf c h.1.1, Term.denote_vars M hf a h.1.2, Term.denote_vars M hf b h.2]
  | .ctor _ _ args, h | .app _ args, h => by
    simp only [Term.varsLt] at h; simp [Term.denote, Term.denotes_vars M hf args h]
theorem Term.denotes_vars (M : Model) {f : Nat → Val} {k : Nat} (hf : ∀ n < k, f n = M.vars n) :
    (ts : List Term) → Term.varsLts k ts = true → Term.denotes { M with vars := f } ts = Term.denotes M ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Term.varsLts, Bool.and_eq_true] at h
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

theorem countBy_cons (x y : Val) (l : List Val) :
    countBy Val.beq x (y :: l) = (if Val.beq x y then 1 else 0) + countBy Val.beq x l := by
  unfold countBy
  rw [List.filter_cons]
  split <;> (simp; try omega)

/-- How often an item occurs among the occupied slots, as `countEqT` with SMT-LIB's `=` counts it. -/
theorem countEqT_codes (x : Term) : (S : List (Slot 1)) →
    (countEqT .eq x S).denote M = .int (countBy Val.beq (x.denote M) (codesOf M S))
  | [] => rfl
  | (f, xs) :: S => by
    obtain ⟨t, rfl⟩ := xs.one
    have ih := countEqT_codes x S
    simp only [countEqT, countT, List.map_cons, List.zipWith_cons_cons, sumT] at ih ⊢
    have hc : codesOf M ((f, ⟨[t], rfl⟩) :: S) =
        if (f.denote M).toBool then t.denote M :: codesOf M S else codesOf M S := by
      cases hb : (f.denote M).toBool <;> simp [codesOf, hb]
    rw [hc]
    simp only [Term.denote, SlotItems.getElem_mk, List.getElem_cons_zero] at ih ⊢
    rw [ih]
    by_cases hb : (f.denote M).toBool = true
    · simp only [hb, ↓reduceIte, Bool.true_and, countBy_cons]
      show Val.int ((if (x.denote M == t.denote M) = true then Val.int 1 else Val.int 0).toInt + _) = _
      cases he : Val.beq (x.denote M) (t.denote M)
      · have he' : (x.denote M == t.denote M) = false := he
        simp [he', Val.toInt]
      · have he' : (x.denote M == t.denote M) = true := he
        simp [he', Val.toInt]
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

/-- Where the comparison holds at an index naming an occupied slot, that slot's item occurs as often among `A`'s
occupied slots as among `B`'s. -/
theorem witT_holds {j : Term} {n : Nat} (hj : j.denote M = .int n) {A B : List (Slot 1)} (h : Holds M (witT j A B))
    {sl : Slot 1} (hs : (A ++ B)[n]? = some sl) (hf : Holds M sl.1) :
    countBy Val.beq (sl.2[0].denote M) (codesOf M A) = countBy Val.beq (sl.2[0].denote M) (codesOf M B) := by
  unfold witT at h
  split at h
  · rename_i he; rw [he] at hs; simp at hs
  · rename_i s0 S he
    rw [he] at hs
    obtain ⟨hh, hp⟩ := indexHit_of hj 0 (s0 :: S) sl (Nat.zero_le _) (by simpa using hs) hf
    simp only [holds_or, holds_not] at h
    have h := h.resolve_left fun h' => h' hh
    simp only [Holds, Term.denote, countEqT_codes, Term.denote_share, hp, Val.toBool] at h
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

theorem codesOf_append (A B : List (Slot 1)) : codesOf M (A ++ B) = codesOf M A ++ codesOf M B := by
  simp [codesOf, List.filterMap_append]

/-- Slots whose items are not the same multiset have an occupied slot, among both lists', whose item occurs a
different number of times in each. -/
theorem mismatch_of {A B : List (Slot 1)} (h : ¬ (codesOf M A).Perm (codesOf M B)) :
    ∃ (n : Nat) (sl : Slot 1), (A ++ B)[n]? = some sl ∧ Holds M sl.1 ∧
      countBy Val.beq (sl.2[0].denote M) (codesOf M A) ≠ countBy Val.beq (sl.2[0].denote M) (codesOf M B) := by
  rw [perm_of_counts] at h
  simp only [Classical.not_forall] at h
  obtain ⟨y, hy, hne⟩ := h
  rw [← codesOf_append] at hy
  obtain ⟨n, sl, hs, hf, rfl⟩ := mem_codesOf hy
  exact ⟨n, sl, hs, hf, hne⟩

/-- The items of occupied slots that read only variables below `k` are the same in two models that differ only in
the variables from `k` on. -/
theorem codesOf_vars {f : Nat → Val} {k : Nat} (hf : ∀ n < k, f n = M.vars n) {S : List (Slot 1)}
    (hS : ∀ t ∈ slotParts S, t.varsLt k = true) : codesOf { M with vars := f } S = codesOf M S := by
  induction S with
  | nil => rfl
  | cons sl S ih =>
    have h1 : sl.1.varsLt k = true := hS _ (by simp [slotParts])
    have h2 : sl.2[0].varsLt k = true := hS _ (by simp [slotParts])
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
theorem multi_of_codes {α β : Type} {R : α → Val → Prop} {R' : β → Val → Prop} {r : α → β → Prop}
    (hr : ∀ x y z, R x z → R' y z → r x y) {xs : List α} {ys : List β} {zs zs' : List Val}
    (hx : Forall2 R xs zs) (hz : zs.Perm zs') (hy : Forall2 R' ys zs') : Multi r xs ys := by
  obtain ⟨ys', hp, h'⟩ := forall2_perm hz.symm hy
  exact ⟨ys', forall2_imp (fun x y ⟨z, h1, h2⟩ => hr x y z h1 h2) (forall2_comp hx (forall2_flip h')), hp⟩

/-- Event slots whose occupied items are the same multiset hold events that are the same as multisets. -/
theorem events_multi {v : ServiceV} {S S' : List (Slot 1)} {evs evs' : List v.event.den0}
    (h : EventsRel M L S evs) (h' : EventsRel M L S' evs')
    (he : (codesOf M (shareSlots S)).Perm (codesOf M (shareSlots S'))) :
    Multi (Ty.rel0 PBij.refl v.event) evs evs' := by
  obtain ⟨sv, hS, hh⟩ := h
  obtain ⟨sv', hS', hh'⟩ := h'
  obtain ⟨zs, hz, hzo⟩ := forall2_ones hh
  obtain ⟨zs', hz', hzo'⟩ := forall2_ones hh'
  have hm := multi_of_codes (r := fun a b => Ty.rel0 PBij.refl v.event (Ty.down _ v.event_data a)
      (Ty.down _ v.event_data b)) (fun x y z h1 h2 =>
      rel0_same v.event_data (by rwa [Ty.up_down]) (by rwa [Ty.up_down])) hz
      (perm_codes (slotsDen_share hS) (slotsDen_share hS') hzo hzo' he) hz'
  exact Multi.of_map (fun a b h => by simpa [Ty.down_up] using h) hm

/-- Two stored values whose terms Gleam's `==` finds equal are the same value, read as `==` reads it. -/
theorem rel0_of_eqFn {t : Ty} (hd : t.isData = true) (hc : t.comparable = true) {x y : t.den0} {a b : Term}
    (hx : RelV L t (Ty.up t hd x) (a.denote M)) (hy : RelV L t (Ty.up t hd y) (b.denote M))
    {f : Term → Term → Term} (hf : eqFn L t = .ok f) (he : Holds M (f a b)) : Ty.rel0 PBij.refl t x y := by
  have h := eqFn_ok t hf _ _ a b hx hy
  simp only [Holds, h, Val.toBool] at he
  rw [show Ty.deq t (Ty.up t hd x) (Ty.up t hd y) = Ty.deq0 t x y from Ty.deq_up t hd x y] at he
  exact Ty.rel0_deq_right hc (Ty.rel0_refl t hc x) he

/-- An instance from related table entries. -/
theorem instOf_rel {r e : Ty} {m : MachineV r e} {R : PBij} {k k' : m.key.den0} {x x' : m.state.den0}
    (hk : Ty.rel0 R m.key k k') (hx : Ty.rel0 R m.state x x') :
    Step.Instance.Rel R (instOf m k x) (instOf m k' x') := by
  exact ⟨hk, hx⟩

theorem keysDistinct_instancesOf {r e : Ty} (m : MachineV r e) (tbl : m.table.den0) :
    Step.KeysDistinct (instancesOf T m tbl) := by
  have h := (instancesOf_ok (T := T) m tbl).2
  unfold KeysUnique instEntries at h
  unfold Step.KeysDistinct
  rw [List.pairwise_map] at h
  exact h.imp fun hab => hab.1

/-- Related instance tables hold related instances. -/
theorem insts_of_table {r e : Ty} {m : MachineV r e} {R : PBij} {t t' : m.table.den0} (h : Ty.rel0 R m.table t t') :
    Step.Insts.Rel R (instancesOf T m t) (instancesOf T m t') := by
  have hm : Multi (Step.Instance.Rel R) (t.1.map fun (k, x) => instOf m k x) (t'.1.map fun (k, x) => instOf m k x) :=
    Multi.map (fun a b hab => instOf_rel hab.1 hab.2) h
  refine ⟨((hm.perm_left (List.mergeSort_perm _ _).symm).perm_right (List.mergeSort_perm _ _).symm),
    keysDistinct_instancesOf m t, keysDistinct_instancesOf m t'⟩

/-! What the comparisons of the requests and own effects two orders leave say of them, with every id renamed to
itself: a kept function written at one site relates to itself under related captured values, so requests and own
effects with one code relate. -/

/-- Two pending requests that are the same up to `R` on ids, but for their wire ids. -/
def PendingAlike {e : Ty} (R : PBij) (p q : Step.Pending e) : Prop :=
  Sender.Rel R p.sender q.sender ∧ p.external = q.external ∧ RequestV.Rel R p.request q.request

/-- A site's closure records with related captured values relate. -/
theorem _root_.Tazuna.Ir.Site.fn_rel {R : PBij} {Γ : List Ty} {t : Ty} (s : Site Γ t) {env env' : (Ty.tuple Γ).den0}
    (h : Ty.rel0 R (.tuple Γ) env env') : Fun.Rel R (s.fn env) (s.fn env') :=
  ⟨env', rfl, h⟩

-- No `ensures` site means no captured values: the empty list is the meaning, not a fallback.
set_option linter.tazuna.silentDefault false in
theorem ensuresFn_rel {R : PBij} {t : Ty} : (ens : Option ((Γ : List Ty) × Site Γ t)) →
    {a b : (Ty.tuple ((ens.map (·.1)).getD [])).den0} → Ty.rel0 R (.tuple ((ens.map (·.1)).getD [])) a b →
    Option.Rel (Fun.Rel R) (ensuresFn ens a) (ensuresFn ens b)
  | none, _, _, _ => .none
  | some ⟨_, s⟩, _, _, h => .some (s.fn_rel h)

theorem senderShape_rel {R : PBij} : {ks : List Ty} → (sd : SenderShape ks) → {k k' : (Ty.tuple ks).den0} →
    Ty.rel0 R (.tuple ks) k k' → Sender.Rel R (sd.sender k) (sd.sender k')
  | _, .machine n _, (_, ()), (_, ()), h => .machine n (.mk h.1)
  | _, .reaction n, (), (), _ => .reaction n

/-- The pending requests a shape makes of related fields are alike. -/
theorem pendingShape_alike {R : PBij} {e : Ty} (sh : PendingShape e) (i j : Nat) {x y : Ty.dens sh.fields}
    (h : Ty.relV R (.tuple sh.fields) x y) : PendingAlike R (sh.pending i x) (sh.pending j y) := by
  obtain ⟨hk, hi, he, ha, -⟩ := Ty.rel0_down sh.hdata h
  exact ⟨senderShape_rel sh.sender hk, rfl, .mk _ _ _ _ hi (ensuresFn_rel sh.ensures he) (sh.onAnswer.fn_rel ha)⟩

/-- The pending requests related entries code are alike. -/
theorem pendingOf_alike {R : PBij} {e : Ty} : (shs : List (PendingShape e)) → (i j : Nat) →
    {y y' : Ty.alts (shs.map PendingShape.fields)} →
    Ty.relAltsWith Dsl.val (Dsl.relV R) R (shs.map PendingShape.fields) y y' →
    PendingAlike R (pendingOf shs i y) (pendingOf shs j y')
  | sh :: _, i, j, .inl _, .inl _, h => pendingShape_alike sh i j h
  | _ :: shs, i, j, .inr _, .inr _, h => pendingOf_alike shs i j h
  | _ :: _, _, _, .inl _, .inr _, h | _ :: _, _, _, .inr _, .inl _, h => h.elim

/-- The requests a step writes from the wire id `n0` have the ids from `n0` on, one each, in order. -/
theorem writes_ids_range {ds : List (String × ExternalDeclaredV)} {e : Ty} : {effs : List (Sender × EffectV e)} → {n0 : Nat} →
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
theorem wire_match {e : Ty} {n0 : Nat} {xs ys : List (Step.Pending e)} (h : Multi (PendingAlike PBij.refl) xs ys)
    (hx : (xs.map (·.id)).Nodup) (hy : (ys.map (·.id)).Nodup) (hxn : ∀ p ∈ xs, n0 ≤ p.id)
    (hyn : ∀ p ∈ ys, n0 ≤ p.id) :
    ∃ W : PBij, W.shift = none ∧ (∀ i < n0, W.rel i i) ∧ (∀ {i j}, W.rel i j → i < n0 → j = i) ∧
      Multi (Step.Pending.Rel ⟨PBij.refl, W⟩) xs ys := by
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
  let W : PBij := {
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
    (hg : g.asSite ∈ P) (hs : f.site = g.site) {z : Val} (hzf : CapRel L f z) (hzg : CapRel L g z) :
    Fun.Rel PBij.refl f g := by
  obtain ⟨e, hgf⟩ := Fun.eq_siteFn hP g f.toSite hg hf hs.symm
  obtain ⟨site, G, defs, Γ, env, hΓ, ht, body⟩ := f
  obtain ⟨site', G', defs', Γ', env', hΓ', ht', body'⟩ := g
  dsimp only at e hgf
  subst e
  rw [hgf]
  rw [hgf] at hzg
  exact Site.fn_rel ⟨site, G, defs, hΓ, ht, body⟩ (relD_same _ hzf hzg)

/-- Two own commands or queries of the unique sites `P` with one code relate with every id renamed to itself. -/
theorem eff_same {P : List AnySite} (hP : SitesUnique P) {e : Ty} {x y : EffectV e} {z : Val}
    (hx : RelV L (.dsl .effect [e]) x z) (hy : RelV L (.dsl .effect [e]) y z) (hrx : x.Reach P) (hry : y.Reach P)
    (hown : x.isRequest = false) : EffectV.Rel PBij.refl x y := by
  obtain ⟨d, n, hd, hx⟩ := (hx : EffRel L x z)
  obtain ⟨d', n', hd', hy⟩ := (hy : EffRel L y z)
  rw [hd] at hd'
  cases hd'
  rcases hx with ⟨k, key, vals, -, -, hh⟩ | ⟨k, key, vals, hk, rfl, hh⟩
  · cases x with
    | request => simp [EffectV.isRequest] at hown
    | command => exact hh.elim
    | query => exact hh.elim
  rcases hy with ⟨k', key', vals', hk', e', -⟩ | ⟨k', key', vals', hk', e', hh'⟩
  · have := (List.getElem?_eq_some_iff.1 hk').1
    simp only [Val.ctor.injEq] at e'
    omega
  simp only [Val.ctor.injEq, true_and] at e'
  obtain ⟨hkk, rfl⟩ := e'
  obtain rfl : k' = k := by omega
  rw [hk] at hk'
  cases hk'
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

/-- News slots whose occupied items are the same multiset, read without their wire ids, hold requests written from the first wire ids `nA`
and `nC` that are alike as multisets. -/
theorem news_multi {e : Ty} {shs : List (PendingShape e)} {ds : List (String × ExternalDeclaredV)} {A C : List PendingSlot}
    {effsA effsC : List (Sender × EffectV e)} {nA nC : Nat} (hA : NewsRel M L shs ds A effsA nA)
    (hC : NewsRel M L shs ds C effsC nC)
    (h : (codesOf M (shareSlots (seconds (A.map (·.slot))))).Perm (codesOf M (shareSlots (seconds (C.map (·.slot)))))) :
    ∃ psA psC, Forall2 (Step.Writes ds) (effsA.zipIdx nA) psA ∧ Forall2 (Step.Writes ds) (effsC.zipIdx nC) psC ∧
      Multi (PendingAlike PBij.refl) psA psC := by
  obtain ⟨svA, zsA, hSA, -, hhA, xsA, hpA, hqA⟩ := hA
  obtain ⟨svC, zsC, hSC, -, hhC, xsC, hpC, hqC⟩ := hC
  have entries {zs : List ((Ty.dsl .fresh []).den × (pendingEntry shs).den)} {sv : List (Bool × List Val)}
      {sv' : List (Bool × List Val)} (hh : Holds2 (ETab L (.dsl .fresh []) (pendingEntry shs)) zs sv)
      (h2 : Forall2 (fun vs vs' => ∃ a b, vs = [a, b] ∧ vs' = [b]) (occupied sv) (occupied sv')) :
      ∃ es, Forall2 (fun z e => RelV L (pendingEntry shs) z.2 e) zs es ∧ Holds2 (fun z vs => vs = [z]) es sv' :=
    forall2_ones (forall2_imp (fun _ _ ⟨vs, ⟨ka, ea, e1, _, hea⟩, ⟨a, b, e2, e3⟩⟩ => by
      rw [e1, List.cons.injEq, List.cons.injEq] at e2
      obtain ⟨-, rfl, -⟩ := e2
      exact ⟨_, e3, hea⟩) (forall2_comp hh h2))
  obtain ⟨svA', hSA', h2A⟩ := seconds_den hSA
  obtain ⟨svC', hSC', h2C⟩ := seconds_den hSC
  obtain ⟨esA, hzA, heA⟩ := entries hhA h2A
  obtain ⟨esC, hzC, heC⟩ := entries hhC h2C
  have hz : Multi (fun zA zC => Ty.relV PBij.refl (pendingEntry shs) zA.2 zC.2) zsA zsC :=
    multi_of_codes (r := fun zA zC => Ty.relV PBij.refl (pendingEntry shs) zA.2 zC.2)
      (fun _ _ _ h1 h2 => relV_same _ (pendingEntry_data shs) h1 h2) hzA
      (perm_codes (slotsDen_share hSA') (slotsDen_share hSC') heA heC h) hzC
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
    Multi (EffectV.Rel PBij.refl) osA osC := by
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
  have hm := hz.imp_mem (r' := fun zA zC => EffectV.Rel PBij.refl zA.1 zC.1)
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
    (hrA : ∀ x ∈ osA, x.effect.Reach P) (hrC : ∀ x ∈ osC, x.effect.Reach P) :
    Multi (OwnEffectV.Rel PBij.refl) osA osC :=
  Multi.of_map (r' := EffectV.Rel PBij.refl) (f := OwnEffectV.effect) (g := OwnEffectV.effect)
    (fun _ _ h => OwnEffectV.rel_iff.2 h) (ownsE_multi hP hA hC h
    (fun x hx => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      exact ⟨by cases o <;> rfl, hrA o ho⟩)
    (fun x hx => by obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx; exact hrC o ho))

end

end Tazuna.Smt
