import Tazuna.Smt.CodeInjective
import Tazuna.Smt.DecodeRel
import Tazuna.Smt.Fire
import Tazuna.Smt.Decide
import Tazuna.Smt.Verdict
import Tazuna.Semantics.StepReorder

/-! What the commute questions compare, and what a comparison that holds says of the two results. Records and instance
tables are compared by Gleam's `==` (`eqFn`), which reads bags and tables as multisets; the events two runs apply, the
requests they send, a request without its wire id, and the own effects they queue are compared as multisets of their
values by `==` too (`ownEqT` for own effects), as `Step.Same` reads them. A multiset comparison names one slot of
the two runs by an index variable the question leaves free (`witT`): that slot's item occurs as often in one run as in
the other, counted by the comparison's item equality. The variable sits under the question's negation, so an unsat
answer holds the comparison at every index, which is multiset equality, as cvc5 reads a bag disequality through one
fresh element; and the comparison grows with the slots, not with their square. Each item equality reads its items'
codes as a relation `same` on codes does (`ItemsEq`), so what a comparison says depends on the codes alone, which no
index variable changes. A comparison that holds gives the relation the results are compared by with every counter
kept and the wire ids the runs sent matched one to one (`wire_match`); a request or own effect keeps kept functions,
which their values fix only with the unique sites `P` they are records of (`eff_key`, `pendingOf_alike`). -/

namespace Tazuna.Smt

open Tazuna.Ir

variable {s : SmtSort}

/-- The slots with only each item's second term: a request's entry without its wire id, an own effect without its
place in the queue. -/
def seconds {s1 s2 : SmtSort} (S : List (Slot [s1, s2])) : List (Slot [s2]) := S.map fun sl => (sl.1, sl.2.2.1, ())

/-- The slots with each flag and item shared: a multiset comparison reads each of them once for every slot. -/
def shareSlots {s : SmtSort} (S : List (Slot [s])) : List (Slot [s]) :=
  S.map fun sl => (TTerm.share sl.1, TTerm.share sl.2.1, ())

mutual
/-- One past the largest variable the term reads; 0 where it reads none. -/
def TTerm.varBound {s : SmtSort} : TTerm s → Nat
  | .var n => n + 1
  | .int _ | .str _ | .bool _ => 0
  | .shared _ a => a.varBound
  | .not a => a.varBound
  | .len a => a.varBound
  | .is _ _ a => a.varBound
  | .sel _ _ _ a => a.varBound
  | .and a b | .or a b | .lt a b | .le a b | .add a b | .sub a b | .mul a b | .div a b | .mod a b => max a.varBound b.varBound
  | .cat a b | .slt a b => max a.varBound b.varBound
  | .eq a b => max a.varBound b.varBound
  | .ite c a b => max c.varBound (max a.varBound b.varBound)
  | .ctor _ _ args => TTerm.varBounds args
  | .app _ args => args.varBounds
def TTerm.varBounds : List (Σ s, TTerm s) → Nat
  | [] => 0
  | ⟨_, t⟩ :: ts => max t.varBound (TTerm.varBounds ts)
def IntArgs.varBounds {n : Nat} : IntArgs n → Nat
  | .nil => 0
  | .cons a as => max a.varBound as.varBounds
end

/-- Shared terms with their `TTerm.varBound`. -/
abbrev VarsCache := SharedMap Nat

abbrev VarsCache.Ok (c : VarsCache) : Prop := SharedMap.Ok (fun t n => t.2.varBound = n) c

namespace TTerm

mutual
/-- `TTerm.varBound` with each shared term read once, kept by its hash and confirmed by `TTerm.same`. -/
def varBoundC {s : SmtSort} : TTerm s → VarsCache → Nat × VarsCache
  | .shared h t, c =>
    match c.find? h t with
    | some n => (n, c)
    | none => let r := t.varBoundC c; (r.1, r.2.add h t r.1)
  | .var n, c => (n + 1, c)
  | .int _, c | .str _, c | .bool _, c => (0, c)
  | .not a, c | .len a, c | .is _ _ a, c | .sel _ _ _ a, c => a.varBoundC c
  | .and a b, c | .or a b, c | .lt a b, c | .le a b, c | .add a b, c | .sub a b, c | .mul a b, c
  | .div a b, c | .mod a b, c | .cat a b, c | .slt a b, c =>
    let r := a.varBoundC c; let q := b.varBoundC r.2; (max r.1 q.1, q.2)
  | .eq a b, c => let r := a.varBoundC c; let q := b.varBoundC r.2; (max r.1 q.1, q.2)
  | .ite p a b, c =>
    let r := p.varBoundC c; let q := a.varBoundC r.2; let u := b.varBoundC q.2; (max r.1 (max q.1 u.1), u.2)
  | .ctor _ _ args, c => varBoundsC args c
  | .app _ args, c => args.varBoundsC c
def varBoundsC : List (Σ s, TTerm s) → VarsCache → Nat × VarsCache
  | [], c => (0, c)
  | ⟨_, t⟩ :: ts, c => let r := t.varBoundC c; let q := varBoundsC ts r.2; (max r.1 q.1, q.2)
def _root_.Tazuna.Smt.IntArgs.varBoundsC {n : Nat} : IntArgs n → VarsCache → Nat × VarsCache
  | .nil, c => (0, c)
  | .cons t ts, c => let r := t.varBoundC c; let q := ts.varBoundsC r.2; (max r.1 q.1, q.2)
end

mutual
theorem varBoundC_ok {s : SmtSort} : (t : TTerm s) → (c : VarsCache) → c.Ok →
    (t.varBoundC c).1 = t.varBound ∧ (t.varBoundC c).2.Ok
  | .shared h t, c, hc => by
    unfold TTerm.varBoundC
    split
    · rename_i n hf; have e := SharedMap.find?_ok hc hf; exact ⟨by simp only [TTerm.varBound]; exact e.symm, hc⟩
    · have ih := varBoundC_ok t c hc
      exact ⟨by simp [TTerm.varBound, ih.1], SharedMap.add_ok ih.2 h ih.1.symm⟩
  | .var _, c, hc | .int _, c, hc | .str _, c, hc | .bool _, c, hc => ⟨rfl, hc⟩
  | .not a, c, hc | .len a, c, hc | .is _ _ a, c, hc | .sel _ _ _ a, c, hc => by
    simpa [TTerm.varBoundC, TTerm.varBound] using varBoundC_ok a c hc
  | .and a b, c, hc | .or a b, c, hc | .eq a b, c, hc | .lt a b, c, hc | .le a b, c, hc | .add a b, c, hc
  | .sub a b, c, hc | .mul a b, c, hc | .div a b, c, hc | .mod a b, c, hc | .cat a b, c, hc
  | .slt a b, c, hc => by
    have ha := varBoundC_ok a c hc
    have hb := varBoundC_ok b _ ha.2
    simp only [TTerm.varBoundC, TTerm.varBound]
    exact ⟨by rw [ha.1, hb.1], hb.2⟩
  | .ite p a b, c, hc => by
    have hp := varBoundC_ok p c hc
    have ha := varBoundC_ok a _ hp.2
    have hb := varBoundC_ok b _ ha.2
    simp only [TTerm.varBoundC, TTerm.varBound]
    exact ⟨by rw [hp.1, ha.1, hb.1], hb.2⟩
  | .ctor _ _ args, c, hc => by
    simpa [TTerm.varBoundC, TTerm.varBound] using varBoundsC_ok args c hc
  | .app _ args, c, hc => by
    simpa [TTerm.varBoundC, TTerm.varBound] using IntArgs.varBoundsC_ok args c hc
theorem varBoundsC_ok : (ts : List (Σ s, TTerm s)) → (c : VarsCache) → c.Ok →
    (varBoundsC ts c).1 = TTerm.varBounds ts ∧ (varBoundsC ts c).2.Ok
  | [], c, hc => ⟨rfl, hc⟩
  | ⟨_, t⟩ :: ts, c, hc => by
    have ht := varBoundC_ok t c hc
    have hs := varBoundsC_ok ts _ ht.2
    simp only [varBoundsC, TTerm.varBounds]
    exact ⟨by rw [ht.1, hs.1], hs.2⟩
theorem _root_.Tazuna.Smt.IntArgs.varBoundsC_ok {n : Nat} : (ts : IntArgs n) → (c : VarsCache) → c.Ok →
    (ts.varBoundsC c).1 = ts.varBounds ∧ (ts.varBoundsC c).2.Ok
  | .nil, c, hc => ⟨rfl, hc⟩
  | .cons t ts, c, hc => by
    have ht := varBoundC_ok t c hc
    have hs := IntArgs.varBoundsC_ok ts _ ht.2
    simp only [IntArgs.varBoundsC, IntArgs.varBounds]
    exact ⟨by rw [ht.1, hs.1], hs.2⟩
end

end TTerm

/-- The item of the occupied slot at index `j` among `S`, whose first slot has index `i`; `d` where none is. -/
def indexItem (j : TTerm .int) (d : TTerm s) : Nat → List (Slot [s]) → TTerm s
  | _, [] => d
  | i, sl :: S => .ite (.and sl.1 (.eq j (.int i))) sl.2.1 (indexItem j d (i + 1) S)

/-- Whether the slot at index `j` among `S`, whose first slot has index `i`, is occupied. -/
def indexHit (j : TTerm .int) : Nat → List (Slot [s]) → TTerm .bool
  | _, [] => .bool false
  | i, sl :: S => .or (.and sl.1 (.eq j (.int i))) (indexHit j (i + 1) S)

/-- A multiset comparison of two runs' slots: the item equality `eq` the question counts by, and the relation `same` on
codes it reads (`ItemsEq`). -/
structure CmpBag where
  s : SmtSort
  left : List (Slot [s])
  right : List (Slot [s])
  eq : EqT s
  same : Val → Val → Bool

/-- The multiset comparison at the index `j`: where the slot at index `j` among `left` then `right` is occupied, its
item occurs as often among `left`'s occupied slots as among `right`'s, by `eq`. Under every index this is multiset
equality of the items by `same` (`WitsOk`). -/
def witT (j : TTerm .int) (b : CmpBag) : TTerm .bool :=
  match b.left ++ b.right with
  | [] => tt
  | s0 :: S =>
    let x := (indexItem j s0.2.1 0 (s0 :: S)).share
    .or (.not (indexHit j 0 (s0 :: S))) (.eq (countEqT b.eq x b.left) (countEqT b.eq x b.right))

/-- The code of a value of the data type `t` read as the value's canonical term: codes of values `==` finds equal,
and only those, read alike (`dataKey_eq`). -/
def dataKey (L : Layout) (t : Ty) (z : Val) : Option ErlangTerm :=
  if h : t.isData = true then (decodeV L t z).map fun x => Ty.canon t (Ty.down t h x) else none

/-- Gleam's `==` on codes of values of the data type `t`. -/
abbrev sameData (L : Layout) (t : Ty) : Val → Val → Bool := fun p q => decide (dataKey L t p = dataKey L t q)

/-- The code of an own command or query of the event type `e` read as its variant and the canonical terms of its
input and captured values: codes of own effects that are the same command or query, and only those, read alike
(`eff_key`). -/
def ownKey (L : Layout) (e : Ty) : Val → Option (Nat × List (Option ErlangTerm))
  | .ctor _ j vals => if (L.effectsOf e).length ≤ j then
      ((L.ownsOf e)[j - (L.effectsOf e).length]?).map fun key => (j, List.zipWith (dataKey L) key.fields vals)
    else none
  | _ => none

/-- Gleam's `==` on codes of own effects of the event type `e`. -/
abbrev sameOwn (L : Layout) (e : Ty) : Val → Val → Bool := fun p q => decide (ownKey L e p = ownKey L e q)

/-- Gleam's `==` on own effects of the event type `e`: SMT-LIB's `=` where every own kind's fields are eqable, else the
same variant with each field equal by its own `==` (`itemsEq_own`). Every field is data, as the commute question
already asks of its two own kinds' fields (`ownWf`). -/
def ownEqT (L : Layout) (e : Ty) : Except EncodeGap (EqT (L.sort (.dsl .effect [e]))) := do
  let fss := (L.ownsOf e).map (·.fields)
  need (lacksDatas fss.flatten) (if fss.flatten.all (fun t => t.embeddable && t.plainKeys) then some () else none)
  if Ty.eqabless fss then pure .eq else do
    let F ← Found.of L (.dsl .effect [e])
    let fs ← eqFnss L fss
    pure fun x y => altsEqT L F.d (L.effectsOf e).length fss fs (F.view x).share (F.view y).share

/-- The items of the slots whose flag holds in the model. -/
def codesOf (M : Model) (S : List (Slot [s])) : List Val :=
  S.filterMap fun sl => if (sl.1.denote M).toBool then some (sl.2.1.denote M) else none

/-- The flags and items of the slots. -/
def slotParts (S : List (Slot [s])) : List (Σ s, TTerm s) := S.flatMap fun sl => [⟨_, sl.1⟩, ⟨_, sl.2.1⟩]
theorem TTerm.varBoundsC_empty (ts : List (Σ s, TTerm s)) : (TTerm.varBoundsC ts {}).1 = TTerm.varBounds ts :=
  (TTerm.varBoundsC_ok ts {} SharedMap.ok_empty).1

theorem TTerm.varBound_le_of_mem {k : Nat} : {ts : List (Σ s, TTerm s)} → TTerm.varBounds ts ≤ k → ∀ {t}, t ∈ ts →
    t.2.varBound ≤ k
  | ⟨_, _⟩ :: _, h, _, .head _ => by simp only [TTerm.varBounds, Nat.max_le] at h; exact h.1
  | ⟨_, _⟩ :: _, h, _, .tail _ ht => by simp only [TTerm.varBounds, Nat.max_le] at h; exact TTerm.varBound_le_of_mem h.2 ht

mutual
/-- A term that reads only variables below `k` has one value in two models that differ only in the variables from
`k` on. -/
theorem TTerm.denote_vars (M : Model) {f : Nat → Val} {k : Nat} (hf : ∀ n < k, f n = M.vars n) {s : SmtSort} :
    (t : TTerm s) → t.varBound ≤ k → t.denote { M with vars := f } = t.denote M
  | .var n, h => by simp only [TTerm.varBound] at h; simp [TTerm.denote, hf n h]
  | .int _, _ | .str _, _ | .bool _, _ => rfl
  | .shared _ a, h | .not a, h | .len a, h | .is _ _ a, h | .sel _ _ _ a, h => by
    simp only [TTerm.varBound] at h; simp only [TTerm.denote, TTerm.denote_vars M hf a h]
  | .and a b, h | .or a b, h | .eq a b, h | .lt a b, h | .le a b, h | .add a b, h | .sub a b, h | .mul a b, h
  | .div a b, h | .mod a b, h | .cat a b, h | .slt a b, h => by
    simp only [TTerm.varBound, Nat.max_le] at h
    simp only [TTerm.denote, TTerm.denote_vars M hf a h.1, TTerm.denote_vars M hf b h.2]
  | .ite c a b, h => by
    simp only [TTerm.varBound, Nat.max_le] at h
    simp only [TTerm.denote, TTerm.denote_vars M hf c h.1, TTerm.denote_vars M hf a h.2.1, TTerm.denote_vars M hf b h.2.2]
  | .ctor _ _ args, h => by
    simp only [TTerm.varBound] at h; simp only [TTerm.denote, TTerm.denotes_vars M hf args h]
  | .app _ args, h => by
    simp only [TTerm.varBound] at h; simp only [TTerm.denote, IntArgs.denotes_vars M hf args h]
theorem TTerm.denotes_vars (M : Model) {f : Nat → Val} {k : Nat} (hf : ∀ n < k, f n = M.vars n) :
    (ts : List (Σ s, TTerm s)) → TTerm.varBounds ts ≤ k → TTerm.denotes { M with vars := f } ts = TTerm.denotes M ts
  | [], _ => rfl
  | ⟨_, t⟩ :: ts, h => by
    simp only [TTerm.varBounds, Nat.max_le] at h
    simp only [TTerm.denotes, TTerm.denote_vars M hf t h.1, TTerm.denotes_vars M hf ts h.2]
theorem IntArgs.denotes_vars (M : Model) {f : Nat → Val} {k : Nat} (hf : ∀ n < k, f n = M.vars n) {n : Nat} :
    (ts : IntArgs n) → ts.varBounds ≤ k → IntArgs.denotes { M with vars := f } ts = IntArgs.denotes M ts
  | .nil, _ => rfl
  | .cons t ts, h => by
    simp only [IntArgs.varBounds, Nat.max_le] at h
    simp only [IntArgs.denotes, TTerm.denote_vars M hf t h.1, IntArgs.denotes_vars M hf ts h.2]
end

section
variable {M : Model} {L : Layout} {T : List TypeDecl}

theorem slotsDen_share {s : SmtSort} : {S : List (Slot [s])} → {sv : List (Bool × List Val)} → SlotsDen M S sv →
    SlotsDen M (shareSlots S) sv
  | [], [], _ => trivial
  | (f, x, ()) :: S, (b, vs) :: sv, ⟨hf, hx, h⟩ =>
    ⟨by simp [hf], by rw [← hx]; simp [SlotItems.denotes], slotsDen_share h⟩

theorem seconds_den {s1 s2 : SmtSort} : {S : List (Slot [s1, s2])} → {sv : List (Bool × List Val)} → SlotsDen M S sv →
    ∃ sv', SlotsDen M (seconds S) sv' ∧
      Forall2 (fun vs vs' => ∃ a b, vs = [a, b] ∧ vs' = [b]) (occupied sv) (occupied sv')
  | [], [], _ => ⟨[], trivial, trivial⟩
  | (f, a, c, ()) :: S, (b, vs) :: sv, ⟨hf, hx, h⟩ => by
    obtain ⟨sv', h1, h2⟩ := seconds_den h
    refine ⟨(b, [c.denote M]) :: sv', ⟨hf, by simp [SlotItems.denotes], h1⟩, ?_⟩
    simp only [SlotItems.denotes] at hx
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
def ItemsEq (M : Model) {s : SmtSort} (eq : EqT s) (same : Val → Val → Bool) (Z : List Val) : Prop :=
  ∀ a c : TTerm s, a.denote M ∈ Z → c.denote M ∈ Z →
    (eq a c).denote M = .bool (same (a.denote M) (c.denote M))

/-- How often an item occurs among the occupied slots, as `countEqT` with an item equality that reads their codes as
`same` counts it. -/
theorem countEqT_same {eq : EqT s} {same : Val → Val → Bool} {Z : List Val} (hI : ItemsEq M eq same Z)
    {x : TTerm s} (hx : x.denote M ∈ Z) : (S : List (Slot [s])) → (∀ y ∈ codesOf M S, y ∈ Z) →
    (countEqT eq x S).denote M = .int (countBy same (x.denote M) (codesOf M S))
  | [], _ => rfl
  | (f, t, ()) :: S, hS => by
    have hc : codesOf M ((f, t, ()) :: S) =
        if (f.denote M).toBool then t.denote M :: codesOf M S else codesOf M S := by
      cases hb : (f.denote M).toBool <;> simp [codesOf, hb]
    rw [hc] at hS ⊢
    have hS' : ∀ y ∈ codesOf M S, y ∈ Z := fun y hy => hS y (by split <;> simp [hy])
    have ih := countEqT_same hI hx S hS'
    have e : countEqT eq x ((f, t, ()) :: S) =
        TTerm.add (TTerm.ite (TTerm.and f (eq x t)) (.int 1) (.int 0)) (countEqT eq x S) := rfl
    rw [e]
    simp only [TTerm.denote]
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
theorem indexHit_of {j : TTerm .int} {n : Nat} (hj : j.denote M = .int n) : (i : Nat) → (S : List (Slot [s])) →
    (sl : Slot [s]) → i ≤ n → S[n - i]? = some sl → Holds M sl.1 →
    Holds M (indexHit j i S) ∧ ∀ d, (indexItem j d i S).denote M = sl.2.1.denote M
  | _, [], _, _, h, _ => by simp at h
  | i, s :: S, sl, hi, h, hf => by
    by_cases e : n = i
    · subst e
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      have hq : Holds M (.and s.1 (.eq j (.int n))) := by
        rw [holds_and]
        refine ⟨hf, ?_⟩
        simp [Holds, TTerm.denote, hj, Val.toBool, int_beq_int]
      refine ⟨(holds_or _ _).2 (.inl hq), fun d => ?_⟩
      have hq' : ((TTerm.and s.1 (.eq j (.int n))).denote M).toBool = true := hq
      simp only [indexItem, TTerm.denote] at hq' ⊢
      simp [hq']
    · have h' : S[n - (i + 1)]? = some sl := by
        rw [show n - i = (n - (i + 1)) + 1 by omega] at h
        simpa using h
      obtain ⟨h1, h2⟩ := indexHit_of hj (i + 1) S sl (by omega) h' hf
      refine ⟨(holds_or _ _).2 (.inr h1), fun d => ?_⟩
      have hq : ((TTerm.and s.1 (.eq j (.int i))).denote M).toBool = false := by
        simp [TTerm.denote, hj, Val.toBool, int_beq_int, e]
      simp only [indexItem, TTerm.denote] at hq ⊢
      simp only [hq, Bool.false_eq_true, ↓reduceIte]
      exact h2 d

/-- An occupied slot's item is among the slots' items. -/
theorem item_mem_codesOf {S : List (Slot [s])} {sl : Slot [s]} (hs : sl ∈ S) (hf : Holds M sl.1) :
    sl.2.1.denote M ∈ codesOf M S :=
  List.mem_filterMap.2 ⟨sl, hs, by simp [show (sl.1.denote M).toBool = true from hf]⟩

theorem codesOf_append (A B : List (Slot [s])) : codesOf M (A ++ B) = codesOf M A ++ codesOf M B := by
  simp [codesOf, List.filterMap_append]

/-- Where the comparison holds at an index naming an occupied slot, and its item equality reads the items' codes as
`same` does, that slot's item occurs as often among `left`'s occupied slots as among `right`'s, by `same`. -/
theorem witT_holds {j : TTerm .int} {n : Nat} (hj : j.denote M = .int n) {b : CmpBag}
    (hI : ItemsEq M b.eq b.same (codesOf M (b.left ++ b.right))) (h : Holds M (witT j b))
    {sl : Slot [b.s]} (hs : (b.left ++ b.right)[n]? = some sl) (hf : Holds M sl.1) :
    countBy b.same (sl.2.1.denote M) (codesOf M b.left) = countBy b.same (sl.2.1.denote M) (codesOf M b.right) := by
  have hmem : sl.2.1.denote M ∈ codesOf M (b.left ++ b.right) := item_mem_codesOf (List.mem_of_getElem? hs) hf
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
    have hx : (indexItem j s0.2.1 0 (s0 :: S)).share.denote M ∈ codesOf M (b.left ++ b.right) := by
      rw [TTerm.denote_share, hp]; exact hmem
    simp only [Holds, TTerm.denote, countEqT_same hI hx _ (hsub (.inl rfl)), countEqT_same hI hx _ (hsub (.inr rfl)), Val.toBool] at h
    simp only [TTerm.denote_share, hp] at h
    have h' : Val.beq (.int _) (.int _) = true := h
    simpa [Val.beq, natCast_beq] using h'

/-- An item of an occupied slot is the item of the slot at some index. -/
theorem mem_codesOf {S : List (Slot [s])} {y : Val} (h : y ∈ codesOf M S) :
    ∃ (n : Nat) (sl : Slot [s]), S[n]? = some sl ∧ Holds M sl.1 ∧ sl.2.1.denote M = y := by
  obtain ⟨sl, hm, hy⟩ := List.mem_filterMap.1 h
  obtain ⟨n, hn, e⟩ := List.getElem_of_mem hm
  refine ⟨n, sl, by rw [List.getElem?_eq_getElem hn, e], ?_⟩
  by_cases hb : (sl.1.denote M).toBool = true
  · simp only [hb, ↓reduceIte, Option.some.injEq] at hy; exact ⟨hb, hy⟩
  · simp [hb] at hy

/-- Slots whose items an item of either occurs in a different number of times, by `same`, have an occupied slot, among
both lists', whose item does. -/
theorem mismatch_of {A B : List (Slot [s])} {same : Val → Val → Bool}
    (h : ¬ ∀ y ∈ codesOf M A ++ codesOf M B, countBy same y (codesOf M A) = countBy same y (codesOf M B)) :
    ∃ (n : Nat) (sl : Slot [s]), (A ++ B)[n]? = some sl ∧ Holds M sl.1 ∧
      countBy same (sl.2.1.denote M) (codesOf M A) ≠ countBy same (sl.2.1.denote M) (codesOf M B) := by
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
theorem codesOf_vars {f : Nat → Val} {k : Nat} (hf : ∀ n < k, f n = M.vars n) {S : List (Slot [s])}
    (hS : ∀ t ∈ slotParts S, t.2.varBound ≤ k) : codesOf { M with vars := f } S = codesOf M S := by
  induction S with
  | nil => rfl
  | cons sl S ih =>
    have h1 : sl.1.varBound ≤ k := hS ⟨_, sl.1⟩ (by simp [slotParts])
    have h2 : sl.2.1.varBound ≤ k := hS ⟨_, sl.2.1⟩ (by simp [slotParts])
    have ih := ih fun t ht => hS t (by
      simp only [slotParts, List.flatMap_cons, List.mem_append] at ht ⊢; exact .inr ht)
    simp only [codesOf, List.filterMap_cons] at ih ⊢
    rw [TTerm.denote_vars M hf _ h1, TTerm.denote_vars M hf _ h2, ih]

/-- Slots whose terms denote these flags and items hold these occupied items in order. -/
theorem codesOf_eq : {S : List (Slot [s])} → {sv : List (Bool × List Val)} → {ys : List Val} → SlotsDen M S sv →
    Holds2 (fun z vs => vs = [z]) ys sv → codesOf M S = ys
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, h => h.elim
  | (f, t, ()) :: S, (b, vs) :: sv, ys, ⟨hf, hx, h⟩, hh => by
    change f.denote M = .bool b at hf
    change [t.denote M] = vs at hx
    cases b
    · simp only [Holds2, occupied, List.filterMap_cons, Bool.false_eq_true, ↓reduceIte] at hh
      simp only [codesOf, List.filterMap_cons, hf, Val.toBool, Bool.false_eq_true, ↓reduceIte]
      exact codesOf_eq h hh
    · obtain ⟨y, ys'⟩ := ys
      · simp [Holds2, occupied, Forall2] at hh
      simp only [Holds2, occupied, List.filterMap_cons, ↓reduceIte, Forall2] at hh
      simp only [codesOf, List.filterMap_cons, hf, Val.toBool, ↓reduceIte]
      rw [← hx] at hh
      obtain ⟨e, hh⟩ := hh
      simp only [List.cons.injEq, and_true] at e
      rw [e]
      congr 1
      exact codesOf_eq h hh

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
  exact Ty.canonBy_rel (P := PartialBijection.refl) (fun {c c'} h => (h : c = c') ▸ rfl) t _ _
    (Ty.rel0_down hd hrel)

/-- Codes of two values read alike exactly where Gleam's `==` finds the values equal. -/
theorem sameData_eq {t : Ty} (hc : t.comparable = true) {X Y : t.den} {za zb : Val} (hX : RelV L t X za)
    (hY : RelV L t Y zb) : sameData L t za zb = Ty.deq t X Y := by
  have hd := Ty.isData_of_comparable t hc
  simp only [sameData, dataKey_of hc hX, dataKey_of hc hY, Ty.deq_down hd]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Option.some.injEq]
  exact (Ty.canon_iff t hc _ _).symm

/-- Gleam's `==` reads codes of values as `sameData` does. -/
theorem itemsEq_data {t : Ty} (hc : t.comparable = true) {eq : EqT (L.sort t)} (heq : EqOk M L t eq)
    {Z : List Val} (hZ : ∀ z ∈ Z, ∃ X, RelV L t X z) : ItemsEq M eq (sameData L t) Z := fun a c ha hc' => by
  obtain ⟨X, hX⟩ := hZ _ ha
  obtain ⟨Y, hY⟩ := hZ _ hc'
  rw [heq X Y a c hX hY, sameData_eq hc hX hY]

/-- Values whose codes read alike are the same value, read as `==` reads it. -/
theorem relV_of_key {t : Ty} (hc : t.comparable = true) {X Y : t.den} {za zb : Val} (hX : RelV L t X za)
    (hY : RelV L t Y zb) (he : dataKey L t za = dataKey L t zb) : Ty.relV ValRen.refl t X Y := by
  have hd := Ty.isData_of_comparable t hc
  have hq : Ty.deq t X Y = true := by rw [← sameData_eq hc hX hY]; simp [sameData, he]
  rw [Ty.deq_down hd] at hq
  rw [← Ty.up_down t hd X, ← Ty.up_down t hd Y]
  exact Ty.relV_up_of hd (Ty.rel0_deq_right hc (Ty.rel0_refl t hc _) hq)

/-- Event slots whose occupied items occur alike, by `==`, hold events that are the same as multisets. -/
theorem events_multi {v : ServiceV} (hc : v.event.comparable = true) {S S' : List (Slot [L.sort v.event])}
    {evs evs' : List v.event.den0} (h : EventsRel M L S evs) (h' : EventsRel M L S' evs')
    (he : ∀ y ∈ codesOf M (shareSlots S) ++ codesOf M (shareSlots S'),
      countBy (sameData L v.event) y (codesOf M (shareSlots S)) =
        countBy (sameData L v.event) y (codesOf M (shareSlots S'))) :
    Multi (Ty.rel0 ValRen.refl v.event) evs evs' := by
  obtain ⟨sv, hS, hh⟩ := h
  obtain ⟨sv', hS', hh'⟩ := h'
  obtain ⟨zs, hz, hzo⟩ := forall2_ones hh
  obtain ⟨zs', hz', hzo'⟩ := forall2_ones hh'
  rw [codesOf_eq (slotsDen_share hS) hzo, codesOf_eq (slotsDen_share hS') hzo'] at he
  have hm := multi_of_codes (r := fun a b => Ty.rel0 ValRen.refl v.event (Ty.down _ v.event_data a)
      (Ty.down _ v.event_data b)) (fun _ _ _ ⟨_, h1, e1⟩ ⟨_, h2, e2⟩ =>
      Ty.rel0_down v.event_data (relV_of_key hc h1 h2 (e1.trans e2.symm)))
      (forall2_keys (dataKey L v.event) hz) (perm_keys (dataKey L v.event) he) (forall2_keys (dataKey L v.event) hz')
  exact Multi.of_map (fun a b h => by simpa [Ty.down_up] using h) hm

/-- Two stored values whose terms Gleam's `==` finds equal are the same value, read as `==` reads it. -/
theorem rel0_of_eqFn {t : Ty} (hd : t.isData = true) (hc : t.comparable = true) {x y : t.den0} {a b : TTerm (L.sort t)}
    (hx : RelV L t (Ty.up t hd x) (a.denote M)) (hy : RelV L t (Ty.up t hd y) (b.denote M))
    {f : EqT (L.sort t)} (hf : eqFn L t = .ok f) (he : Holds M (f a b)) : Ty.rel0 ValRen.refl t x y := by
  have h := eqFn_ok t hf _ _ a b hx hy
  simp only [Holds, h, Val.toBool] at he
  rw [show Ty.deq t (Ty.up t hd x) (Ty.up t hd y) = Ty.deq0 t x y from Ty.deq_up t hd x y] at he
  exact Ty.rel0_deq_right hc (Ty.rel0_refl t hc x) he

/-- Related instance tables hold related instances. -/
theorem insts_of_table {r e : Ty} {m : MachineV r e} {R : ValRen} {t t' : m.table.den0} (h : Ty.rel0 R m.table t t') :
    Step.Insts.Rel R (instancesIn T m t) (instancesIn T m t') := by
  have hm : Multi (Step.Instance.Rel R) (t.1.map fun (k, x) => instOf m k x) (t'.1.map fun (k, x) => instOf m k x) :=
    Multi.map (fun _ _ hab => ⟨hab.1, hab.2⟩) h
  exact (hm.perm_left (List.mergeSort_perm _ _).symm).perm_right (List.mergeSort_perm _ _).symm

/-! What the comparisons of the requests and own effects two orders leave say of them, with every id renamed to
itself: a kept function written at one site relates to itself under related captured values, so requests and own
effects with one code relate. -/

/-- Two pending requests that are the same up to `R` on ids, but for their wire ids. -/
def PendingAlike {e : Ty} (R : ValRen) (p q : Step.Pending e) : Prop :=
  Requester.Rel R p.requester q.requester ∧ p.external = q.external ∧ RequestV.Rel R p.request q.request

theorem ensuresFn_rel {R : ValRen} {i o : Ty} {j : Option Ty} :
    (k : Ensures (fun t => (Γ : List Ty) × DataSite Γ t) i o j) → {a b : (Ty.tuple k.capturedΓ).den0} →
    Ty.rel0 R (.tuple k.capturedΓ) a b → Ensures.Rel R (k.fn a) (k.fn b)
  | .command, _, _, _ => .command
  | .query ⟨_, s⟩, _, _, h => .query (s.fn_rel h)

theorem requesterShape_rel {R : ValRen} : {ks : List Ty} → (sd : RequesterShape ks) → {k k' : (Ty.tuple ks).den0} →
    Ty.rel0 R (.tuple ks) k k' → Requester.Rel R (sd.requester k) (sd.requester k')
  | _, .machine n _, (_, ()), (_, ()), h => .machine n (.mk h.1)
  | _, .reaction n, (), (), _ => .reaction n

/-- The pending requests a shape makes of related fields are alike. -/
theorem pendingShape_alike {R : ValRen} {e : Ty} (sh : PendingShape e) (i j : Nat) {x y : Ty.dens sh.fields}
    (h : Ty.relV R (.tuple sh.fields) x y) : PendingAlike R (sh.pending i x) (sh.pending j y) := by
  obtain ⟨hk, hi, he, ha, -⟩ := Ty.rel0_down sh.hdata h
  exact ⟨requesterShape_rel sh.requester hk, rfl, .mk _ _ _ _ hi (ensuresFn_rel sh.ensures he) (sh.onAnswer.fn_rel ha)⟩

/-- The pending requests related entries code are alike. -/
theorem pendingOf_alike {R : ValRen} {e : Ty} : (shs : List (PendingShape e)) → (i j : Nat) →
    {y y' : Ty.alts (shs.map PendingShape.fields)} →
    Ty.relAltsWith Dsl.val (Dsl.relV R) R (shs.map PendingShape.fields) y y' →
    PendingAlike R (pendingOf shs i y) (pendingOf shs j y')
  | sh :: _, i, j, .inl _, .inl _, h => pendingShape_alike sh i j h
  | _ :: shs, i, j, .inr _, .inr _, h => pendingOf_alike shs i j h
  | _ :: _, _, _, .inl _, .inr _, h | _ :: _, _, _, .inr _, .inl _, h => h.elim

theorem relV_of_down {R : ValRen} {t : Ty} (hd : t.isData = true) {x x' : t.den} {y y' : t.den0}
    (hy : Ty.down t hd x = y) (hy' : Ty.down t hd x' = y') (h : Ty.rel0 R t y y') : Ty.relV R t x x' := by
  subst hy hy'
  have := Ty.relV_up_of hd h
  rwa [Ty.up_down, Ty.up_down] at this

/-- A kept function related to itself relates its captured values to themselves. -/
theorem fun_self {R : ValRen} {t : Ty} {f : Fun t} (h : Fun.Rel R f f) : Ty.rel0 R (.tuple f.Γ) f.env f.env := by
  obtain ⟨env', he, hr⟩ := h
  obtain ⟨⟨Γ, src, env⟩, ht⟩ := f
  simp only [Fun.mk.injEq, Closure.mk.injEq, true_and] at he
  cases eq_of_heq he.2
  exact hr

theorem requesterShape_self {R : ValRen} : {ks : List Ty} → (sd : RequesterShape ks) → {k : (Ty.tuple ks).den0} →
    Requester.Rel R (sd.requester k) (sd.requester k) → Ty.rel0 R (.tuple ks) k k
  | _, .machine _ _, (_, ()), h => by
    cases h with
    | machine _ hk => cases hk with | mk hk => exact ⟨hk, trivial⟩
  | _, .reaction _, (), _ => trivial

theorem ensuresFn_self {R : ValRen} {i o : Ty} {j : Option Ty} :
    (k : Ensures (fun t => (Γ : List Ty) × DataSite Γ t) i o j) → {a : (Ty.tuple k.capturedΓ).den0} →
    Ensures.Rel R (k.fn a) (k.fn a) → Ty.rel0 R (.tuple k.capturedΓ) a a
  | .command, _, _ => trivial
  | .query ⟨_, _⟩, _, h => by cases h with | query h => exact fun_self h

/-- A pending request alike to itself has fields related to themselves: the converse of `pendingShape_alike`. -/
theorem pendingShape_self {R : ValRen} {e : Ty} (sh : PendingShape e) (i : Nat) {x : Ty.dens sh.fields}
    (h : PendingAlike R (sh.pending i x) (sh.pending i x)) : Ty.relV R (.tuple sh.fields) x x := by
  obtain ⟨hk, -, hr⟩ := h
  dsimp only [PendingShape.pending] at hk hr
  have h0 : Ty.rel0 R (.tuple sh.fields) (Ty.down _ sh.hdata x) (Ty.down _ sh.hdata x) := by
    generalize hy : Ty.down (.tuple sh.fields) sh.hdata x = y at hk hr
    obtain ⟨yk, yi, ye, ya, ⟨⟩⟩ := y
    cases hr with
    | mk _ _ _ _ hv he ha => exact ⟨requesterShape_self sh.requester hk, hv, ensuresFn_self sh.ensures he, fun_self ha, trivial⟩
  exact relV_of_down sh.hdata rfl rfl h0

/-- The entry of a pending request alike to itself relates to itself: the converse of `pendingOf_alike`. -/
theorem pendingOf_self {R : ValRen} {e : Ty} : (shs : List (PendingShape e)) → (i : Nat) →
    {y : Ty.alts (shs.map PendingShape.fields)} → PendingAlike R (pendingOf shs i y) (pendingOf shs i y) →
    Ty.relAltsWith Dsl.val (Dsl.relV R) R (shs.map PendingShape.fields) y y
  | sh :: _, i, .inl _, h => pendingShape_self sh i h
  | _ :: shs, i, .inr _, h => pendingOf_self shs i h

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
theorem wire_match {e : Ty} {n0 : Nat} {xs ys : List (Step.Pending e)} (h : Multi (PendingAlike ValRen.refl) xs ys)
    (hx : (xs.map (·.id)).Nodup) (hy : (ys.map (·.id)).Nodup) (hxn : ∀ p ∈ xs, n0 ≤ p.id)
    (hyn : ∀ p ∈ ys, n0 ≤ p.id) :
    ∃ W : PartialBijection, (∀ i < n0, W.rel i i) ∧ (∀ {i j}, W.rel i j → i < n0 → j = i) ∧
      Multi (Step.Pending.Rel ⟨ValRen.refl, W⟩) xs ys := by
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
  refine ⟨W, fun i hi => .inl ⟨hi, rfl⟩, fun {i j} hij hi => ?_, zs, ?_, hzp⟩
  · rcases hij with ⟨-, rfl⟩ | hij
    · rfl
    · have := (hpn _ hij).1; simp only at this; omega
  · exact forall2_imp (fun p q ⟨ha, hm⟩ => ⟨.inr (List.mem_map_of_mem (f := fun pq : Step.Pending e × Step.Pending e =>
      (pq.1.id, pq.2.id)) hm), ha⟩) (forall2_zip_mem hz)

/-- Data values whose codes read alike are the same value. -/
theorem relD_of_key {t : Ty} (hc : t.comparable = true) {x y : t.den0} {za zb : Val} (hx : RelD L t x za)
    (hy : RelD L t y zb) (he : dataKey L t za = dataKey L t zb) : Ty.rel0 ValRen.refl t x y := by
  have hd := Ty.isData_of_comparable t hc
  have h := Ty.rel0_down hd (relV_of_key hc (relD_up t hd x za hx) (relD_up t hd y zb hy) he)
  simpa only [Ty.down_up] using h

/-- Kept functions written at one site of the unique sites `P`, whose captured values' codes read alike, relate. -/
theorem fun_key {P : List AnySite} (hP : SitesUnique P) {t : Ty} {f g : Fun t} (hf : f.asSite ∈ P)
    (hg : g.asSite ∈ P) (hs : f.source.site = g.source.site) (hc : (Ty.tuple f.Γ).comparable = true) {zf zg : Val}
    (hzf : CapRel L f zf) (hzg : CapRel L g zg) (hk : dataKey L (.tuple f.Γ) zf = dataKey L (.tuple f.Γ) zg) :
    Fun.Rel ValRen.refl f g := by
  obtain ⟨e, hgf⟩ := Fun.eq_siteFn hP g f.toDataSite hg hf hs.symm
  obtain ⟨⟨Γ, ⟨site, G, defs, hΓ, hF, body⟩, env⟩, ht⟩ := f
  obtain ⟨⟨Γ', ⟨site', G', defs', hΓ', hF', body'⟩, env'⟩, ht'⟩ := g
  dsimp only at e hgf
  subst e
  rw [hgf]
  rw [hgf] at hzg
  exact DataSite.fn_rel ⟨⟨site, G, defs, hΓ, hF, body⟩, ht⟩ (relD_of_key hc hzf hzg hk)

/-- An own effect's code: its own kind's variant, after the request kinds', with its input and captured values. -/
theorem own_code {e : Ty} (hc : ∀ key ∈ L.ownsOf e, ∀ t ∈ key.fields, t.comparable = true) {x : EffectV e} {z : Val}
    (hx : RelV L (.dsl .effect [e]) x z) (hown : x.isRequest = false) :
    ∃ d n k key t1 t2 vi va, L.find? (.dsl .effect [e]) = some (d, n) ∧ (L.ownsOf e)[k]? = some key ∧
      key.fields = [t1, t2] ∧ z = .ctor d ((L.effectsOf e).length + k) [vi, va] ∧
      (∃ X : t1.den, RelV L t1 X vi) ∧ (∃ X : t2.den, RelV L t2 X va) := by
  obtain _ | x := x
  · simp [EffectV.isRequest] at hown
  obtain ⟨d, n, hd, k, key, vals, hk, rfl, hh⟩ := (hx : EffRel L (EffectV.own x) z)
  have hcf := hc key (List.mem_of_getElem? hk)
  cases key with
  | command ev name c i j a =>
    cases x with
    | command =>
      obtain ⟨rfl, rfl, rfl, rfl, -, hΓ, vi, va, rfl, hv, ha⟩ := hh
      have hi := Ty.isData_of_comparable _ (hcf _ (List.mem_cons_self ..))
      have ha' : ∃ y : (Ty.tuple a.Γ).den0, RelD L (.tuple a.Γ) y va := by rw [← hΓ]; exact ⟨_, ha⟩
      obtain ⟨y, hy⟩ := ha'
      have hT := Ty.isData_of_comparable _ (hcf _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
      exact ⟨d, n, k, _, _, _, vi, va, hd, hk, rfl, rfl, ⟨_, relD_up _ hi _ _ hv⟩, ⟨_, relD_up _ hT _ _ hy⟩⟩
    | _ => exact hh.elim
  | query ev name c i o a =>
    cases x with
    | query =>
      obtain ⟨rfl, rfl, rfl, rfl, -, hΓ, vi, va, rfl, hv, ha⟩ := hh
      have hi := Ty.isData_of_comparable _ (hcf _ (List.mem_cons_self ..))
      have ha' : ∃ y : (Ty.tuple a.Γ).den0, RelD L (.tuple a.Γ) y va := by rw [← hΓ]; exact ⟨_, ha⟩
      obtain ⟨y, hy⟩ := ha'
      have hT := Ty.isData_of_comparable _ (hcf _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
      exact ⟨d, n, k, _, _, _, vi, va, hd, hk, rfl, rfl, ⟨_, relD_up _ hi _ _ hv⟩, ⟨_, relD_up _ hT _ _ hy⟩⟩
    | _ => exact hh.elim

/-- Two codes of own effects read alike exactly where they are one variant whose fields read alike. -/
theorem ownKey_codes {e : Ty} {d d' k k' : Nat} {key key' : OwnKey} {t1 t2 t1' t2' : Ty} {vi va vi' va' : Val}
    (hk : (L.ownsOf e)[k]? = some key) (hk' : (L.ownsOf e)[k']? = some key') (hf : key.fields = [t1, t2])
    (hf' : key'.fields = [t1', t2']) :
    sameOwn L e (.ctor d ((L.effectsOf e).length + k) [vi, va]) (.ctor d' ((L.effectsOf e).length + k') [vi', va']) =
      (decide (k = k') && sameData L t1 vi vi' && sameData L t2 va va') := by
  simp only [sameOwn, ownKey, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, hk, hk', Option.map_some, hf, hf', List.zipWith_cons_cons, List.zipWith_nil_right, Option.some.injEq, Prod.mk.injEq, Nat.add_left_cancel_iff, List.cons.injEq, and_true, sameData]
  by_cases hkk : k = k'
  · subst hkk
    rw [hk] at hk'
    cases hk'
    rw [hf] at hf'
    simp only [List.cons.injEq, and_true] at hf'
    obtain ⟨rfl, rfl⟩ := hf'
    simp [Bool.decide_and]
  · simp [hkk]

/-- `altsEqT` on two constructors of datatype `d` from `k` on: the same constructor with fields equal by its builders,
which are `EqsOk` where the variants' builders are. -/
theorem altsEqT_ctor {d : Nat} : (k : Nat) → (vs : List (List Ty)) → (fss : EqFnss L vs) → EqssOk M L vs fss →
    (a b : TTerm (.dt d)) → (i i' : Nat) → (va vb : List Val) → {ts : List Ty} → vs[i]? = some ts →
    a.denote M = .ctor d (k + i) va → b.denote M = .ctor d (k + i') vb →
    ∃ fs : EqFns L ts, EqsOk M L ts fs ∧ (altsEqT L d k vs fss a b).denote M =
      .bool (decide (i = i') && ((fieldsEqT L d (k + i) 0 ts fs a b).denote M).toBool)
  | _, [], _, _, _, _, _, _, _, _, _, hts, _, _ => by simp at hts
  | k, ts0 :: vs, (fs0, fss), ⟨hfs0, _⟩, a, b, 0, i', va, vb, _, hts, ha, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hts
    subst hts
    refine ⟨fs0, hfs0, ?_⟩
    have e := altsEqT_early (M := M) d (k + 1) vs fss a b (.inl ⟨k + 0, va, ha, by omega⟩)
    simp only [Nat.add_zero] at ha ⊢
    cases i' with
    | zero => simp [altsEqT, TTerm.denote, ha, hb, e, Val.toBool]
    | succ j => simp [altsEqT, TTerm.denote, ha, hb, e, Val.toBool]
  | k, ts0 :: vs, (fs0, fss), ⟨_, hfss⟩, a, b, i + 1, i', va, vb, _, hts, ha, hb => by
    simp only [List.getElem?_cons_succ] at hts
    cases i' with
    | zero =>
      have e := altsEqT_early (M := M) d (k + 1) vs fss a b (.inr ⟨k + 0, vb, hb, by omega⟩)
      obtain ⟨fs, hfs, -⟩ := altsEqT_ctor (k + 1) vs fss hfss a a i i va va hts (by rw [ha]; congr 1; omega)
        (by rw [ha]; congr 1; omega)
      refine ⟨fs, hfs, ?_⟩
      simp [altsEqT, TTerm.denote, ha, e, Val.toBool]
    | succ j =>
      obtain ⟨fs, hfs, ih⟩ := altsEqT_ctor (k + 1) vs fss hfss a b i j va vb hts (by rw [ha]; congr 1; omega)
        (by rw [hb]; congr 1; omega)
      refine ⟨fs, hfs, ?_⟩
      have hki : k + 1 + i = k + (i + 1) := by omega
      rw [hki] at ih
      simp [altsEqT, TTerm.denote, ha, ih, Val.toBool]

theorem eqable_of_eqables : {ts : List Ty} → Ty.eqables ts = true → ∀ t ∈ ts, t.eqable = true
  | [], _, _, h => by simp at h
  | t :: ts, h, t', ht => by
    simp only [Ty.eqables, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact eqable_of_eqables h.2 t' ht

theorem eqable_of_eqabless : {vs : List (List Ty)} → Ty.eqabless vs = true → ∀ ts ∈ vs, ∀ t ∈ ts, t.eqable = true
  | [], _, _, h, _, _ => by simp at h
  | ts :: vs, h, ts', hts, t, ht => by
    simp only [Ty.eqabless, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hts with rfl | hts
    · exact eqable_of_eqables h.1 t ht
    · exact eqable_of_eqabless h.2 ts' hts t ht

/-- The own kinds' fields of an own `==` builder are data. -/
theorem ownEqT_fields {e : Ty} {f : EqT (L.sort (.dsl .effect [e]))} (h : ownEqT L e = .ok f) :
    ∀ key ∈ L.ownsOf e, ∀ t ∈ key.fields, t.comparable = true := by
  unfold ownEqT at h
  obtain ⟨u, hu, -⟩ := bind_ok.1 h
  have hs := need_ok.1 hu
  split at hs
  · rename_i hall
    intro key hk t ht
    have := List.all_eq_true.1 hall t (List.mem_flatten.2 ⟨key.fields, List.mem_map_of_mem hk, ht⟩)
    simp only [Bool.and_eq_true] at this
    exact comparable_of_embeddable _ this.1
  · cases hs

/-- Gleam's `==` on own effects reads their codes as `sameOwn` does. -/
theorem itemsEq_own {e : Ty} {f : EqT (L.sort (.dsl .effect [e]))} (h : ownEqT L e = .ok f) {Z : List Val}
    (hZ : ∀ z ∈ Z, ∃ x : EffectV e, RelV L (.dsl .effect [e]) x z ∧ x.isRequest = false) :
    ItemsEq M f (sameOwn L e) Z := by
  have hc := ownEqT_fields h
  intro a c ha hc'
  obtain ⟨x, hx, hxo⟩ := hZ _ ha
  obtain ⟨y, hy, hyo⟩ := hZ _ hc'
  obtain ⟨d, n, k, key, t1, t2, vi, va, hd, hk, hf, hza, ⟨X1, hX1⟩, ⟨X2, hX2⟩⟩ := own_code hc hx hxo
  obtain ⟨d', n', k', key', t1', t2', vi', va', hd', hk', hf', hzc, ⟨Y1, hY1⟩, ⟨Y2, hY2⟩⟩ := own_code hc hy hyo
  rw [hd] at hd'
  cases hd'
  have hc1 := hc key (List.mem_of_getElem? hk) t1 (by simp [hf])
  have hc2 := hc key (List.mem_of_getElem? hk) t2 (by simp [hf])
  have same {Y1 : t1.den} {Y2 : t2.den} (hY1 : RelV L t1 Y1 vi') (hY2 : RelV L t2 Y2 va') :
      sameData L t1 vi vi' = Ty.deq t1 X1 Y1 ∧ sameData L t2 va va' = Ty.deq t2 X2 Y2 :=
    ⟨sameData_eq hc1 hX1 hY1, sameData_eq hc2 hX2 hY2⟩
  unfold ownEqT at h
  obtain ⟨u, -, h⟩ := bind_ok.1 h
  split at h
  · rename_i heq
    cases pure_ok.1 h
    have he1 := eqable_of_eqabless heq key.fields (List.mem_map_of_mem (List.mem_of_getElem? hk)) t1 (by simp [hf])
    have he2 := eqable_of_eqabless heq key.fields (List.mem_map_of_mem (List.mem_of_getElem? hk)) t2 (by simp [hf])
    simp only [TTerm.denote]
    rw [hza, hzc, ownKey_codes hk hk' hf hf']
    show Val.bool (Val.beq _ _) = _
    by_cases hkk : k = k'
    · subst hkk
      rw [hk] at hk'
      cases hk'
      rw [hf] at hf'
      simp only [List.cons.injEq, and_true] at hf'
      obtain ⟨rfl, rfl⟩ := hf'
      obtain ⟨s1, s2⟩ := same hY1 hY2
      simp only [Val.beq, Val.beqs, beq_self_eq_true, Bool.true_and, decide_true, s1, s2, relV_beq t1 he1 X1 Y1 _ _ hX1 hY1, relV_beq t2 he2 X2 Y2 _ _ hX2 hY2, Bool.and_true]
    · have hne : ((L.effectsOf e).length + k == (L.effectsOf e).length + k') = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Nat.add_left_cancel_iff]; exact hkk
      simp [Val.beq, hne, hkk]
  · obtain ⟨⟨d0, n0, hfind⟩, -, h⟩ := bind_ok.1 h
    obtain ⟨fs, hfs, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    obtain rfl : d = d0 := by
      rw [hd] at hfind
      cases hfind
      rfl
    have hget : ((L.ownsOf e).map (·.fields))[k]? = some [t1, t2] := by simp [hk, hf]
    obtain ⟨fsk, heqs, hval⟩ := altsEqT_ctor (M := M) (L.effectsOf e).length _ fs (eqFnss_ok _ hfs) (Found.view ⟨d, n0, hfind⟩ a).share
      (Found.view ⟨d, n0, hfind⟩ c).share k k' [vi, va] [vi', va'] hget
      (by simp [Found.view, hza]) (by simp [Found.view, hzc])
    obtain ⟨f1, f2, ⟨⟩⟩ := fsk
    obtain ⟨hf1, hf2, -⟩ := heqs
    rw [hval]
    rw [hza, hzc, ownKey_codes hk hk' hf hf']
    by_cases hkk : k = k'
    · subst hkk
      rw [hk] at hk'
      cases hk'
      rw [hf] at hf'
      simp only [List.cons.injEq, and_true] at hf'
      obtain ⟨rfl, rfl⟩ := hf'
      obtain ⟨s1, s2⟩ := same hY1 hY2
      have sel {z : TTerm (.dt d)} {u w : Val} (hz : z.denote M = .ctor d ((L.effectsOf e).length + k) [u, w]) :
          (TTerm.sel (s := L.sort t1) d ((L.effectsOf e).length + k) 0 z.share).denote M = u ∧
            (TTerm.sel (s := L.sort t2) d ((L.effectsOf e).length + k) 1 z.share).denote M = w := by
        simp [TTerm.denote, hz]
      obtain ⟨a1, a2⟩ := sel (z := (Found.view ⟨d, n0, hfind⟩ a)) (by simpa using hza)
      obtain ⟨c1, c2⟩ := sel (z := (Found.view ⟨d, n0, hfind⟩ c)) (by simpa using hzc)
      have e1 := hf1 X1 Y1 _ _ (a1 ▸ hX1) (c1 ▸ hY1)
      have e2 := hf2 X2 Y2 _ _ (a2 ▸ hX2) (c2 ▸ hY2)
      simp only [fieldsEqT, TTerm.denote, e1, e2, s1, s2, Val.toBool, decide_true, Bool.true_and, Bool.and_true]
    · simp [hkk]

theorem own_entries {e : Ty} {zs : List (EffectV e × Nat)} {sv sv' : List (Bool × List Val)}
    (hh : Holds2 (EOwn L e) zs sv) (h2 : Forall2 (fun vs vs' => ∃ a b, vs = [a, b] ∧ vs' = [b]) (occupied sv) (occupied sv')) :
    ∃ cs, Forall2 (fun z c => RelV L (.dsl .effect [e]) z.1 c) zs cs ∧ Holds2 (fun z vs => vs = [z]) cs sv' :=
  forall2_ones (forall2_imp (fun _ _ ⟨vs, ⟨zx, e1, hzx⟩, ⟨a, b, e2, e3⟩⟩ => by
    rw [e1, List.cons.injEq, List.cons.injEq] at e2
    obtain ⟨-, rfl, -⟩ := e2
    exact ⟨_, e3, hzx⟩) (forall2_comp hh h2))

/-- Two own commands or queries of the unique sites `P` whose codes read alike relate with every id renamed to
itself. -/
theorem eff_key {P : List AnySite} (hP : SitesUnique P) {e : Ty}
    (hc : ∀ key ∈ L.ownsOf e, ∀ t ∈ key.fields, t.comparable = true) {x y : EffectV e} {za zc : Val}
    (hx : RelV L (.dsl .effect [e]) x za) (hy : RelV L (.dsl .effect [e]) y zc) (he : ownKey L e za = ownKey L e zc)
    (hrx : x.Reach P) (hry : y.Reach P) (hown : x.isRequest = false) : EffectV.Rel ValRen.refl x y := by
  obtain _ | x := x
  · simp [EffectV.isRequest] at hown
  obtain ⟨d, n, hd, k, key, vals, hk, rfl, hh⟩ := (hx : EffRel L (EffectV.own x) za)
  obtain ⟨d', n', hd', hy⟩ := (hy : EffRel L y zc)
  rw [hd] at hd'
  cases hd'
  have hka : ownKey L e (.ctor d ((L.effectsOf e).length + k) vals) =
      some ((L.effectsOf e).length + k, List.zipWith (dataKey L) key.fields vals) := by simp [ownKey, hk]
  obtain _ | y := y
  · obtain ⟨k', key', vals', hk', rfl, -⟩ := hy
    have hlt := (List.getElem?_eq_some_iff.1 hk').1
    have hn : ownKey L e (.ctor d k' vals') = none := by simp [ownKey]; omega
    rw [hka, hn] at he
    cases he
  obtain ⟨k', key', vals', hk', rfl, hh'⟩ := hy
  have hkc : ownKey L e (.ctor d ((L.effectsOf e).length + k') vals') =
      some ((L.effectsOf e).length + k', List.zipWith (dataKey L) key'.fields vals') := by simp [ownKey, hk']
  rw [hka, hkc] at he
  simp only [Option.some.injEq, Prod.mk.injEq, Nat.add_left_cancel_iff] at he
  obtain ⟨rfl, hz⟩ := he
  rw [hk] at hk'
  cases hk'
  refine .own ?_
  have hcf := hc key (List.mem_of_getElem? hk)
  cases key with
  | command ev name c i j a =>
    cases x with
    | command =>
      cases y with
      | command =>
        obtain ⟨rfl, rfl, rfl, rfl, hs, hΓ, vi, va, rfl, hv, ha⟩ := hh
        obtain ⟨h1, h2, h3, h4, hs', -, vi', va', rfl, hv', ha'⟩ := hh'
        subst h1 h2 h3 h4
        simp only [OwnKey.fields, List.zipWith_cons_cons, List.zipWith_nil_right, List.cons.injEq, and_true] at hz
        exact .command _ _ _ _ (relD_of_key (hcf _ (List.mem_cons_self ..)) hv hv' hz.1)
          (fun_key hP hrx.1 hry.1 (hs.trans hs'.symm)
            (by rw [hΓ]; exact hcf _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ha ha'
            (by rw [hΓ]; exact hz.2))
      | _ => exact hh'.elim
    | _ => exact hh.elim
  | query ev name c i o a =>
    cases x with
    | query =>
      cases y with
      | query =>
        obtain ⟨rfl, rfl, rfl, rfl, hs, hΓ, vi, va, rfl, hv, ha⟩ := hh
        obtain ⟨h1, h2, h3, h4, hs', -, vi', va', rfl, hv', ha'⟩ := hh'
        subst h1 h2 h3 h4
        simp only [OwnKey.fields, List.zipWith_cons_cons, List.zipWith_nil_right, List.cons.injEq, and_true] at hz
        exact .query _ _ _ _ (relD_of_key (hcf _ (List.mem_cons_self ..)) hv hv' hz.1)
          (fun_key hP hrx.1 hry.1 (hs.trans hs'.symm)
            (by rw [hΓ]; exact hcf _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ha ha'
            (by rw [hΓ]; exact hz.2))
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
    {A C : List (PendingSlot L shs)} {effsA effsC : List (Requester × EffectV e)} {nA nC : Nat}
    (hA : NewsRel M L shs ds A effsA nA) (hC : NewsRel M L shs ds C effsC nC) :
    ∀ z ∈ codesOf M (shareSlots (seconds (A.map PendingSlot.slot)) ++ shareSlots (seconds (C.map PendingSlot.slot))),
      ∃ X, RelV L (pendingEntry shs) X z := by
  have one {A : List (PendingSlot L shs)} {effs : List (Requester × EffectV e)} {n : Nat} (h : NewsRel M L shs ds A effs n) :
      ∀ z ∈ codesOf M (shareSlots (seconds (A.map PendingSlot.slot))), ∃ X, RelV L (pendingEntry shs) X z := by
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
theorem events_codes {v : ServiceV} {S S' : List (Slot [L.sort v.event])} {evs evs' : List v.event.den0} (h : EventsRel M L S evs)
    (h' : EventsRel M L S' evs') : ∀ z ∈ codesOf M (shareSlots S ++ shareSlots S'), ∃ X, RelV L v.event X z := by
  have one {S : List (Slot [L.sort v.event])} {evs : List v.event.den0} (h : EventsRel M L S evs) :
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
    {ds : List (String × ExternalDeclaredV)} {A C : List (PendingSlot L shs)}
    {effsA effsC : List (Requester × EffectV e)} {nA nC : Nat} (hA : NewsRel M L shs ds A effsA nA)
    (hC : NewsRel M L shs ds C effsC nC)
    (h : ∀ y ∈ codesOf M (shareSlots (seconds (A.map PendingSlot.slot))) ++ codesOf M (shareSlots (seconds (C.map PendingSlot.slot))),
      countBy (sameData L (pendingEntry shs)) y (codesOf M (shareSlots (seconds (A.map PendingSlot.slot)))) =
        countBy (sameData L (pendingEntry shs)) y (codesOf M (shareSlots (seconds (C.map PendingSlot.slot))))) :
    ∃ psA psC, Forall2 (Step.Writes ds) (effsA.zipIdx nA) psA ∧ Forall2 (Step.Writes ds) (effsC.zipIdx nC) psC ∧
      Multi (PendingAlike ValRen.refl) psA psC := by
  obtain ⟨svA, zsA, hSA, -, hhA, xsA, hpA, hqA⟩ := hA
  obtain ⟨svC, zsC, hSC, -, hhC, xsC, hpC, hqC⟩ := hC
  have entries := @news_entries L e shs
  obtain ⟨svA', hSA', h2A⟩ := seconds_den hSA
  obtain ⟨svC', hSC', h2C⟩ := seconds_den hSC
  obtain ⟨esA, hzA, heA⟩ := entries hhA h2A
  obtain ⟨esC, hzC, heC⟩ := entries hhC h2C
  rw [codesOf_eq (slotsDen_share hSA') heA, codesOf_eq (slotsDen_share hSC') heC] at h
  have hz : Multi (fun zA zC => Ty.relV ValRen.refl (pendingEntry shs) zA.2 zC.2) zsA zsC :=
    multi_of_codes (r := fun zA zC => Ty.relV ValRen.refl (pendingEntry shs) zA.2 zC.2)
      (fun _ _ _ ⟨_, h1, e1⟩ ⟨_, h2, e2⟩ => relV_of_key hc h1 h2 (e1.trans e2.symm))
      (forall2_keys (dataKey L (pendingEntry shs)) hzA) (perm_keys (dataKey L (pendingEntry shs)) h)
      (forall2_keys (dataKey L (pendingEntry shs)) hzC)
  let pend (y : (Ty.dsl .fresh []).den × (pendingEntry shs).den) : Step.Pending e := pendingOf shs y.1 y.2
  obtain ⟨psA, hpsA, hwA⟩ := forall2_perm_left hpA (forall2_map_right pend (fun _ _ h => h.2) hqA)
  obtain ⟨psC, hpsC, hwC⟩ := forall2_perm_left hpC (forall2_map_right pend (fun _ _ h => h.2) hqC)
  exact ⟨psA, psC, hwA, hwC, ((hz.map (f := pend) (g := pend) fun _ _ h => pendingOf_alike shs _ _ h).perm_left
    hpsA).perm_right hpsC⟩

/-- Own slots whose occupied items occur alike, by `==`, read without their places in the queue, hold own commands
and queries of the unique sites `P` that relate as multisets with every id renamed to itself. -/
theorem ownsE_multi {P : List AnySite} (hP : SitesUnique P) {e : Ty}
    (hc : ∀ key ∈ L.ownsOf e, ∀ t ∈ key.fields, t.comparable = true) {A C : List (OwnSlot L e)} {osA osC : List (EffectV e)}
    {qA qC : Nat} (hA : OwnAt M L A (osA.zipIdx qA)) (hC : OwnAt M L C (osC.zipIdx qC))
    (h : ∀ y ∈ codesOf M (shareSlots (seconds (A.map OwnSlot.slot))) ++ codesOf M (shareSlots (seconds (C.map OwnSlot.slot))),
      countBy (sameOwn L e) y (codesOf M (shareSlots (seconds (A.map OwnSlot.slot)))) =
        countBy (sameOwn L e) y (codesOf M (shareSlots (seconds (C.map OwnSlot.slot)))))
    (hrA : ∀ x ∈ osA, x.isRequest = false ∧ x.Reach P) (hrC : ∀ x ∈ osC, x.Reach P) :
    Multi (EffectV.Rel ValRen.refl) osA osC := by
  obtain ⟨svA, zsA, hSA, -, hhA, hpA⟩ := hA
  obtain ⟨svC, zsC, hSC, -, hhC, hpC⟩ := hC
  obtain ⟨svA', hSA', h2A⟩ := seconds_den hSA
  obtain ⟨svC', hSC', h2C⟩ := seconds_den hSC
  obtain ⟨csA, hzA, hcA⟩ := own_entries hhA h2A
  obtain ⟨csC, hzC, hcC⟩ := own_entries hhC h2C
  rw [codesOf_eq (slotsDen_share hSA') hcA, codesOf_eq (slotsDen_share hSC') hcC] at h
  have hz : Multi (fun zA zC => ∃ za zc, RelV L (.dsl .effect [e]) zA.1 za ∧ RelV L (.dsl .effect [e]) zC.1 zc ∧
      ownKey L e za = ownKey L e zc) zsA zsC :=
    multi_of_codes (fun _ _ _ ⟨_, h1, e1⟩ ⟨_, h2, e2⟩ => ⟨_, _, h1, h2, e1.trans e2.symm⟩)
      (forall2_keys (ownKey L e) hzA) (perm_keys (ownKey L e) h) (forall2_keys (ownKey L e) hzC)
  have hmem {os : List (EffectV e)} {q : Nat} {zs : List (EffectV e × Nat)} (hp : zs.Perm (os.zipIdx q)) :
      ∀ z ∈ zs, z.1 ∈ os := fun z hz => by
    have := List.mem_map_of_mem (f := Prod.fst) (hp.mem_iff.1 hz)
    rwa [List.zipIdx_map_fst] at this
  have hm := hz.imp_mem (r' := fun zA zC => EffectV.Rel ValRen.refl zA.1 zC.1)
    fun zA hzA zC hzC ⟨_, _, h1, h2, he⟩ =>
      eff_key hP hc h1 h2 he (hrA _ (hmem hpA zA hzA)).2 (hrC _ (hmem hpC zC hzC)) (hrA _ (hmem hpA zA hzA)).1
  have hfst {os : List (EffectV e)} {q : Nat} {zs : List (EffectV e × Nat)} (hp : zs.Perm (os.zipIdx q)) :
      (zs.map Prod.fst).Perm os := by
    have := hp.map Prod.fst
    rwa [List.zipIdx_map_fst] at this
  exact ((hm.map (f := Prod.fst) (g := Prod.fst) fun _ _ h => h).perm_left (hfst hpA)).perm_right (hfst hpC)

theorem owns_multi {P : List AnySite} (hP : SitesUnique P) {e : Ty}
    (hc : ∀ key ∈ L.ownsOf e, ∀ t ∈ key.fields, t.comparable = true) {A C : List (OwnSlot L e)} {osA osC : List (OwnEffectV e)}
    {qA qC : Nat} (hA : OwnRel M L A osA qA) (hC : OwnRel M L C osC qC)
    (h : ∀ y ∈ codesOf M (shareSlots (seconds (A.map OwnSlot.slot))) ++ codesOf M (shareSlots (seconds (C.map OwnSlot.slot))),
      countBy (sameOwn L e) y (codesOf M (shareSlots (seconds (A.map OwnSlot.slot)))) =
        countBy (sameOwn L e) y (codesOf M (shareSlots (seconds (C.map OwnSlot.slot)))))
    (hrA : ∀ x ∈ osA, x.Reach P) (hrC : ∀ x ∈ osC, x.Reach P) :
    Multi (OwnEffectV.Rel ValRen.refl) osA osC :=
  Multi.of_map (r' := EffectV.Rel ValRen.refl) (f := EffectV.own) (g := EffectV.own)
    (fun _ _ h => OwnEffectV.rel_iff.2 h) (ownsE_multi hP hc hA hC h
    (fun x hx => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      exact ⟨by cases o <;> rfl, hrA o ho⟩)
    (fun x hx => by obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx; exact hrC o ho))

/-- The own effects two runs queue, read without their places in the queue, are codes of own effects. -/
theorem owns_codes {e : Ty} {A C : List (OwnSlot L e)} {osA osC : List (OwnEffectV e)} {qA qC : Nat}
    (hA : OwnRel M L A osA qA) (hC : OwnRel M L C osC qC) :
    ∀ z ∈ codesOf M (shareSlots (seconds (A.map OwnSlot.slot)) ++ shareSlots (seconds (C.map OwnSlot.slot))),
      ∃ x : EffectV e, RelV L (.dsl .effect [e]) x z ∧ x.isRequest = false := by
  have one {A : List (OwnSlot L e)} {os : List (OwnEffectV e)} {q : Nat} (h : OwnRel M L A os q) :
      ∀ z ∈ codesOf M (shareSlots (seconds (A.map OwnSlot.slot))),
        ∃ x : EffectV e, RelV L (.dsl .effect [e]) x z ∧ x.isRequest = false := by
    obtain ⟨sv, zs, hS, -, hh, hp⟩ := h
    obtain ⟨sv', hS', h2⟩ := seconds_den hS
    obtain ⟨cs, hz, hc⟩ := own_entries hh h2
    rw [codesOf_eq (slotsDen_share hS') hc]
    intro z hzm
    obtain ⟨y, hy, hyz⟩ := forall2_mem_right hz z hzm
    have := List.mem_map_of_mem (f := Prod.fst) (hp.mem_iff.1 hy)
    rw [List.zipIdx_map_fst] at this
    obtain ⟨o, -, ho⟩ := List.mem_map.1 this
    exact ⟨y.1, hyz, by rw [← ho]; cases o <;> rfl⟩
  intro z hz
  rw [codesOf_append] at hz
  rcases List.mem_append.1 hz with hz | hz
  · exact one hA z hz
  · exact one hC z hz

end

end Tazuna.Smt
