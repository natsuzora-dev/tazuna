import Tazuna.Smt.Slots

namespace Tazuna.Smt

open Tazuna.Ir (Forall2 forall2_append)

/-! A handler's body is a term the encoder built: its branches (`ite`) and constructors are in the open. Called at
arguments with those parts built at the call (`Term.openCall`), the result shows which constructor each branch
builds, and a field read of it needs no solver: GHC's case-of-known-constructor and its constructed-product-result
split. A read across branches keeps one value per branch, each under its branch's condition, and drops a branch that
builds another constructor: Rosette's symbolic unions. So each event slot of a step holds the constructor its handler
builds, and a slot whose flag is the literal `false` holds none. -/

namespace Term

/-- Whether the term is the literal `false`. -/
def isFalseLit : Term .bool → Bool
  | .bool false => true
  | _ => false

theorem denote_of_isFalseLit {M : SolverModel} : {g : Term .bool} → g.isFalseLit = true → g.denote M = .bool false
  | .bool false, _ => rfl

/-- Whether the term builds its value in the open: a branch or a constructor. -/
def isOpen {s : SmtSort} : Term s → Bool
  | .ite .. | .ctor .. => true
  | _ => false

/-- The field `j` of a constructor's arguments, where it has the sort `s`. -/
def fieldAt? {s : SmtSort} : List (Σ s, Term s) → Nat → Option (Term s)
  | [], _ => none
  | ⟨s', x⟩ :: _, 0 => if h : s' = s then some (h ▸ x) else none
  | _ :: fs, j + 1 => fieldAt? fs j

theorem fieldAt?_denote (M : SolverModel) {s : SmtSort} : (fs : List (Σ s, Term s)) → (j : Nat) → {x : Term s} →
    fieldAt? fs j = some x → (Term.denotes M fs)[j]? = some (x.denote M)
  | [], _, _, h => nomatch h
  | ⟨s', y⟩ :: _, 0, x, h => by
    simp only [fieldAt?] at h
    split at h
    · rename_i hs; subst hs; cases h; rfl
    · cases h
  | _ :: fs, j + 1, _, h => by
    simp only [fieldAt?] at h
    simpa [Term.denotes] using fieldAt?_denote M fs j h

/-- `t` read at the arguments `as`, which a constant needs no call for. -/
def leafCall {s : SmtSort} (t : Term s) (as : List (Σ s, Term s)) : Term s :=
  match t with
  | .bool b => .bool b
  | .int n => .int n
  | .str x => .str x
  | t => .call t as

@[simp] theorem denote_leafCall (M : SolverModel) {s : SmtSort} (t : Term s) (as : List (Σ s, Term s)) :
    (leafCall t as).denote M = t.denote (M.at (Term.denotes M as)) := by
  unfold leafCall; split <;> rfl

/-- The parameter `i` read at the arguments `as`: the argument itself where it has the parameter's sort. -/
def paramAt {s : SmtSort} (as : List (Σ s, Term s)) (i : Nat) : Term s :=
  match fieldAt? as i with
  | some x => x
  | none => .call (.param i) as

mutual
/-- `t` read at the arguments `as` with its branches and constructors built here, under the budget `n` of parts
opened: a parameter is its argument, and each other part, or every part past the budget, is called at `as`. -/
def openCall {s : SmtSort} : Term s → List (Σ s, Term s) → Nat → Term s × Nat
  | t, as, 0 => (leafCall t as, 0)
  | .shared _ t, as, n + 1 => openCall t as n
  | .ite c a b, as, n + 1 =>
    let (a', n) := openCall a as n
    let (b', n) := openCall b as n
    (.ite (leafCall c as) a' b', n)
  | .ctor d k fs, as, n + 1 => let (fs', n) := openCalls fs as n; (.ctor d k fs', n)
  | .param i, as, n + 1 => (paramAt as i, n)
  | t, as, n + 1 => (leafCall t as, n)
def openCalls : List (Σ s, Term s) → List (Σ s, Term s) → Nat → List (Σ s, Term s) × Nat
  | [], _, n => ([], n)
  | ⟨_, t⟩ :: ts, as, n => let (t', n) := openCall t as n; let (ts', n) := openCalls ts as n; (⟨_, t'⟩ :: ts', n)
end

theorem denote_paramAt (M : SolverModel) {s : SmtSort} (as : List (Σ s, Term s)) (i : Nat) :
    (paramAt (s := s) as i).denote M = (Term.param (s := s) i).denote (M.at (Term.denotes M as)) := by
  unfold paramAt
  split
  · rename_i x h
    have e := fieldAt?_denote M as i h
    simp only [Term.denote, SolverModel.at, List.getD_eq_getElem?_getD, e, Option.getD_some]
  · rfl

mutual
theorem openCall_denote (M : SolverModel) {s : SmtSort} : (t : Term s) → (as : List (Σ s, Term s)) → (n : Nat) →
    (openCall t as n).1.denote M = t.denote (M.at (Term.denotes M as))
  | t, as, 0 => by simp [openCall]
  | .shared _ t, as, n + 1 => by simp only [openCall, Term.denote]; exact openCall_denote M t as n
  | .ite c a b, as, n + 1 => by
    simp only [openCall, Term.denote, denote_leafCall, openCall_denote M a as n, openCall_denote M b as]
  | .ctor d k fs, as, n + 1 => by
    simp only [openCall, Term.denote, openCalls_denotes M fs as n]
  | .param i, as, n + 1 => denote_paramAt M as i
  | .var _, _, _ + 1 | .int _, _, _ + 1 | .str _, _, _ + 1 | .bool _, _, _ + 1 | .not _, _, _ + 1
  | .and .., _, _ + 1 | .or .., _, _ + 1 | .eq .., _, _ + 1 | .lt .., _, _ + 1 | .le .., _, _ + 1
  | .add .., _, _ + 1 | .sub .., _, _ + 1 | .mul .., _, _ + 1 | .div .., _, _ + 1 | .mod .., _, _ + 1
  | .len _, _, _ + 1 | .cat .., _, _ + 1 | .slt .., _, _ + 1 | .is .., _, _ + 1 | .sel .., _, _ + 1
  | .app .., _, _ + 1 | .call .., _, _ + 1 => by simp [openCall]
theorem openCalls_denotes (M : SolverModel) : (ts : List (Σ s, Term s)) → (as : List (Σ s, Term s)) → (n : Nat) →
    Term.denotes M (openCalls ts as n).1 = Term.denotes (M.at (Term.denotes M as)) ts
  | [], _, _ => rfl
  | ⟨_, t⟩ :: ts, as, n => by
    simp only [openCalls, Term.denotes, openCall_denote M t as n, openCalls_denotes M ts as]
end

/-- A branch on `c` between two flags: the literal `false` where both are. -/
def iteG (c a b : Term .bool) : Term .bool :=
  if a.isFalseLit && b.isFalseLit then .bool false else .ite c a b

/-- A branch on `c` between `x` and `y`, read only where the branch's flag (`a` under `c`, `b` otherwise) holds: the
other value where one flag is the literal `false`. -/
def pick {s : SmtSort} (c a b : Term .bool) (x y : Term s) : Term s :=
  if b.isFalseLit then x else if a.isFalseLit then y else .ite c x y

/-- Both flags, `false` where either is the literal `false`. -/
def andF (a b : Term .bool) : Term .bool :=
  if a.isFalseLit || b.isFalseLit then .bool false else .and a b

/-- The field `j` of constructor `k` of `t`, read through the branches and constructors `t` builds: its selector's
value. -/
def selK {s : SmtSort} (d k j : Nat) : Term (.dt d) → Term s
  | .ite c a b => .ite c (selK d k j a) (selK d k j b)
  | .ctor _ k' fs =>
    match k' == k, fieldAt? fs j with
    | true, some x => x
    | _, _ => .sel d k j (.ctor d k' fs)
  | .shared h t => if t.isOpen then selK d k j t else .sel d k j (.shared h t)
  | t => .sel d k j t

/-- Whether `t` is built by constructor `k`, and its field `j` where it is: the tester's value, and the selector's
where the tester holds. -/
def caseK {s : SmtSort} (d k j : Nat) : Term (.dt d) → Term .bool × Term s
  | .ite c a b =>
    let (ga, xa) := caseK d k j a
    let (gb, xb) := caseK d k j b
    (iteG c ga gb, pick c ga gb xa xb)
  | .ctor _ k' fs =>
    if k' = k then
      match fieldAt? fs j with
      | some x => (.bool true, x)
      | none => (.is d k (.ctor d k' fs), .sel d k j (.ctor d k' fs))
    else (.bool false, .sel d k j (.ctor d k' fs))
  | .shared h t => if t.isOpen then caseK d k j t else (.is d k (.shared h t), .sel d k j (.shared h t))
  | t => (.is d k t, .sel d k j t)

/-- A constructor's arguments as slot items of the sorts `ss`. -/
def itemsOf? : (ss : List SmtSort) → List (Σ s, Term s) → Option (SlotItems ss)
  | [], [] => some ()
  | s :: ss, ⟨s', x⟩ :: xs => if h : s' = s then (itemsOf? ss xs).map fun ys => (h ▸ x, ys) else none
  | _, _ => none

theorem itemsOf?_denotes (M : SolverModel) : (ss : List SmtSort) → (xs : List (Σ s, Term s)) → {ys : SlotItems ss} →
    itemsOf? ss xs = some ys → SlotItems.denotes M ys = Term.denotes M xs ∧ xs.length = ss.length
  | [], [], _, h => by cases h; exact ⟨rfl, rfl⟩
  | s :: ss, ⟨s', x⟩ :: xs, ys, h => by
    simp only [itemsOf?] at h
    split at h
    · rename_i hs; subst hs
      obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      have ih := itemsOf?_denotes M ss xs hz
      exact ⟨by simp [SlotItems.denotes, Term.denotes, ih.1], by simp [ih.2]⟩
    · cases h
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [itemsOf?] at h

/-- A slot's flag and items as a constructor's arguments. -/
def flagItems? (ss : List SmtSort) : List (Σ s, Term s) → Option (Term .bool × SlotItems ss)
  | ⟨s, f⟩ :: xs => if h : s = .bool then (itemsOf? ss xs).map fun ys => (h ▸ f, ys) else none
  | [] => none

/-- A slot's flag and its items through the branches and constructors `t` builds: the flag's value, and the items'
where the flag holds. -/
def slotK (dt : Nat) (ss : List SmtSort) : Term (.dt dt) → Slot ss
  | .ite c a b =>
    let (fa, xa) := slotK dt ss a
    let (fb, xb) := slotK dt ss b
    (iteG c fa fb, if fb.isFalseLit then xa else if fa.isFalseLit then xb else SlotItems.ite c xa xb)
  | .ctor _ k fs =>
    match k == 0, flagItems? ss fs with
    | true, some r => r
    | _, _ => (.sel dt 0 0 (.ctor dt k fs), SlotItems.sels dt 0 (.ctor dt k fs) ss 1)
  | .shared h t =>
    if t.isOpen then slotK dt ss t else (.sel dt 0 0 (.shared h t), SlotItems.sels dt 0 (.shared h t) ss 1)
  | t => (.sel dt 0 0 t, SlotItems.sels dt 0 t ss 1)

end Term

/-- The slots whose flag is not the literal `false`. -/
def liveSlots {ss : List SmtSort} (S : List (Slot ss)) : List (Slot ss) := S.filter fun sl => !sl.1.isFalseLit

/-- The `n` slots of the collection `lst` (datatype `d`, slots of datatype `dt`) read through the constructors it
builds, the ones whose flag is the literal `false` left out. -/
def knownSlots (d dt n : Nat) (ss : List SmtSort) (lst : Term (.dt d)) : List (Slot ss) :=
  liveSlots ((List.range n).map fun i => let (f, xs) := Term.slotK dt ss (Term.selK d 0 i lst); (Term.share f, xs))

/-- The `n` slots of the collection (datatype `dl`, slots of datatype `dt`) that constructor 0 of `r` (datatype `d`)
holds first, each flag also requiring that constructor, read as `knownSlots` reads. -/
def knownOkSlots (d dl dt n : Nat) (ss : List SmtSort) (r : Term (.dt d)) : List (Slot ss) :=
  let (g, lst) := Term.caseK (s := .dt dl) d 0 0 r
  liveSlots ((List.range n).map fun i =>
    let (f, xs) := Term.slotK dt ss (Term.selK dl 0 i lst)
    (Term.share (Term.andF g f), xs))

/-- `S'` keeps the slots of `S` whose flag can hold, each with its flag's value and, where the flag holds, its items'
values. -/
inductive SlotsAgree {ss : List SmtSort} (M : SolverModel) : List (Slot ss) → List (Slot ss) → Prop
  | nil : SlotsAgree M [] []
  | keep {f f' : Term .bool} {xs xs' : SlotItems ss} {S S' : List (Slot ss)} : f'.denote M = f.denote M →
    (f.denote M = .bool true → SlotItems.denotes M xs' = SlotItems.denotes M xs) → SlotsAgree M S S' →
    SlotsAgree M ((f, xs) :: S) ((f', xs') :: S')
  | drop {f : Term .bool} {xs : SlotItems ss} {S S' : List (Slot ss)} : f.denote M = .bool false → SlotsAgree M S S' →
    SlotsAgree M ((f, xs) :: S) S'

section
variable {M : SolverModel} {ss : List SmtSort}

/-- Slots agree one by one: the flags' values are equal, and the items' where the flag holds. -/
def SlotAgree (M : SolverModel) (a b : Slot ss) : Prop :=
  b.1.denote M = a.1.denote M ∧ (a.1.denote M = .bool true → SlotItems.denotes M b.2 = SlotItems.denotes M a.2)

theorem slotsAgree_live : {S S' : List (Slot ss)} → Forall2 (SlotAgree M) S S' → SlotsAgree M S (liveSlots S')
  | [], [], _ => .nil
  | (f, xs) :: S, (f', xs') :: S', ⟨⟨hf, hx⟩, h⟩ => by
    unfold liveSlots
    rw [List.filter_cons]
    by_cases hl : f'.isFalseLit = true
    · simp only [hl, Bool.not_true, Bool.false_eq_true, ite_false]
      exact .drop (hf ▸ Term.denote_of_isFalseLit hl) (slotsAgree_live h)
    · simp only [hl, Bool.not_false, ite_true]
      exact .keep hf hx (slotsAgree_live h)
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem SlotsAgree.den : {S S' : List (Slot ss)} → SlotsAgree M S S' → {sv : List (Bool × List Val)} → SlotsDen M S sv →
    ∃ sv', SlotsDen M S' sv' ∧ occupied sv' = occupied sv
  | [], [], .nil, [], _ => ⟨[], trivial, rfl⟩
  | (f, _) :: _, (_, xs') :: _, .keep hf hx h, (b, vs) :: sv, ⟨hb, hv, hS⟩ => by
    obtain ⟨sv', h1, h2⟩ := SlotsAgree.den h hS
    refine ⟨(b, SlotItems.denotes M xs') :: sv', ⟨hf.trans hb, rfl, h1⟩, ?_⟩
    cases b
    · simpa [occupied] using h2
    · simp only [occupied, List.filterMap_cons, ite_true, hx hb, hv] at h2 ⊢
      rw [h2]
  | (f, _) :: _, _, .drop hf h, (b, _) :: sv, ⟨hb, _, hS⟩ => by
    obtain ⟨sv', h1, h2⟩ := SlotsAgree.den h hS
    have : b = false := by have := hb.symm.trans hf; cases this; rfl
    subst this
    exact ⟨sv', h1, by simpa [occupied] using h2⟩
  | [], _, _, _ :: _, h | _ :: _, _, _, [], h => h.elim

theorem SlotsAgree.holds2 {α : Type} {E : α → List Val → Prop} {ys : List α} {S S' : List (Slot ss)}
    (h : SlotsAgree M S S') (he : ∃ sv, SlotsDen M S sv ∧ Holds2 E ys sv) : ∃ sv, SlotsDen M S' sv ∧ Holds2 E ys sv := by
  obtain ⟨sv, hS, hh⟩ := he
  obtain ⟨sv', hS', ho⟩ := h.den hS
  exact ⟨sv', hS', by unfold Holds2 at hh ⊢; rw [ho]; exact hh⟩

end

namespace Term
variable {M : SolverModel}

theorem denote_iteG (c a b : Term .bool) :
    (iteG c a b).denote M = if (c.denote M).toBool then a.denote M else b.denote M := by
  unfold iteG
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    simp [Term.denote, denote_of_isFalseLit h.1, denote_of_isFalseLit h.2]
  · rfl

theorem sel_ite {s : SmtSort} {d k j : Nat} (c : Term .bool) (a b : Term (.dt d)) :
    (Term.sel (s := s) d k j (.ite c a b)).denote M =
      if (c.denote M).toBool then (Term.sel (s := s) d k j a).denote M else (Term.sel (s := s) d k j b).denote M := by
  simp only [Term.denote]; split <;> rfl

theorem sel_ctor_field {s : SmtSort} {d k j : Nat} (fs : List (Σ s, Term s)) {x : Term s} (h : fieldAt? fs j = some x) :
    (Term.sel (s := s) d k j (.ctor d k fs)).denote M = x.denote M := by
  have e := fieldAt?_denote M fs j h
  obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.1 e
  simp only [Term.denote]
  rw [SolverModel.sel_self M hl, hx]

theorem selK_denote {s : SmtSort} (d k j : Nat) : (t : Term (.dt d)) →
    (selK (s := s) d k j t).denote M = (Term.sel (s := s) d k j t).denote M
  | .ite c a b => by
    rw [sel_ite]; simp only [selK, Term.denote, selK_denote d k j a, selK_denote d k j b]
  | .ctor _ k' fs => by
    simp only [selK]
    split
    · rename_i x hk hx
      obtain rfl : k' = k := by simpa using hk
      exact (sel_ctor_field fs hx).symm
    · rfl
  | .shared h t => by
    simp only [selK]
    split
    · rw [selK_denote d k j t]; simp [Term.denote]
    · rfl
  | .var _ | .sel .. | .param _ | .call .. => by simp only [selK]

/-- `caseK`'s contract: its flag is the tester's value, and where it holds its value is the selector's. -/
def CaseOk (M : SolverModel) {s : SmtSort} (d k j : Nat) (t : Term (.dt d)) (r : Term .bool × Term s) : Prop :=
  r.1.denote M = (Term.is d k t).denote M ∧
    (r.1.denote M = .bool true → r.2.denote M = (Term.sel (s := s) d k j t).denote M)

theorem caseK_ok {s : SmtSort} (d k j : Nat) : (t : Term (.dt d)) → CaseOk M d k j t (caseK (s := s) d k j t)
  | .ite c a b => by
    have ha := caseK_ok (s := s) d k j a
    have hb := caseK_ok (s := s) d k j b
    simp only [caseK]
    generalize caseK (s := s) d k j a = ra at ha
    generalize caseK (s := s) d k j b = rb at hb
    obtain ⟨ga, xa⟩ := ra
    obtain ⟨gb, xb⟩ := rb
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨?_, fun hg => ?_⟩
    · rw [denote_iteG]; simp only [Term.denote] at ha1 hb1 ⊢; split <;> simp_all
    · rw [denote_iteG] at hg
      rw [sel_ite]
      unfold pick
      by_cases hc : (c.denote M).toBool = true
      · simp only [hc, ite_true] at hg ⊢
        split
        · exact ha2 hg
        · split
          · rename_i _ hl; rw [denote_of_isFalseLit hl] at hg; cases hg
          · simp [Term.denote, hc, ha2 hg]
      · simp only [hc, Bool.false_eq_true, ite_false] at hg ⊢
        split
        · rename_i hl; rw [denote_of_isFalseLit hl] at hg; cases hg
        · split
          · exact hb2 hg
          · simp [Term.denote, hc, hb2 hg]
  | .ctor _ k' fs => by
    simp only [caseK]
    split
    · rename_i hk; subst hk
      split
      · rename_i x hx
        exact ⟨by simp [Term.denote], fun _ => (sel_ctor_field fs hx).symm⟩
      · exact ⟨rfl, fun _ => rfl⟩
    · rename_i hk
      refine ⟨by simp [Term.denote, hk], fun h => ?_⟩
      cases h
  | .shared h t => by
    simp only [caseK]
    split
    · have := caseK_ok (s := s) d k j t
      simpa [CaseOk, Term.denote] using this
    · exact ⟨rfl, fun _ => rfl⟩
  | .var _ | .sel .. | .param _ | .call .. => by simp only [caseK]; exact ⟨rfl, fun _ => rfl⟩

theorem sels_congr {dt k : Nat} {x y : Term (.dt dt)} (h : x.denote M = y.denote M) : (ss : List SmtSort) → (j : Nat) →
    SlotItems.denotes M (SlotItems.sels dt k x ss j) = SlotItems.denotes M (SlotItems.sels dt k y ss j)
  | [], _ => rfl
  | _ :: ss, j => by simp [SlotItems.sels, SlotItems.denotes, Term.denote, h, sels_congr h ss (j + 1)]

theorem sels_ite {dt k : Nat} (c : Term .bool) (a b : Term (.dt dt)) : (ss : List SmtSort) → (j : Nat) →
    SlotItems.denotes M (SlotItems.sels dt k (.ite c a b) ss j) =
      if (c.denote M).toBool then SlotItems.denotes M (SlotItems.sels dt k a ss j)
      else SlotItems.denotes M (SlotItems.sels dt k b ss j)
  | [], _ => by split <;> rfl
  | _ :: ss, j => by
    simp only [SlotItems.sels, SlotItems.denotes, sels_ite c a b ss (j + 1)]
    rw [sel_ite]; split <;> rfl

theorem items_ite' (c : Term .bool) : {ss : List SmtSort} → (x y : SlotItems ss) →
    SlotItems.denotes M (SlotItems.ite c x y) =
      if (c.denote M).toBool then SlotItems.denotes M x else SlotItems.denotes M y
  | [], _, _ => by split <;> rfl
  | _ :: _, (a, x), (b, y) => by
    simp only [SlotItems.ite, SlotItems.denotes, items_ite' c x y, Term.denote]
    split <;> rfl

/-- `slotK`'s contract: its flag is the slot's flag, and where it holds its items are the slot's. -/
def SlotOk (M : SolverModel) (dt : Nat) (ss : List SmtSort) (t : Term (.dt dt)) (r : Slot ss) : Prop :=
  r.1.denote M = (Term.sel (s := .bool) dt 0 0 t).denote M ∧
    (r.1.denote M = .bool true → SlotItems.denotes M r.2 = SlotItems.denotes M (SlotItems.sels dt 0 t ss 1))

theorem flagItems?_ok {dt : Nat} {ss : List SmtSort} {fs : List (Σ s, Term s)} {r : Slot ss}
    (h : flagItems? ss fs = some r) : SlotOk M dt ss (.ctor dt 0 fs) r := by
  match fs, h with
  | ⟨s, f⟩ :: xs, h =>
    simp only [flagItems?] at h
    split at h
    · rename_i hs; subst hs
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, h2⟩ := itemsOf?_denotes M ss xs hy
      have hc : (Term.ctor dt 0 (⟨.bool, f⟩ :: xs)).denote M = .ctor dt 0 (f.denote M :: Term.denotes M xs) := by
        simp [Term.denote, Term.denotes]
      refine ⟨(sel_ctorT 0 hc rfl).symm, fun _ => ?_⟩
      rw [SlotItems.sels_denotes hc ss 1 (by simp [h2]; omega), h1]
      rfl
    · cases h

theorem slotK_ok (dt : Nat) (ss : List SmtSort) : (t : Term (.dt dt)) → SlotOk M dt ss t (slotK dt ss t)
  | .ite c a b => by
    have ha := slotK_ok dt ss a
    have hb := slotK_ok dt ss b
    simp only [slotK]
    generalize slotK dt ss a = ra at ha
    generalize slotK dt ss b = rb at hb
    obtain ⟨fa, xa⟩ := ra
    obtain ⟨fb, xb⟩ := rb
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨?_, fun hg => ?_⟩
    · rw [denote_iteG, sel_ite]; simp only at ha1 hb1 ⊢; rw [ha1, hb1]
    · rw [denote_iteG] at hg
      rw [sels_ite]
      by_cases hc : (c.denote M).toBool = true
      · simp only [hc, ite_true] at hg ⊢
        split
        · exact ha2 hg
        · split
          · rename_i _ hl; rw [denote_of_isFalseLit hl] at hg; cases hg
          · rw [items_ite' c xa xb]; simp only [hc, ite_true]; exact ha2 hg
      · simp only [hc, Bool.false_eq_true, ite_false] at hg ⊢
        split
        · rename_i hl; rw [denote_of_isFalseLit hl] at hg; cases hg
        · split
          · exact hb2 hg
          · rw [items_ite' c xa xb]; simp only [hc, Bool.false_eq_true, ite_false]; exact hb2 hg
  | .ctor _ k fs => by
    simp only [slotK]
    split
    · rename_i r hk hr
      obtain rfl : k = 0 := by simpa using hk
      exact flagItems?_ok hr
    · exact ⟨rfl, fun _ => rfl⟩
  | .shared h t => by
    simp only [slotK]
    split
    · obtain ⟨h1, h2⟩ := slotK_ok dt ss t
      have e : (Term.shared h t).denote M = t.denote M := rfl
      refine ⟨by rw [h1]; simp [Term.denote], fun hf => ?_⟩
      rw [h2 hf, sels_congr e.symm]
    · exact ⟨rfl, fun _ => rfl⟩
  | .var _ | .sel .. | .param _ | .call .. => by simp only [slotK]; exact ⟨rfl, fun _ => rfl⟩

end Term

section
variable {M : SolverModel} {ss : List SmtSort}

theorem slotsOf_eq_map (d dt n : Nat) (ss : List SmtSort) (s : Term (.dt d)) :
    slotsOf d dt n ss s = (List.range n).map fun i => slotAt d dt ss s.share i := rfl

theorem forall2_map_range {α β : Type} {R : α → β → Prop} (f : Nat → α) (g : Nat → β) (h : ∀ i, R (f i) (g i)) :
    (n : Nat) → Forall2 R ((List.range n).map f) ((List.range n).map g)
  | 0 => trivial
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_append]
    exact forall2_append (forall2_map_range f g h n) ⟨h n, trivial⟩

theorem knownSlots_agree (d dt n : Nat) (ss : List SmtSort) {s lst : Term (.dt d)} (hl : lst.denote M = s.denote M) :
    SlotsAgree M (slotsOf d dt n ss s) (knownSlots d dt n ss lst) := by
  unfold knownSlots
  rw [slotsOf_eq_map]
  refine slotsAgree_live (forall2_map_range _ _ (fun i => ?_) n)
  have hx : (Term.selK (s := .dt dt) d 0 i lst).denote M = (Term.sel (s := .dt dt) d 0 i s.share).denote M := by
    rw [Term.selK_denote]; simp [Term.denote, hl]
  obtain ⟨h1, h2⟩ := Term.slotK_ok (M := M) dt ss (Term.selK d 0 i lst)
  refine ⟨?_, fun hf => ?_⟩
  · simp only [slotAt, Term.denote_share]; rw [h1]; simp [Term.denote, hx]
  · simp only [slotAt] at hf ⊢
    have hf' : (Term.slotK dt ss (Term.selK d 0 i lst)).1.denote M = .bool true := by
      rw [h1]; simpa [Term.denote, hx] using hf
    rw [h2 hf', Term.sels_congr hx]

theorem toBool_eq_true {v : Val} (h : v.toBool = true) : v = .bool true := by
  cases v <;> simp_all [Val.toBool]

theorem knownOkSlots_agree (d dl dt n : Nat) (ss : List SmtSort) (r : Term (.dt d)) :
    SlotsAgree M ((slotsOf dl dt n ss (Term.sel d 0 0 r)).map fun (g, xs) => (Term.share (.and (Term.is d 0 r) g), xs))
      (knownOkSlots d dl dt n ss r) := by
  unfold knownOkSlots
  obtain ⟨hg1, hg2⟩ := Term.caseK_ok (M := M) (s := .dt dl) d 0 0 r
  generalize Term.caseK (s := .dt dl) d 0 0 r = gl at hg1 hg2
  obtain ⟨g, lst⟩ := gl
  rw [slotsOf_eq_map, List.map_map]
  refine slotsAgree_live (forall2_map_range _ _ (fun i => ?_) n)
  obtain ⟨h1, h2⟩ := Term.slotK_ok (M := M) dt ss (Term.selK dl 0 i lst)
  generalize Term.slotK dt ss (Term.selK dl 0 i lst) = sl at h1 h2
  obtain ⟨f, xs⟩ := sl
  simp only [Function.comp, slotAt, SlotAgree, Term.denote_share]
  generalize hfl : (Term.sel (s := .bool) dt 0 0 (Term.sel dl 0 i (Term.sel (s := .dt dl) d 0 0 r).share)) = fl
  have hok : (Term.is d 0 r).denote M = .bool (match r.denote M with | .ctor d' k' _ => d' == d && k' == 0 | _ => false) := rfl
  generalize (match r.denote M with | .ctor d' k' _ => d' == d && k' == 0 | _ => false) = b at hok
  have hg : g.denote M = .bool b := hg1.trans hok
  have hold : (Term.and (Term.is d 0 r) fl).denote M = .bool (b && (fl.denote M).toBool) := by
    show Val.bool (((Term.is d 0 r).denote M).toBool && (fl.denote M).toBool) = _
    rw [hok]; rfl
  rw [hold]
  cases b
  · have hn : (Term.andF g f).denote M = .bool false := by
      unfold Term.andF; split
      · rfl
      · simp [Term.denote, hg, Val.toBool]
    exact ⟨by rw [hn]; rfl, fun h => by cases h⟩
  · have hl := hg2 hg
    have hx : (Term.selK (s := .dt dt) dl 0 i lst).denote M =
        (Term.sel (s := .dt dt) dl 0 i (Term.sel (s := .dt dl) d 0 0 r).share).denote M := by
      rw [Term.selK_denote]; simp [Term.denote, hl]
    have hf : f.denote M = fl.denote M := by rw [h1, ← hfl]; simp [Term.denote, hx]
    refine ⟨?_, fun h => ?_⟩
    · unfold Term.andF; split
      · rename_i hl'
        simp only [Bool.or_eq_true] at hl'
        rcases hl' with h | h
        · rw [Term.denote_of_isFalseLit h] at hg; cases hg
        · rw [Term.denote_of_isFalseLit h] at hf; rw [← hf]; rfl
      · show Val.bool ((g.denote M).toBool && (f.denote M).toBool) = _
        rw [hg, hf]; rfl
    · have ht : fl.denote M = .bool true := toBool_eq_true (by simpa using h)
      rw [h2 (hf.trans ht), Term.sels_congr hx]

end

end Tazuna.Smt
