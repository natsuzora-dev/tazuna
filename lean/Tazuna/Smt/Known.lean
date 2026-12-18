import Tazuna.Smt.Slots

namespace Tazuna.Smt

open Tazuna.Ir (Forall2 forall2_append)

/-! A handler's body is a term the encoder built: its branches (`ite`) and constructors are in the open. Called at
arguments with those parts built at the call (`Term.openCall`), the result shows which constructor each branch
builds, and a field read of it needs no solver: GHC's case-of-known-constructor and its constructed-product-result
split. A read across branches keeps one value per branch, each under its branch's condition, and drops a branch that
builds another constructor: Rosette's symbolic unions. So each event slot of a step holds the constructor its handler
builds, and a slot whose flag is the literal `false` is left out. -/

namespace Term

def isFalseLit : Term .bool → Bool
  | .bool false => true
  | _ => false

theorem denote_of_isFalseLit {M : SolverModel} : {g : Term .bool} → g.isFalseLit = true → g.denote M = .bool false
  | .bool false, _ => rfl

def isOpen {s : SmtSort} : Term s → Bool
  | .ite .. | .ctor .. => true
  | _ => false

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

def paramAt {s : SmtSort} (as : List (Σ s, Term s)) (i : Nat) : Term s :=
  match fieldAt? as i with
  | some x => x
  | none => .call (.param i) as

abbrev SubstCache := SharedMap (Σ s, Term s)

mutual
/-- `t` read at the arguments `as` with its branches and constructors built here: a parameter is its argument, and
each other part is called at `as`. A shared part is opened once (the cache) and stays shared, so the result is no
larger than `t`. -/
def openCall {s : SmtSort} : Term s → List (Σ s, Term s) → SubstCache → Term s × SubstCache
  | .shared h t, as, c =>
    match c.find? h t with
    | some r => if hs : r.1 = s then (hs ▸ r.2, c) else openCall t as c
    | none => let (r, c) := openCall t as c; let r := r.share; (r, c.add h t ⟨_, r⟩)
  | .ite x a b, as, c =>
    let (x, c) := openCall x as c; let (a, c) := openCall a as c; let (b, c) := openCall b as c; (.ite x a b, c)
  | .ctor d k fs, as, c => let (fs, c) := openCalls fs as c; (.ctor d k fs, c)
  | .param i, as, c => (paramAt as i, c)
  | t, as, c => (leafCall t as, c)
def openCalls : List (Σ s, Term s) → List (Σ s, Term s) → SubstCache → List (Σ s, Term s) × SubstCache
  | [], _, c => ([], c)
  | ⟨_, t⟩ :: ts, as, c => let (t, c) := openCall t as c; let (ts, c) := openCalls ts as c; (⟨_, t⟩ :: ts, c)
end

theorem denote_paramAt (M : SolverModel) {s : SmtSort} (as : List (Σ s, Term s)) (i : Nat) :
    (paramAt (s := s) as i).denote M = (Term.param (s := s) i).denote (M.at (Term.denotes M as)) := by
  unfold paramAt
  split
  · rename_i x h
    have e := fieldAt?_denote M as i h
    simp only [Term.denote, SolverModel.at, List.getD_eq_getElem?_getD, e, Option.getD_some]
  · rfl

/-- The cache's entries: each shared term with its reading at `as`, of its sort and the same value in every model. -/
def SubstOk (as : List (Σ s, Term s)) (c : SubstCache) : Prop :=
  SharedMap.Ok (fun t r => r.1 = t.1 ∧ ∀ M, r.2.denote M = t.2.denote (M.at (Term.denotes M as))) c

theorem substOk_empty (as : List (Σ s, Term s)) : SubstOk as {} := SharedMap.ok_empty

mutual
theorem openCall_ok {s : SmtSort} : (t : Term s) → (as : List (Σ s, Term s)) → (c : SubstCache) → SubstOk as c →
    (∀ M, (openCall t as c).1.denote M = t.denote (M.at (Term.denotes M as))) ∧ SubstOk as (openCall t as c).2
  | .shared h t, as, c, hc => by
    simp only [openCall]
    split
    · rename_i r hf
      obtain ⟨hs, hr⟩ := SharedMap.find?_ok hc hf
      split
      · rename_i hs'
        refine ⟨fun M => ?_, hc⟩
        have := hr M
        revert this; obtain ⟨rs, rt⟩ := r; simp only at hs' ⊢; subst hs'; intro this
        simpa [Term.denote] using this
      · exact absurd hs (by assumption)
    · have ih := openCall_ok t as c hc
      refine ⟨fun M => by simp [Term.denote, ih.1 M], ?_⟩
      exact SharedMap.add_ok ih.2 h ⟨rfl, fun M => by simp [ih.1 M]⟩
  | .ite x a b, as, c, hc => by
    have hx := openCall_ok x as c hc
    have ha := openCall_ok a as _ hx.2
    have hb := openCall_ok b as _ ha.2
    exact ⟨fun M => by simp [openCall, Term.denote, hx.1 M, ha.1 M, hb.1 M], hb.2⟩
  | .ctor d k fs, as, c, hc => by
    have h := openCalls_ok fs as c hc
    exact ⟨fun M => by simp only [openCall, Term.denote, h.1 M], h.2⟩
  | .param i, as, c, hc => ⟨fun M => denote_paramAt M as i, hc⟩
  | .var _, _, c, hc | .int _, _, c, hc | .str _, _, c, hc | .bool _, _, c, hc | .not _, _, c, hc
  | .and .., _, c, hc | .or .., _, c, hc | .eq .., _, c, hc | .lt .., _, c, hc | .le .., _, c, hc
  | .add .., _, c, hc | .sub .., _, c, hc | .mul .., _, c, hc | .div .., _, c, hc | .mod .., _, c, hc
  | .len _, _, c, hc | .cat .., _, c, hc | .slt .., _, c, hc | .is .., _, c, hc | .sel .., _, c, hc
  | .app .., _, c, hc | .call .., _, c, hc => ⟨fun M => by simp [openCall], hc⟩
theorem openCalls_ok : (ts : List (Σ s, Term s)) → (as : List (Σ s, Term s)) → (c : SubstCache) → SubstOk as c →
    (∀ M, Term.denotes M (openCalls ts as c).1 = Term.denotes (M.at (Term.denotes M as)) ts) ∧
      SubstOk as (openCalls ts as c).2
  | [], _, c, hc => ⟨fun _ => rfl, hc⟩
  | ⟨_, t⟩ :: ts, as, c, hc => by
    have ht := openCall_ok t as c hc
    have hs := openCalls_ok ts as _ ht.2
    exact ⟨fun M => by simp only [openCalls, Term.denotes, ht.1 M, hs.1 M], hs.2⟩
end

theorem openCall_denote (M : SolverModel) {s : SmtSort} (t : Term s) (as : List (Σ s, Term s)) :
    (openCall t as {}).1.denote M = t.denote (M.at (Term.denotes M as)) :=
  (openCall_ok t as {} (substOk_empty as)).1 M

/-- A handler's result with each call in it opened (`openCall`), through the branches an arm dispatch builds
between calls. -/
def openRes {s : SmtSort} : Term s → Term s
  | .call b as => (openCall b (as.map fun a => ⟨_, a.2.share⟩) {}).1
  | .ite c x y => .ite c (openRes x) (openRes y)
  | t => t

theorem openRes_denote (M : SolverModel) {s : SmtSort} : (t : Term s) → (openRes t).denote M = t.denote M
  | .call b as => by simp only [openRes, openCall_denote, Term.denote, Term.denotes_eq_map, List.map_map]; simp [Function.comp_def]
  | .ite c x y => by simp only [openRes, Term.denote, openRes_denote M x, openRes_denote M y]
  | .var _ | .int _ | .str _ | .bool _ | .not _ | .and .. | .or .. | .eq .. | .lt .. | .le .. | .add .. | .sub ..
  | .mul .. | .div .. | .mod .. | .len _ | .cat .. | .slt .. | .ctor .. | .is .. | .sel .. | .app .. | .shared ..
  | .param _ => rfl

/-! The folds: each builds its operation, or the value where an operand is a literal or a constructor that decides
it. Both the readers through a call's skeleton below and `substC` fold with these. -/

def notK (a : Term .bool) : Term .bool :=
  match a with
  | .bool b => .bool !b
  | a => .not a

def andK (a b : Term .bool) : Term .bool :=
  match a, b with
  | .bool false, _ | _, .bool false => .bool false
  | .bool true, .bool true => .bool true
  | a, b => .and a b

def orK (a b : Term .bool) : Term .bool :=
  match a, b with
  | .bool true, _ | _, .bool true => .bool true
  | .bool false, .bool false => .bool false
  | a, b => .or a b

def isK (d k : Nat) (a : Term (.dt d)) : Term .bool :=
  match a with
  | .ctor _ k' _ | .shared _ (.ctor _ k' _) => .bool (k' == k)
  | a => .is d k a

def selF {s : SmtSort} (d k j : Nat) (a : Term (.dt d)) : Term s :=
  match a with
  | .ctor _ k' fs | .shared _ (.ctor _ k' fs) =>
    match k' == k, fieldAt? fs j with
    | true, some x => x
    | _, _ => .sel d k j a
  | a => .sel d k j a

def iteG (c a b : Term .bool) : Term .bool :=
  if a.isFalseLit && b.isFalseLit then .bool false else .ite c a b

/-- A branch between `x` (under the flag `a`) and `y` (under `b`), built by `mk`, read only where its flag holds: the
other value where one flag is the literal `false`. -/
def pick {α : Type} (mk : α → α → α) (a b : Term .bool) (x y : α) : α :=
  if b.isFalseLit then x else if a.isFalseLit then y else mk x y

/-- The field `j` of constructor `k` of `t`, read through the branches and constructors `t` builds: its selector's
value. -/
def selK {s : SmtSort} (d k j : Nat) : Term (.dt d) → Term s
  | .ite c a b => .ite c (selK d k j a) (selK d k j b)
  | .shared h t => if t.isOpen then selK d k j t else selF d k j (.shared h t)
  | t => selF d k j t

/-- Whether `t` is built by constructor `k`, and its field `j` where it is: the tester's value, and the selector's
where the tester holds. -/
def caseK {s : SmtSort} (d k j : Nat) : Term (.dt d) → Term .bool × Term s
  | .ite c a b =>
    let (ga, xa) := caseK d k j a
    let (gb, xb) := caseK d k j b
    (iteG c ga gb, pick (.ite c) ga gb xa xb)
  | .shared h t => if t.isOpen then caseK d k j t else (isK d k (.shared h t), selF d k j (.shared h t))
  | t => (isK d k t, selF d k j t)

/-- Whether `t` is built by constructor `k`, read as `caseK` reads it: its flag (`caseK_fst`). -/
def testK (d k : Nat) : Term (.dt d) → Term .bool
  | .ite c a b => iteG c (testK d k a) (testK d k b)
  | .shared h t => if t.isOpen then testK d k t else isK d k (.shared h t)
  | t => isK d k t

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

def flagItems? (ss : List SmtSort) : List (Σ s, Term s) → Option (Term .bool × SlotItems ss)
  | ⟨s, f⟩ :: xs => if h : s = .bool then (itemsOf? ss xs).map fun ys => (h ▸ f, ys) else none
  | [] => none

/-- A slot's flag and its items through the branches and constructors `t` builds: the flag's value, and the items'
where the flag holds. -/
def slotK (dt : Nat) (ss : List SmtSort) : Term (.dt dt) → Slot ss
  | .ite c a b =>
    let (fa, xa) := slotK dt ss a
    let (fb, xb) := slotK dt ss b
    (iteG c fa fb, pick (SlotItems.ite c) fa fb xa xb)
  | .ctor _ k fs =>
    match k == 0, flagItems? ss fs with
    | true, some r => r
    | _, _ => (.sel dt 0 0 (.ctor dt k fs), SlotItems.sels dt 0 (.ctor dt k fs) ss 1)
  | .shared h t =>
    if t.isOpen then slotK dt ss t else (.sel dt 0 0 (.shared h t), SlotItems.sels dt 0 (.shared h t) ss 1)
  | t => (.sel dt 0 0 t, SlotItems.sels dt 0 t ss 1)

end Term

def liveSlots {ss : List SmtSort} (S : List (Slot ss)) : List (Slot ss) := S.filter fun sl => !sl.1.isFalseLit

/-- The `n` slots of the collection `lst` (datatype `d`, slots of datatype `dt`) read through the constructors it
builds, the ones whose flag is the literal `false` left out. -/
def knownSlotsAll (d dt n : Nat) (ss : List SmtSort) (lst : Term (.dt d)) : List (Slot ss) :=
  (List.range n).map fun i => let (f, xs) := Term.slotK dt ss (Term.selK d 0 i lst); (Term.share f, xs.share)

def knownSlots (d dt n : Nat) (ss : List SmtSort) (lst : Term (.dt d)) : List (Slot ss) :=
  liveSlots (knownSlotsAll d dt n ss lst)

/-- The `n` slots of the collection (datatype `dl`, slots of datatype `dt`) that constructor 0 of `r` (datatype `d`)
holds first, each flag also requiring that constructor, read as `knownSlots` reads. -/
def knownOkSlots (d dl dt n : Nat) (ss : List SmtSort) (r : Term (.dt d)) : List (Slot ss) :=
  let (g, lst) := Term.caseK (s := .dt dl) d 0 0 r
  liveSlots ((List.range n).map fun i =>
    let (f, xs) := Term.slotK dt ss (Term.selK dl 0 i lst)
    (Term.share (Term.andK g f), xs.share))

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

/-- Where the flag of `iteG c a b` holds, `pick` is the branch on `c`, read by any `D` that `mk` is a branch for. -/
theorem pick_eq {α β : Type} (D : α → β) (mk : α → α → α) (c a b : Term .bool) (x y : α)
    (hmk : D (mk x y) = if (c.denote M).toBool then D x else D y) (hg : (iteG c a b).denote M = .bool true) :
    D (pick mk a b x y) = if (c.denote M).toBool then D x else D y := by
  rw [denote_iteG] at hg
  unfold pick
  split
  · rename_i hl
    split
    · rfl
    · rename_i hc; simp only [hc, Bool.false_eq_true, ite_false] at hg; rw [denote_of_isFalseLit hl] at hg; cases hg
  · split
    · rename_i _ hl
      split
      · rename_i hc; simp only [hc, ite_true] at hg; rw [denote_of_isFalseLit hl] at hg; cases hg
      · rfl
    · exact hmk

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

@[simp] theorem denote_notK (a : Term .bool) : (notK a).denote M = .bool !(a.denote M).toBool := by
  unfold notK; split <;> rfl

@[simp] theorem denote_andK (a b : Term .bool) :
    (andK a b).denote M = .bool ((a.denote M).toBool && (b.denote M).toBool) := by
  unfold andK; split <;> simp [Term.denote, Val.toBool]

@[simp] theorem denote_orK (a b : Term .bool) :
    (orK a b).denote M = .bool ((a.denote M).toBool || (b.denote M).toBool) := by
  unfold orK; split <;> simp [Term.denote, Val.toBool]

@[simp] theorem denote_isK (d k : Nat) (a : Term (.dt d)) : (isK d k a).denote M = (Term.is d k a).denote M := by
  unfold isK; split <;> simp [Term.denote]

@[simp] theorem denote_selF {s : SmtSort} (d k j : Nat) (a : Term (.dt d)) :
    (selF (s := s) d k j a).denote M = (Term.sel (s := s) d k j a).denote M := by
  unfold selF
  split
  all_goals first
    | rfl
    | split
      · rename_i x hk hx
        obtain rfl : _ = k := by simpa using hk
        simpa only [Term.denote] using (sel_ctor_field (M := M) (d := d) _ hx).symm
      · rfl

theorem selK_denote {s : SmtSort} (d k j : Nat) : (t : Term (.dt d)) →
    (selK (s := s) d k j t).denote M = (Term.sel (s := s) d k j t).denote M
  | .ite c a b => by
    rw [sel_ite]; simp only [selK, Term.denote, selK_denote d k j a, selK_denote d k j b]
  | .shared h t => by
    simp only [selK]
    split
    · rw [selK_denote d k j t]; simp [Term.denote]
    · exact denote_selF ..
  | .var _ | .sel .. | .param _ | .call .. | .ctor .. => by simp only [selK]; exact denote_selF ..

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
    · rw [pick_eq (·.denote M) (Term.ite c) c ga gb xa xb rfl hg, sel_ite]
      rw [denote_iteG] at hg
      split <;> rename_i hc <;> simp only [hc, ite_true, ite_false, Bool.false_eq_true] at hg
      · exact ha2 hg
      · exact hb2 hg
  | .shared h t => by
    simp only [caseK]
    split
    · have := caseK_ok (s := s) d k j t
      simpa [CaseOk, Term.denote] using this
    · exact ⟨by simp, fun _ => by simp⟩
  | .var _ | .sel .. | .param _ | .call .. | .ctor .. => by simp only [caseK]; exact ⟨by simp, fun _ => by simp⟩

theorem caseK_fst {s : SmtSort} (d k j : Nat) : (t : Term (.dt d)) → (caseK (s := s) d k j t).1 = testK d k t
  | .ite c a b => by simp only [caseK, testK, caseK_fst d k j a, caseK_fst d k j b]
  | .shared h t => by
    simp only [caseK, testK]
    split
    · exact caseK_fst d k j t
    · rfl
  | .var _ | .sel .. | .param _ | .call .. | .ctor .. => by simp only [caseK, testK]

@[simp] theorem denote_testK (d k : Nat) (t : Term (.dt d)) : (testK d k t).denote M = (Term.is d k t).denote M := by
  rw [← caseK_fst (s := .bool) d k 0 t]; exact (caseK_ok d k 0 t).1

/-- Where `t` is built by constructor `k`, `caseK`'s value is the selector's. -/
theorem caseK_snd {s : SmtSort} {d k j : Nat} {t : Term (.dt d)} (h : (Term.is d k t).denote M = .bool true) :
    (caseK (s := s) d k j t).2.denote M = (Term.sel (s := s) d k j t).denote M :=
  (caseK_ok d k j t).2 ((caseK_ok d k j t).1.trans h)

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
    · rw [pick_eq (SlotItems.denotes M) (SlotItems.ite c) c fa fb xa xb (items_ite' c xa xb) hg, sels_ite]
      rw [denote_iteG] at hg
      split <;> rename_i hc <;> simp only [hc, ite_true, ite_false, Bool.false_eq_true] at hg
      · exact ha2 hg
      · exact hb2 hg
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

theorem slotsAgree_keep : {S S' : List (Slot ss)} → Forall2 (SlotAgree M) S S' → SlotsAgree M S S'
  | [], [], _ => .nil
  | _ :: _, _ :: _, ⟨⟨hf, hx⟩, h⟩ => .keep hf hx (slotsAgree_keep h)
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem knownSlotsAll_slots (d dt n : Nat) (ss : List SmtSort) {s lst : Term (.dt d)} (hl : lst.denote M = s.denote M) :
    Forall2 (SlotAgree M) (slotsOf d dt n ss s) (knownSlotsAll d dt n ss lst) := by
  unfold knownSlotsAll
  rw [slotsOf_eq_map]
  refine forall2_map_range _ _ (fun i => ?_) n
  have hx : (Term.selK (s := .dt dt) d 0 i lst).denote M = (Term.sel (s := .dt dt) d 0 i s.share).denote M := by
    rw [Term.selK_denote]; simp [Term.denote, hl]
  obtain ⟨h1, h2⟩ := Term.slotK_ok (M := M) dt ss (Term.selK d 0 i lst)
  refine ⟨?_, fun hf => ?_⟩
  · simp only [slotAt, Term.denote_share]; rw [h1]; simp [Term.denote, hx]
  · simp only [slotAt] at hf ⊢
    have hf' : (Term.slotK dt ss (Term.selK d 0 i lst)).1.denote M = .bool true := by
      rw [h1]; simpa [Term.denote, hx] using hf
    rw [SlotItems.denotes_share, h2 hf', Term.sels_congr hx]

theorem knownSlotsAll_agree (d dt n : Nat) (ss : List SmtSort) {s lst : Term (.dt d)} (hl : lst.denote M = s.denote M) :
    SlotsAgree M (slotsOf d dt n ss s) (knownSlotsAll d dt n ss lst) :=
  slotsAgree_keep (knownSlotsAll_slots d dt n ss hl)

theorem knownSlots_agree (d dt n : Nat) (ss : List SmtSort) {s lst : Term (.dt d)} (hl : lst.denote M = s.denote M) :
    SlotsAgree M (slotsOf d dt n ss s) (knownSlots d dt n ss lst) :=
  slotsAgree_live (knownSlotsAll_slots d dt n ss hl)

theorem toBool_eq_true {v : Val} (h : v.toBool = true) : v = .bool true := by
  cases v <;> simp_all [Val.toBool]

theorem knownOkSlots_agree (d dl dt n : Nat) (ss : List SmtSort) (r : Term (.dt d)) :
    SlotsAgree M (gateSlots (Term.is d 0 r) (slotsOf dl dt n ss (Term.sel d 0 0 r))) (knownOkSlots d dl dt n ss r) := by
  unfold knownOkSlots gateSlots
  obtain ⟨hg1, hg2⟩ := Term.caseK_ok (M := M) (s := .dt dl) d 0 0 r
  generalize Term.caseK (s := .dt dl) d 0 0 r = gl at hg1 hg2
  obtain ⟨g, lst⟩ := gl
  rw [slotsOf_eq_map, List.map_map]
  refine slotsAgree_live (forall2_map_range _ _ (fun i => ?_) n)
  obtain ⟨h1, h2⟩ := Term.slotK_ok (M := M) dt ss (Term.selK dl 0 i lst)
  generalize Term.slotK dt ss (Term.selK dl 0 i lst) = sl at h1 h2
  obtain ⟨f, xs⟩ := sl
  simp only [Function.comp, slotAt, SlotAgree, Term.denote_share, Term.denote_andK]
  generalize hfl : (Term.sel (s := .bool) dt 0 0 (Term.sel dl 0 i (Term.sel (s := .dt dl) d 0 0 r).share)) = fl
  simp only at hg1 hg2
  obtain ⟨b, hok⟩ : ∃ b, (Term.is d 0 r).denote M = .bool b := ⟨_, rfl⟩
  have hand : (Term.and (Term.is d 0 r) fl).denote M = .bool (b && (fl.denote M).toBool) := by
    show Val.bool (((Term.is d 0 r).denote M).toBool && _) = _
    rw [hok]; rfl
  rw [hg1, hand, hok]
  cases b
  · exact ⟨rfl, fun h => by cases h⟩
  · have hx : (Term.selK (s := .dt dt) dl 0 i lst).denote M =
        (Term.sel (s := .dt dt) dl 0 i (Term.sel (s := .dt dl) d 0 0 r).share).denote M := by
      rw [Term.selK_denote]; simp [Term.denote, hg2 (hg1.trans hok)]
    have hf : f.denote M = fl.denote M := by rw [h1, ← hfl]; simp [Term.denote, hx]
    refine ⟨by rw [hf]; rfl, fun h => ?_⟩
    have ht : fl.denote M = .bool true := toBool_eq_true (by simpa [Val.toBool] using h)
    rw [SlotItems.denotes_share, h2 (hf.trans ht), Term.sels_congr hx]

end

end Tazuna.Smt
