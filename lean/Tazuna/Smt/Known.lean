import Tazuna.Smt.Slots

namespace Tazuna.Smt

open Tazuna.Ir (Forall2 forall2_append)

/-! A handler's body is a term the encoder built: its branches (`ite`) and constructors are in the open. Called at
arguments with those parts built at the call (`B.openCall`), the result shows which constructor each branch builds,
and a field read of it needs no solver: GHC's case-of-known-constructor and its constructed-product-result split. A
read across branches keeps one value per branch, each under its branch's condition, and drops a branch that builds
another constructor: Rosette's symbolic unions. So each event slot of a step holds the constructor its handler
builds, and a slot whose flag is the literal `false` is left out. -/

namespace B

/-- Whether the node at `g` is the literal `false`. -/
def isFalse (t : TermTable) (g : Tm .bool) : Bool := t.litAt? g.id == some (.bool false)

/-- The argument `i` of `as`, where it has sort `s`; else the parameter called at `as`. -/
def paramAt {s : SmtSort} (as : List (Σ s, Tm s)) (i : Nat) : B (Tm s) :=
  match as[i]? with
  | some ⟨s', x⟩ => if s' = s then pure ⟨x.id⟩ else do call (← param s i) as
  | none => do call (← param s i) as

/-- Opened ids by the id they open, for one list of arguments. -/
abbrev SubstMemo := Std.HashMap Nat Nat

/-- The nodes `openId` builds anew at the call: branches and constructors. -/
def opens : Node → Bool
  | .ite .. | .ctor .. => true
  | _ => false

mutual
/-- The node `i` read at the arguments `as` with its branches and constructors built here: a parameter is its
argument, a literal is itself, and each other part is called at `as`. Each id is opened once (the memo). -/
def openId (as : List (Σ s, Tm s)) (i : Nat) (m : SubstMemo) : B (Nat × SubstMemo) := fun st =>
  match m[i]? with
  | some r => ((r, m), st)
  | none =>
    match h : st.get? i with
    | some (.param s p) => match (paramAt (s := s) as p) st with
      | (r, st1) => ((r.id, m.insert i r.id), st1)
    | some (.lit _) => ((i, m), st)
    | some n =>
      if opens n then
        match openKids as i n.kids (fun j hj => TermTable.below h hj) m st with
        | ((⟨ks, hl⟩, m), st1) => match st1.mkNode (n.setKids ks hl) with
          | (r, st2) => ((r.id, m.insert i r.id), st2)
      else match (call (s := n.sort) ⟨i⟩ as) st with
        | (r, st1) => ((r.id, m.insert i r.id), st1)
    | none => ((i, m), st)
termination_by (i, 1, 0)
def openKids (as : List (Σ s, Tm s)) (i : Nat) :
    (ks : List Nat) → (∀ j ∈ ks, j < i) → SubstMemo → B ({rs : List Nat // rs.length = ks.length} × SubstMemo)
  | [], _, m => fun st => ((⟨[], rfl⟩, m), st)
  | k :: ks, h, m => fun st =>
    match openId as k m st with
    | ((r, m), st1) => match openKids as i ks (fun j hj => h j (List.mem_cons_of_mem _ hj)) m st1 with
      | ((⟨rs, hl⟩, m), st2) => ((⟨r :: rs, by simp [hl]⟩, m), st2)
termination_by ks => (i, 0, ks.length)
decreasing_by
  · exact Prod.Lex.left _ _ (h k List.mem_cons_self)
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))
end

def openCall {s : SmtSort} (t : Tm s) (as : List (Σ s, Tm s)) : B (Tm s) := fun st =>
  match openId as t.id {} st with
  | ((r, _), st1) => (⟨r⟩, st1)

/-- A handler's result with each call in it opened (`openCall`), through the branches an arm dispatch builds
between calls. -/
def openRes {s : SmtSort} (t : Tm s) : B (Tm s) := fun st =>
  match h : st.get? t.id with
  | some (.call _ b xs) => openCall (s := s) ⟨b⟩ (xs.toList.map fun x => ⟨st.sortAt x, ⟨x⟩⟩) st
  | some (.ite _ c a b) =>
    have ha : a < t.id := TermTable.below h (by simp [NodeF.kids])
    have hb : b < t.id := TermTable.below h (by simp [NodeF.kids])
    match openRes (s := s) ⟨a⟩ st with
    | (ra, st1) => match openRes (s := s) ⟨b⟩ st1 with
      | (rb, st2) => ite ⟨c⟩ ra rb st2
  | _ => (t, st)
termination_by t.id

/-! The folds: each builds its operation, or the value where an operand is a literal or a constructor that decides
it. Both the readers through a call's skeleton below and `substC` fold with these. -/

def notK (a : Tm .bool) : B (Tm .bool) := fun st =>
  match st.litAt? a.id with
  | some (.bool b) => lit (!b) st
  | _ => not a st

def andK (a b : Tm .bool) : B (Tm .bool) := fun st =>
  match st.litAt? a.id, st.litAt? b.id with
  | some (.bool false), _ | _, some (.bool false) => lit false st
  | some (.bool true), some (.bool true) => lit true st
  | _, _ => and a b st

def orK (a b : Tm .bool) : B (Tm .bool) := fun st =>
  match st.litAt? a.id, st.litAt? b.id with
  | some (.bool true), _ | _, some (.bool true) => lit true st
  | some (.bool false), some (.bool false) => lit false st
  | _, _ => or a b st

def iteG (c a b : Tm .bool) : B (Tm .bool) := fun st =>
  if isFalse st a && isFalse st b then lit false st else ite c a b st

/-- A branch between `x` (under the flag `a`) and `y` (under `b`), built by `mk`, read only where its flag holds: the
other value where one flag is the literal `false`. -/
def pick {α : Type} (mk : α → α → B α) (a b : Tm .bool) (x y : α) : B α := fun st =>
  if isFalse st b then (x, st) else if isFalse st a then (y, st) else mk x y st

end B

/-- A node of datatype `d` built by a constructor is built by one of `d`'s. -/
theorem B.ctor_dt {t : TermTable} {d : Nat} {a : Tm (.dt d)} (ha : a.Valid t) {d' k' : Nat}
    {fs : Array Nat} (hn : t.get? a.id = some (.ctor d' k' fs)) : d' = d := by
  have := ha.2; rw [TermTable.sortAt_get hn] at this; simpa [NodeF.sort] using this

theorem B.ite_node {t : TermTable} {σ : SmtSort} {x : Tm σ} (hx : x.Valid t) {s' : SmtSort} {c a b : Nat}
    (hn : t.get? x.id = some (.ite s' c a b)) :
    (⟨c⟩ : Tm .bool).Valid t ∧ (⟨a⟩ : Tm σ).Valid t ∧ (⟨b⟩ : Tm σ).Valid t ∧
      ∀ T, t.Le T → ∀ M, T.den M x.id = if (T.den M c).toBool then T.den M a else T.den M b := by
  have hw := TermTable.wants_sorts hn (TermTable.Le.refl _)
  have hs : s' = σ := by have := hx.2; rw [TermTable.sortAt_get hn] at this; exact this
  subst hs
  have hl : ∀ j ∈ [c, a, b], j < t.size := fun j hj => by
    have := TermTable.below hn (by simpa [NodeF.kids] using hj); have := hx.1; omega
  simp only [NodeF.wants, NodeF.kids, NodeF.kidSorts, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Option.some.injEq, forall_eq'] at hw
  refine ⟨⟨hl c (by simp), hw.1⟩, ⟨hl a (by simp), hw.2.1⟩, ⟨hl b (by simp), hw.2.2⟩, fun T hT M => ?_⟩
  rw [TermTable.den_get (hT _ _ hn)]
  rfl

namespace TmIn

variable {t : TermTable} {σ : SmtSort}

theorem get?_id (x : TmIn t σ) {n : Node} (h : x.node = n) : t.get? x.id = some n := by
  rw [TermTable.get?_node x.id_lt]; exact congrArg some h

/-- The branches of a handle whose node is an `ite`: handles below it, and its value from theirs. -/
theorem ite_kids {x : TmIn t σ} {s' : SmtSort} {c a b : Nat} (h : x.node = .ite s' c a b) :
    ((⟨c⟩ : Tm .bool).Valid t ∧ (⟨a⟩ : Tm σ).Valid t ∧ (⟨b⟩ : Tm σ).Valid t) ∧ (c < x.id ∧ a < x.id ∧ b < x.id) ∧
      ∀ M, x.den M = if (t.den M c).toBool then t.den M a else t.den M b := by
  obtain ⟨hc, ha, hb, hd⟩ := B.ite_node x.valid (x.get?_id h)
  have hk : ∀ j ∈ [c, a, b], j < x.id := fun j hj => TermTable.below (x.get?_id h) (by simpa [NodeF.kids] using hj)
  exact ⟨⟨hc, ha, hb⟩, ⟨hk c (by simp), hk a (by simp), hk b (by simp)⟩, hd t (TermTable.Le.refl _)⟩

theorem kid_lt {x : TmIn t σ} {n : Node} (h : x.node = n) {j : Nat} (hj : j ∈ n.kids) : j < t.size :=
  Nat.lt_trans (TermTable.below (x.get?_id h) hj) x.id_lt

end TmIn

namespace G

variable {t : TermTable} {s : SmtSort}

/-- Field `j` of the children `fs` of a node of `t`, where it has sort `s`. -/
def fieldIn? (fs : Array Nat) (hfs : ∀ f ∈ fs, f < t.size) (j : Nat) : Option (TmIn t s) :=
  match h : fs[j]? with
  | some f => if hs : t.sortAt f = s then some ⟨f, hfs f (Array.mem_of_getElem? h), hs⟩ else none
  | none => none

def isK (d k : Nat) (a : TmIn t (.dt d)) : Grown t (TmIn · .bool) :=
  match a.node with
  | .ctor _ k' _ => lit (k' == k)
  | _ => is d k a

def selF (d k j : Nat) (a : TmIn t (.dt d)) : Grown t (TmIn · s) :=
  match h : a.node with
  | .ctor _ k' fs =>
    match k' == k, fieldIn? (s := s) fs (fun f hf => TmIn.kid_lt h (by simpa [NodeF.kids] using hf)) j with
    | true, some x => .pure x
    | _, _ => sel d k j a
  | _ => sel d k j a

def iteG (c a b : TmIn t .bool) : Grown t (TmIn · .bool) :=
  if B.isFalse t a.tm && B.isFalse t b.tm then lit false else ite c a b

/-- The branch between `x` (under the flag `a`) and `y` (under `b`), read only where its flag holds: the other value
where one flag is the literal `false`. -/
def pick (c a b : TmIn t .bool) (x y : TmIn t s) : Grown t (TmIn · s) :=
  if B.isFalse t b.tm then .pure x else if B.isFalse t a.tm then .pure y else ite c x y

/-- The field `j` of constructor `k` of `x`, read through the branches and constructors `x` builds: its selector's
value. -/
def selK (d k j : Nat) {t : TermTable} (x : TmIn t (.dt d)) : Grown t (TmIn · s) :=
  match h : x.node with
  | .ite _ c a b =>
    have hk := TmIn.ite_kids h
    (selK d k j ⟨a, hk.1.2.1⟩).bind fun h1 ra =>
    (selK d k j ((⟨b, hk.1.2.2⟩ : TmIn t _).lift h1)).bind fun h2 rb =>
    ite (((⟨c, hk.1.1⟩ : TmIn t .bool).lift h1).lift h2) (ra.lift h2) rb
  | _ => selF d k j x
termination_by x.id
decreasing_by all_goals (try simp only [TmIn.lift_id]); have := hk.2.1; omega

/-- Whether `x` is built by constructor `k`, and its field `j` where it is: the tester's value, and the selector's
where the tester holds. -/
def caseK (d k j : Nat) {t : TermTable} (x : TmIn t (.dt d)) : Grown t fun t' => TmIn t' .bool × TmIn t' s :=
  match h : x.node with
  | .ite _ c a b =>
    have hk := TmIn.ite_kids h
    (caseK d k j ⟨a, hk.1.2.1⟩).bind fun h1 ra =>
    (caseK d k j ((⟨b, hk.1.2.2⟩ : TmIn t _).lift h1)).bind fun h2 rb =>
    let c := ((⟨c, hk.1.1⟩ : TmIn t .bool).lift h1).lift h2
    let ga := ra.1.lift h2
    let xa := ra.2.lift h2
    (iteG c ga rb.1).bind fun h3 g =>
    (pick (c.lift h3) (ga.lift h3) (rb.1.lift h3) (xa.lift h3) (rb.2.lift h3)).bind fun h4 v =>
    .pure (g.lift h4, v)
  | _ =>
    (isK d k x).bind fun h1 g =>
    (selF d k j (x.lift h1)).bind fun h2 v =>
    .pure (g.lift h2, v)
termination_by x.id
decreasing_by all_goals (try simp only [TmIn.lift_id]); have := hk.2.1; omega

/-- Whether `x` is built by constructor `k`, read as `caseK` reads it: its flag. -/
def testK (d k : Nat) {t : TermTable} (x : TmIn t (.dt d)) : Grown t (TmIn · .bool) :=
  match h : x.node with
  | .ite _ c a b =>
    have hk := TmIn.ite_kids h
    (testK d k ⟨a, hk.1.2.1⟩).bind fun h1 ga =>
    (testK d k ((⟨b, hk.1.2.2⟩ : TmIn t _).lift h1)).bind fun h2 gb =>
    iteG (((⟨c, hk.1.1⟩ : TmIn t .bool).lift h1).lift h2) (ga.lift h2) gb
  | _ => isK d k x
termination_by x.id
decreasing_by all_goals (try simp only [TmIn.lift_id]); have := hk.2.1; omega

end G

namespace B

def isK (d k : Nat) (a : Tm (.dt d)) : B (Tm .bool) := B.typed a (G.isK d k) TmIn.tm (is d k a)

def selF {s : SmtSort} (d k j : Nat) (a : Tm (.dt d)) : B (Tm s) := B.typed a (G.selF d k j) TmIn.tm (sel d k j a)

def selK {s : SmtSort} (d k j : Nat) (t : Tm (.dt d)) : B (Tm s) := B.typed t (G.selK d k j) TmIn.tm (sel d k j t)

def caseK {s : SmtSort} (d k j : Nat) (t : Tm (.dt d)) : B (Tm .bool × Tm s) :=
  B.typed t (G.caseK d k j) (fun r => (r.1.tm, r.2.tm)) (do pure (← is d k t, ← sel d k j t))

def testK (d k : Nat) (t : Tm (.dt d)) : B (Tm .bool) := B.typed t (G.testK d k) TmIn.tm (is d k t)


def itemsOf? (t : TermTable) : (ss : List SmtSort) → List Nat → Option (SlotItems ss)
  | [], [] => some ()
  | s :: ss, x :: xs => if t.sortAt x = s then (itemsOf? t ss xs).map fun ys => (⟨x⟩, ys) else none
  | _, _ => none

def flagItems? (t : TermTable) (ss : List SmtSort) : List Nat → Option (Tm .bool × SlotItems ss)
  | f :: xs => if t.sortAt f = .bool then (itemsOf? t ss xs).map fun ys => (⟨f⟩, ys) else none
  | [] => none

/-- A slot's flag and its items through the branches and constructors `t` builds: the flag's value, and the items'
where the flag holds. -/
def slotK (dt : Nat) (ss : List SmtSort) (t : Tm (.dt dt)) : B (Slot ss) := fun st =>
  match h : st.get? t.id with
  | some (.ite _ c a b) =>
    have ha : a < t.id := TermTable.below h (by simp [NodeF.kids])
    have hb : b < t.id := TermTable.below h (by simp [NodeF.kids])
    match slotK dt ss ⟨a⟩ st with
    | ((fa, xa), st1) => match slotK dt ss ⟨b⟩ st1 with
      | ((fb, xb), st2) => match iteG ⟨c⟩ fa fb st2 with
        | (f, st3) => match pick (SlotItems.ite ⟨c⟩) fa fb xa xb st3 with
          | (x, st4) => ((f, x), st4)
  | some (.ctor _ k fs) =>
    match k == 0, flagItems? st ss fs.toList with
    | true, some r => (r, st)
    | _, _ => slotSels dt ss t st
  | _ => slotSels dt ss t st
termination_by t.id
where
  slotSels (dt : Nat) (ss : List SmtSort) (t : Tm (.dt dt)) : B (Slot ss) := do
    pure (← sel dt 0 0 t, ← SlotItems.sels dt 0 t ss 1)

end B

/-- The slots whose flag is not the literal `false`. -/
def liveSlots {ss : List SmtSort} (S : List (Slot ss)) : B (List (Slot ss)) := fun st =>
  (S.filter fun sl => !B.isFalse st sl.1, st)

/-- The `n` slots of the collection `lst` (datatype `d`, slots of datatype `dt`) read through the constructors it
builds. -/
def knownSlotsAll (d dt n : Nat) (ss : List SmtSort) (lst : Tm (.dt d)) : B (List (Slot ss)) :=
  B.mapL (fun i => do B.slotK dt ss (← B.selK d 0 i lst)) (List.range n)

/-- `knownSlotsAll`, the ones whose flag is the literal `false` left out. -/
def knownSlots (d dt n : Nat) (ss : List SmtSort) (lst : Tm (.dt d)) : B (List (Slot ss)) := do
  liveSlots (← knownSlotsAll d dt n ss lst)

/-- The `n` slots of the collection (datatype `dl`, slots of datatype `dt`) that constructor 0 of `r` (datatype `d`)
holds first, each flag also requiring that constructor, read as `knownSlots` reads. -/
def knownOkSlots (d dl dt n : Nat) (ss : List SmtSort) (r : Tm (.dt d)) : B (List (Slot ss)) := do
  let (g, lst) ← B.caseK (s := .dt dl) d 0 0 r
  liveSlots (← B.mapL (fun i => do
    let (f, xs) ← B.slotK dt ss (← B.selK dl 0 i lst)
    pure (← B.andK g f, xs)) (List.range n))

section
open TermTable
variable {st : TermTable} {M : SolverModel}

namespace B

theorem isFalse_den {t T : TermTable} (hle : t.Le T) {g : Tm .bool} (h : isFalse t g = true) (M : SolverModel) :
    T.den M g.id = .bool false := by
  simp only [isFalse, beq_iff_eq] at h
  exact litAt?_den hle h M

theorem paramAt_made {s : SmtSort} {as : List (Σ s, Tm s)} (has : st.AllValid as) (i : Nat) :
    Made st (paramAt (s := s) as i st) fun T r =>
      r.Valid T ∧ ∀ M, T.den M r.id = (M.at (T.dens M as)).params i := by
  have hcall : Made st ((do call (← param s i) as : B (Tm s)) st) fun T r =>
      r.Valid T ∧ ∀ M, T.den M r.id = (M.at (T.dens M as)).params i :=
    Made.bind' (B.param_made s i) fun p st1 h1 hp =>
      (B.call_made (hp _ (Le.refl _)).1 (has.le h1)).mono fun T r hT h =>
        ⟨h.1, fun M => by rw [h.2, (hp T ((B.call_made (hp _ (Le.refl _)).1 (has.le h1)).le.trans hT)).2]⟩
  unfold paramAt
  rcases hx : as[i]? with _ | ⟨s', x⟩
  · exact hcall
  · dsimp only
    split
    · rename_i hs
      subst hs
      refine Made.pure' fun T hT => ⟨(has _ (List.mem_of_getElem? hx)).le hT, fun M => ?_⟩
      have e : (T.dens M as)[i]? = some (T.den M x.id) := by simp [dens, hx]
      exact (SolverModel.at_params M e).symm
    · exact hcall

/-- `j` is `i` opened at `as` in `T`: a node of `i`'s sort whose value is `i`'s read at `as`. -/
def OpensAt (T : TermTable) (as : List (Σ s, Tm s)) (i j : Nat) : Prop :=
  j < T.size ∧ T.sortAt j = T.sortAt i ∧ ∀ M, T.den M j = T.den (M.at (T.dens M as)) i

/-- What `openId`'s memo holds of each entry: its id opened at `as` in every table that keeps `t`. -/
def MemoOk (t : TermTable) (as : List (Σ s, Tm s)) (m : SubstMemo) : Prop :=
  ∀ i j, m[i]? = some j → ∀ T, t.Le T → OpensAt T as i j

theorem MemoOk.le {t t' : TermTable} {as : List (Σ s, Tm s)} {m : SubstMemo} (h : MemoOk t as m) (hle : t.Le t') :
    MemoOk t' as m :=
  fun i j hm T hT => h i j hm T (hle.trans hT)

theorem memoOk_empty (t : TermTable) (as : List (Σ s, Tm s)) : MemoOk t as {} := by
  intro i j h; simp at h

theorem MemoOk.insert {t : TermTable} {as : List (Σ s, Tm s)} {m : SubstMemo} {i j : Nat} (hm : MemoOk t as m)
    (h : ∀ T, t.Le T → OpensAt T as i j) : MemoOk t as (m.insert i j) := by
  intro k j' hkj T hT
  rw [Std.HashMap.getElem?_insert] at hkj
  split at hkj
  · rename_i e; cases hkj; obtain rfl : i = k := eq_of_beq e; exact h T hT
  · exact hm k j' hkj T hT

theorem opensAt_sorts {T : TermTable} {as : List (Σ s, Tm s)} : {xs ys : List Nat} → Forall2 (OpensAt T as) xs ys →
    ys.map T.sortAt = xs.map T.sortAt ∧ ∀ y ∈ ys, y < T.size
  | [], [], _ => ⟨rfl, by simp⟩
  | _ :: _, _ :: _, ⟨h, hs⟩ => by
    have ih := opensAt_sorts hs
    simp only [List.map_cons, h.2.1, ih.1, List.mem_cons, forall_eq_or_imp]
    exact ⟨trivial, h.1, ih.2⟩

@[simp] theorem _root_.Tazuna.Smt.SolverModel.at_at (M : SolverModel) (v w : List Val) : (M.at v).at w = M.at w := rfl

@[simp] theorem _root_.Tazuna.Smt.SolverModel.sel_at (M : SolverModel) (v : List Val) : (M.at v).sel = M.sel := rfl

/-- A node other than a call or a parameter, its children replaced by ids whose values are theirs read at the
arguments `v`, gives what the node gives there. -/
theorem den_opens {T : TermTable} {n : Node} (hc : n.call? = none) (hp : ∀ s i, n ≠ .param s i) (M : SolverModel)
    (v : List Val) {ks : List Nat} (hl : ks.length = n.kids.length)
    (h : Forall2 (fun x y => T.den M y = T.den (M.at v) x) n.kids ks) :
    ((n.setKids ks hl).map fun j M' => T.den M' j).eval M = (n.map fun j M' => T.den M' j).eval (M.at v) := by
  have e : n.kids.map (T.den (M.at v)) = ks.map (T.den M) := Ir.forall2_map_eq _ _ (fun x y e => e.symm) h
  have hl' : (ks.map (T.den M)).length = n.kids.length := by simpa using hl
  rw [NodeF.eval_vals (NodeF.call?_setKids hc ks hl), NodeF.eval_vals hc]
  have hL : (n.setKids ks hl).map (fun k (_ : SolverModel) => T.den M k) =
      (n.setKids (ks.map (T.den M)) hl').map fun v (_ : SolverModel) => v := by
    rw [NodeF.map_setKids, NodeF.map_setKids]; simp [Function.comp_def]
  have hR : n.map (fun k (_ : SolverModel) => T.den (M.at v) k) =
      (n.setKids (ks.map (T.den M)) hl').map fun v (_ : SolverModel) => v := by
    rw [NodeF.map_eq_setKids, NodeF.map_setKids]
    exact NodeF.setKids_congr rfl (by rw [← e]; simp [Function.comp_def]) _ _
  have hp' : ∀ s i, n.setKids (ks.map (T.den M)) hl' ≠ .param s i := by
    intro s i e'; cases n <;> simp_all [NodeF.setKids]
  rw [hL, hR, NodeF.eval_at_const (NodeF.call?_setKids hc _ hl') hp']

theorem opens_call {n : Node} (h : opens n = true) : n.call? = none := by
  cases n <;> simp [opens] at h <;> rfl

theorem opens_param {n : Node} (h : opens n = true) : ∀ s i, n ≠ .param s i := by
  cases n <;> simp [opens] at h <;> simp

theorem openId_made {as : List (Σ s, Tm s)} (i : Nat) : ∀ {st : TermTable}, st.AllValid as → i < st.size →
    ∀ {m : SubstMemo}, MemoOk st as m →
    Made st (openId as i m st) fun T r => OpensAt T as i r.1 ∧ MemoOk T as r.2 := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro st has hi m hm
  have kids : ∀ (ks : List Nat) (hks : ∀ j ∈ ks, j < i) {st : TermTable}, st.AllValid as →
      (∀ j ∈ ks, j < st.size) → ∀ {m : SubstMemo}, MemoOk st as m →
      Made st (openKids as i ks hks m st) fun T r => Forall2 (OpensAt T as) ks r.1.1 ∧ MemoOk T as r.2 := by
    intro ks
    induction ks with
    | nil => intro _ st _ _ m hm; rw [openKids]; exact ⟨Le.refl _, fun T hT => ⟨trivial, hm.le hT⟩⟩
    | cons k ks ihk =>
      intro hks st has hlt m hm
      rw [openKids]; dsimp only
      have h1 := ih k (hks k List.mem_cons_self) has (hlt k List.mem_cons_self) hm
      generalize openId as k m st = r1 at h1
      obtain ⟨⟨r, m1⟩, st1⟩ := r1
      dsimp only at h1 ⊢
      have h2 := ihk (fun j hj => hks j (List.mem_cons_of_mem _ hj)) (has.le h1.le)
        (fun j hj => h1.le.lt (hlt j (List.mem_cons_of_mem _ hj))) (h1.here.2)
      generalize openKids as i ks _ m1 st1 = r2 at h2
      obtain ⟨⟨⟨rs, _⟩, m2⟩, st2⟩ := r2
      dsimp only at h2 ⊢
      have e1 := Made.le h1
      have e2 := Made.le h2
      exact ⟨e1.trans e2, fun T hT =>
        ⟨⟨(Made.at_ h1 ((Made.le h2).trans hT)).1, (Made.at_ h2 hT).1⟩, (Made.at_ h2 hT).2⟩⟩
  have lit : (∀ M M', st.den M i = st.den M' i) →
      Made st ((i, m), st) fun T r => OpensAt T as i r.fst ∧ MemoOk T as r.snd := fun hc =>
    ⟨Le.refl _, fun T hT => ⟨⟨hT.lt hi, rfl, fun M => by
      rw [den_le hT M hi, den_le hT _ hi]; exact hc _ _⟩, hm.le hT⟩⟩
  rw [openId]; dsimp only
  rcases hmi : m[i]? with _ | r
  · dsimp only
    split
    · rename_i s p hn
      have hsi : ∀ T, st.Le T → T.sortAt i = s := fun T hT => sortAt_get (hT _ _ hn)
      have h1 := paramAt_made (s := s) has p
      generalize paramAt (s := s) as p st = r1 at h1
      obtain ⟨r, st1⟩ := r1
      have e1 := Made.le h1
      have key : ∀ T, st1.Le T → OpensAt T as i r.id := fun T hT => by
        have hr := Made.at_ h1 hT
        refine ⟨hr.1.1, by rw [hr.1.2, hsi _ (e1.trans hT)], fun M => ?_⟩
        rw [hr.2 M, den_get (e1.trans hT _ _ hn)]
        rfl
      exact ⟨e1, fun T hT => ⟨key T hT, (hm.le (e1.trans hT)).insert fun T' hT' => key T' (hT.trans hT')⟩⟩
    · rename_i l hn
      exact lit fun M M' => by rw [den_get hn, den_get hn]; rfl
    · rename_i n _ _ hn
      have hsi : ∀ T, st.Le T → T.sortAt i = n.sort := fun T hT => sortAt_get (hT _ _ hn)
      split
      · rename_i hop
        have h1 := kids n.kids (fun j hj => below hn hj) has
          (fun j hj => by have := below hn hj; omega) hm
        generalize openKids as i n.kids _ m st = r1 at h1
        obtain ⟨⟨⟨ks, hl⟩, m1⟩, st1⟩ := r1
        dsimp only at h1 ⊢
        have hk := Made.here h1
        have hso := opensAt_sorts hk.1
        have hacc : st1.accepts (n.setKids ks hl) = true :=
          accepts_setKids (wants_sorts hn (Made.le h1)) hl hso.2 hso.1
        have h2 := TermTable.mkNode_made hacc
        generalize st1.mkNode (n.setKids ks hl) = r2 at h2
        obtain ⟨r, st2⟩ := r2
        have e1 := Made.le h1
        have e2 := Made.le h2
        have opn : ∀ T, st2.Le T → OpensAt T as i r.id := fun T hT => by
          have hr := Made.at_ h2 hT
          refine ⟨hr.1.1, by rw [hr.1.2, NodeF.sort_setKids, hsi T (e1.trans (e2.trans hT))], fun M => ?_⟩
          rw [hr.2 M, den_get (e1.trans (e2.trans hT) _ _ hn)]
          exact den_opens (opens_call hop) (opens_param hop) M _ hl
            (Ir.forall2_imp (fun x y h => h.2.2 M) (Made.at_ h1 (e2.trans hT)).1)
        refine ⟨e1.trans e2, fun T hT => ⟨opn T hT, ?_⟩⟩
        exact ((Made.at_ h1 (e2.trans hT)).2).insert fun T' hT' => opn T' (hT.trans hT')
      · have hv : (⟨i⟩ : Tm n.sort).Valid st := ⟨hi, hsi _ (Le.refl _)⟩
        have h1 := B.call_made hv has
        generalize call (s := n.sort) ⟨i⟩ as st = r1 at h1
        obtain ⟨r, st1⟩ := r1
        have e1 := Made.le h1
        have key : ∀ T, st1.Le T → OpensAt T as i r.id := fun T hT => by
          have hr := Made.at_ h1 hT
          exact ⟨hr.1.1, by rw [hr.1.2, hsi _ (e1.trans hT)], hr.2⟩
        exact ⟨e1, fun T hT => ⟨key T hT, (hm.le (e1.trans hT)).insert fun T' hT' => key T' (hT.trans hT')⟩⟩
    · rename_i hn; obtain ⟨n, hn'⟩ := get?_of_lt hi; rw [hn] at hn'; cases hn'
  · exact ⟨Le.refl _, fun T hT => ⟨hm i r hmi T hT, hm.le hT⟩⟩

theorem openCall_made {s : SmtSort} {t : Tm s} {as : List (Σ s, Tm s)} (ht : t.Valid st)
    (has : st.AllValid as) :
    Made st (openCall t as st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den (M.at (T.dens M as)) t.id := by
  unfold openCall
  have h1 := openId_made t.id has ht.1 (memoOk_empty st as)
  generalize openId as t.id {} st = r1 at h1
  obtain ⟨⟨r, m⟩, st1⟩ := r1
  dsimp only
  have e := Made.le h1
  exact ⟨e, fun T hT => by
    have hr := (Made.at_ h1 hT).1
    exact ⟨⟨hr.1, by rw [hr.2.1, (ht.le (e.trans hT)).2]⟩, hr.2.2⟩⟩

theorem openRes_made {s : SmtSort} (t : Tm s) : ∀ {st : TermTable}, t.Valid st →
    Made st (openRes t st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den M t.id := by
  obtain ⟨i⟩ := t
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro st ht
  have hi : i < st.size := ht.1
  have same : Made st ((⟨i⟩ : Tm s), st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den M i :=
    ⟨Le.refl _, fun T hT => ⟨ht.le hT, fun _ => rfl⟩⟩
  rw [openRes]
  split
  · rename_i s' b xs hn
    have hs : s' = s := by have := ht.2; rw [sortAt_get hn] at this; exact this
    subst hs
    have hw := wants_sorts hn (Le.refl _)
    have hbs : st.sortAt b = s' := hw (b, some s') (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) s' rfl
    have hlt : ∀ j ∈ b :: xs.toList, j < st.size := fun j hj => by
      have := below hn (by simpa [NodeF.kids] using hj); simp only at this; omega
    have has : st.AllValid (xs.toList.map fun x => ⟨st.sortAt x, ⟨x⟩⟩) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨hlt y (List.mem_cons_of_mem _ hy), rfl⟩
    refine (openCall_made ⟨hlt b List.mem_cons_self, hbs⟩ has).mono fun T r hT h => ⟨h.1, fun M => ?_⟩
    rw [h.2, den_get (((Made.le (openCall_made (s := s') ⟨hlt b List.mem_cons_self, hbs⟩ has)).trans hT) _ _ hn)]
    simp [NodeF.map, NodeF.eval, dens, List.map_map, Function.comp_def]
  · rename_i s' c a b hn
    obtain ⟨hc, ha, hb, hd⟩ := ite_node ht hn
    have hlt : ∀ j ∈ [c, a, b], j < i := fun j hj => below hn (by simpa [NodeF.kids] using hj)
    dsimp only
    have g1 := ih a (hlt a (by simp)) (st := st) ha
    generalize openRes (s := s) ⟨a⟩ st = r1 at g1
    obtain ⟨ra, st1⟩ := r1
    dsimp only
    have h1 := Made.le g1
    have hra := g1.2
    have g2 := ih b (hlt b (by simp)) (st := st1) (hb.le h1)
    generalize openRes (s := s) ⟨b⟩ st1 = r2 at g2
    obtain ⟨rb, st2⟩ := r2
    dsimp only
    have h2 := Made.le g2
    have hrb := g2.2
    have hc2 : (⟨c⟩ : Tm .bool).Valid st2 := hc.le (h1.trans h2)
    refine Made.of_le (h1.trans h2) <| (B.ite_made hc2 ((hra _ h2).1) (hrb _ (Le.refl _)).1).mono fun T r hT h =>
      ⟨h.1, fun M => ?_⟩
    have e3 := Made.le (B.ite_made hc2 ((hra _ h2).1) (hrb _ (Le.refl _)).1)
    rw [h.2, (hra T (h2.trans (e3.trans hT))).2, (hrb T (e3.trans hT)).2, hd T (h1.trans (h2.trans (e3.trans hT))) M]
  · exact same

theorem notK_made {a : Tm .bool} (ha : a.Valid st) :
    Made st (notK a st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool !(T.den M a.id).toBool := by
  unfold notK
  split
  · rename_i b hb
    exact (B.lit_made _).mono fun T r hT h => ⟨h.1, fun M => by
      rw [h.2, litAt?_den ((Made.le (B.lit_made (st := st) (!b))).trans hT) hb]; rfl⟩
  · exact B.not_made ha

theorem andK_made {a b : Tm .bool} (ha : a.Valid st) (hb : b.Valid st) :
    Made st (andK a b st) fun T r =>
      r.Valid T ∧ ∀ M, T.den M r.id = .bool ((T.den M a.id).toBool && (T.den M b.id).toBool) := by
  unfold andK
  have lit : ∀ v : Bool, (∀ T, st.Le T → ∀ M, ((T.den M a.id).toBool && (T.den M b.id).toBool) = v) →
      Made st (lit v st) fun T r =>
        r.Valid T ∧ ∀ M, T.den M r.id = .bool ((T.den M a.id).toBool && (T.den M b.id).toBool) := fun v hv =>
    (B.lit_made v).mono fun T r hT h => ⟨h.1, fun M => by
      rw [h.2, hv T ((Made.le (B.lit_made (st := st) v)).trans hT)]⟩
  split
  · rename_i h; exact lit false fun T hT M => by rw [litAt?_den hT h]; rfl
  · rename_i h _; exact lit false fun T hT M => by rw [litAt?_den hT h]; simp [Val.toBool, Lit.val]
  · rename_i h1 h2; exact lit true fun T hT M => by rw [litAt?_den hT h1, litAt?_den hT h2]; rfl
  · exact B.and_made ha hb

theorem orK_made {a b : Tm .bool} (ha : a.Valid st) (hb : b.Valid st) :
    Made st (orK a b st) fun T r =>
      r.Valid T ∧ ∀ M, T.den M r.id = .bool ((T.den M a.id).toBool || (T.den M b.id).toBool) := by
  unfold orK
  have lit : ∀ v : Bool, (∀ T, st.Le T → ∀ M, ((T.den M a.id).toBool || (T.den M b.id).toBool) = v) →
      Made st (lit v st) fun T r =>
        r.Valid T ∧ ∀ M, T.den M r.id = .bool ((T.den M a.id).toBool || (T.den M b.id).toBool) := fun v hv =>
    (B.lit_made v).mono fun T r hT h => ⟨h.1, fun M => by
      rw [h.2, hv T ((Made.le (B.lit_made (st := st) v)).trans hT)]⟩
  split
  · rename_i h; exact lit true fun T hT M => by rw [litAt?_den hT h]; rfl
  · rename_i h _; exact lit true fun T hT M => by rw [litAt?_den hT h]; simp [Val.toBool, Lit.val]
  · rename_i h1 h2; exact lit false fun T hT M => by rw [litAt?_den hT h1, litAt?_den hT h2]; rfl
  · exact B.or_made ha hb

end B

namespace G

variable {t : TermTable} {s : SmtSort}

theorem fieldIn?_spec {fs : Array Nat} {hfs : ∀ f ∈ fs, f < t.size} {j : Nat} {x : TmIn t s}
    (h : fieldIn? fs hfs j = some x) : fs[j]? = some x.id := by
  unfold fieldIn? at h
  split at h
  · rename_i f hf
    split at h
    · cases h; exact hf
    · cases h
  · cases h

theorem isK_den {d k : Nat} (a : TmIn t (.dt d)) (M : SolverModel) :
    (isK d k a).den M = .bool ((a.den M).is d k) := by
  unfold isK
  split
  · rename_i d' k' fs hn
    have hg := a.get?_id hn
    obtain rfl := B.ctor_dt a.valid hg
    rw [lit_den]
    simp only [TmIn.den, TermTable.den_get hg]
    simp [NodeF.map, NodeF.eval, Val.is]
  · exact is_den a M

theorem selF_den {d k j : Nat} (a : TmIn t (.dt d)) (M : SolverModel) :
    (selF d k j a : Grown t (TmIn · s)).den M = M.sel d k j (a.den M) := by
  unfold selF
  split
  · rename_i d' k' fs hn
    split
    · rename_i x hk hx
      have hg := a.get?_id hn
      obtain rfl := B.ctor_dt a.valid hg
      obtain rfl : k' = k := by simpa using hk
      have hj := fieldIn?_spec hx
      simp only [Grown.pure_den, TmIn.den]
      rw [TermTable.den_get hg]
      obtain ⟨hl, he⟩ := Array.getElem?_eq_some_iff.1 hj
      simp only [NodeF.map, NodeF.eval, Array.toList_map, List.map_map, Function.comp_def]
      rw [SolverModel.sel_self M (by simpa using hl)]
      simp [he]
    · exact sel_den a M
  · exact sel_den a M

end G

namespace B

theorem isK_made {d k : Nat} {a : Tm (.dt d)} (ha : a.Valid st) :
    Made st (isK d k a st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool ((T.den M a.id).is d k) :=
  B.typed_den (V := fun _ v => .bool (v.is d k)) ha fun M => G.isK_den _ M

theorem selF_made {s : SmtSort} {d k j : Nat} {a : Tm (.dt d)} (ha : a.Valid st) :
    Made st (selF (s := s) d k j a st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = M.sel d k j (T.den M a.id) :=
  B.typed_den (V := fun M v => M.sel d k j v) ha fun M => G.selF_den _ M


theorem iteG_made {c a b : Tm .bool} (hc : c.Valid st) (ha : a.Valid st) (hb : b.Valid st) :
    Made st (iteG c a b st) fun T r =>
      r.Valid T ∧ ∀ M, T.den M r.id = if (T.den M c.id).toBool then T.den M a.id else T.den M b.id := by
  unfold iteG
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    exact (B.lit_made _).mono fun T r hT h' => ⟨h'.1, fun M => by
      have e := (Made.le (B.lit_made (st := st) false)).trans hT
      rw [h'.2, isFalse_den e h.1, isFalse_den e h.2]; split <;> rfl⟩
  · exact B.ite_made hc ha hb

/-- `pick`'s result where its flag `if c then a else b` holds: the branch on `c`, read by any `D` that `mk` builds a
branch for. -/
theorem pick_made {α β : Type} {mk : α → α → B α} {c a b : Tm .bool} {x y : α} (D : TermTable → SolverModel → α → β)
    (V : TermTable → α → Prop)
    (hxy : ∀ T, st.Le T → V T x ∧ V T y)
    (hmk : Made st (mk x y st) fun T r =>
      V T r ∧ ∀ M, D T M r = if (T.den M c.id).toBool then D T M x else D T M y) :
    Made st (pick mk a b x y st) fun T r => V T r ∧ ∀ M,
      (if (T.den M c.id).toBool then T.den M a.id else T.den M b.id) = .bool true →
      D T M r = if (T.den M c.id).toBool then D T M x else D T M y := by
  unfold pick
  split
  · rename_i h
    refine Made.pure' fun T hT => ⟨(hxy T hT).1, fun M hg => ?_⟩
    split
    · rfl
    · rename_i hc; simp only [hc, Bool.false_eq_true, ite_false, isFalse_den hT h] at hg; cases hg
  · split
    · rename_i h
      refine Made.pure' fun T hT => ⟨(hxy T hT).2, fun M hg => ?_⟩
      split
      · rename_i hc; simp only [hc, ite_true, isFalse_den hT h] at hg; cases hg
      · rfl
    · exact hmk.mono fun T r _ h => ⟨h.1, fun M _ => h.2 M⟩

end B

namespace G

variable {t : TermTable} {s : SmtSort}

theorem iteG_den (c a b : TmIn t .bool) (M : SolverModel) :
    (iteG c a b).den M = if (c.den M).toBool then a.den M else b.den M := by
  unfold iteG
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    have ea : a.den M = .bool false := B.isFalse_den (TermTable.Le.refl _) h.1 M
    have eb : b.den M = .bool false := B.isFalse_den (TermTable.Le.refl _) h.2 M
    rw [lit_den, ea, eb]
    split <;> rfl
  · exact ite_den c a b M

theorem pick_den (c a b : TmIn t .bool) (x y : TmIn t s) (M : SolverModel)
    (hg : (if (c.den M).toBool then a.den M else b.den M) = .bool true) :
    (pick c a b x y).den M = if (c.den M).toBool then x.den M else y.den M := by
  unfold pick
  split
  · rename_i h
    have eb : b.den M = .bool false := B.isFalse_den (TermTable.Le.refl _) h M
    split
    · rfl
    · rename_i hc; simp only [hc, Bool.false_eq_true, ite_false, eb] at hg; cases hg
  · split
    · rename_i _ h
      have ea : a.den M = .bool false := B.isFalse_den (TermTable.Le.refl _) h M
      split
      · rename_i hc; simp only [hc, ite_true, ea] at hg; cases hg
      · rfl
    · exact ite_den c x y M

theorem selK_den {d k j : Nat} (x : TmIn t (.dt d)) (M : SolverModel) :
    (selK d k j x : Grown t (TmIn · s)).den M = M.sel d k j (x.den M) := by
  obtain ⟨i, hv⟩ := x
  induction i using Nat.strongRecOn generalizing t with
  | _ i ih =>
  have ih' : ∀ {t : TermTable} (y : TmIn t (.dt d)), y.id < i →
      (selK d k j y : Grown t (TmIn · s)).den M = M.sel d k j (y.den M) := fun y hy => by
    obtain ⟨b, hb⟩ := y; exact ih b hy hb
  rw [selK]
  split
  · rename_i c a b h
    have hk := TmIn.ite_kids h
    have ea : (selK d k j (⟨a, hk.1.2.1⟩ : TmIn t _) : Grown t (TmIn · s)).den M = M.sel d k j (t.den M a) :=
      ih' _ hk.2.1.2.1
    have eb : ∀ {t' : TermTable} (h1 : t.Le t'),
        (selK d k j ((⟨b, hk.1.2.2⟩ : TmIn t _).lift h1) : Grown t' (TmIn · s)).den M = M.sel d k j (t.den M b) :=
      fun h1 => (ih' ((⟨b, hk.1.2.2⟩ : TmIn t _).lift h1) hk.2.1.2.2).trans (by rw [TmIn.den_lift]; rfl)
    simp only [Grown.bind_den, ite_den, TmIn.den_lift, Grown.val_den, ea, eb, hk.2.2 M]
    simp only [TmIn.den]
    split <;> simp_all
  · exact selF_den _ M

theorem testK_den {d k : Nat} (x : TmIn t (.dt d)) (M : SolverModel) :
    (testK d k x).den M = .bool ((x.den M).is d k) := by
  obtain ⟨i, hv⟩ := x
  induction i using Nat.strongRecOn generalizing t with
  | _ i ih =>
  have ih' : ∀ {t : TermTable} (y : TmIn t (.dt d)), y.id < i →
      (testK d k y).den M = .bool ((y.den M).is d k) := fun y hy => by
    obtain ⟨b, hb⟩ := y; exact ih b hy hb
  rw [testK]
  split
  · rename_i c a b h
    have hk := TmIn.ite_kids h
    have ea : (testK d k (⟨a, hk.1.2.1⟩ : TmIn t _) : Grown t (TmIn · .bool)).den M = .bool ((t.den M a).is d k) :=
      ih' _ hk.2.1.2.1
    have eb : ∀ {t' : TermTable} (h1 : t.Le t'),
        (testK d k ((⟨b, hk.1.2.2⟩ : TmIn t _).lift h1) : Grown t' (TmIn · .bool)).den M = .bool ((t.den M b).is d k) :=
      fun h1 => (ih' ((⟨b, hk.1.2.2⟩ : TmIn t _).lift h1) hk.2.1.2.2).trans (by rw [TmIn.den_lift]; rfl)
    simp only [Grown.bind_den, iteG_den, TmIn.den_lift, Grown.val_den, ea, eb, hk.2.2 M]
    simp only [TmIn.den]
    split <;> simp_all
  · exact isK_den _ M

/-- `caseK`'s claim on what it built from a handle whose value is `v`: its flag is the tester's value, and where the
flag holds its value is the selector's. -/
def CaseIn (M : SolverModel) (d k j : Nat) (v : Val) {t' : TermTable} (r : TmIn t' .bool × TmIn t' s) : Prop :=
  r.1.den M = .bool (v.is d k) ∧ (r.1.den M = .bool true → r.2.den M = M.sel d k j v)

theorem caseK_sat {d k j : Nat} (x : TmIn t (.dt d)) (M : SolverModel) :
    (caseK (s := s) d k j x).Sat (CaseIn M d k j (x.den M)) := by
  obtain ⟨i, hv⟩ := x
  induction i using Nat.strongRecOn generalizing t with
  | _ i ih =>
  have ih' : ∀ {t : TermTable} (y : TmIn t (.dt d)), y.id < i →
      (caseK (s := s) d k j y).Sat (CaseIn M d k j (y.den M)) := fun y hy => by
    obtain ⟨b, hb⟩ := y; exact ih b hy hb
  rw [caseK]
  split
  · rename_i c a b h
    have hk := TmIn.ite_kids h
    have ea := ih' (⟨a, hk.1.2.1⟩ : TmIn t _) hk.2.1.2.1
    have eb := ih' ((⟨b, hk.1.2.2⟩ : TmIn t _).lift (caseK (s := s) d k j ⟨a, hk.1.2.1⟩).le) hk.2.1.2.2
    simp only [Grown.Sat, CaseIn, TmIn.den_lift] at ea eb
    simp only [Grown.bind_sat]
    simp only [Grown.Sat, Grown.pure, CaseIn, TmIn.den_lift, Grown.val_den, iteG_den]
    rw [hk.2.2 M]
    refine ⟨?_, fun hg => ?_⟩
    · rw [ea.1, eb.1]; simp only [TmIn.den]; split <;> simp_all
    · rw [pick_den _ _ _ _ _ M (by simpa only [TmIn.den_lift] using hg)]
      simp only [TmIn.den_lift]
      simp only [TmIn.den] at hg ea eb ⊢
      split <;> rename_i hcv <;> simp only [hcv, ite_true, ite_false, Bool.false_eq_true] at hg ⊢
      · exact ea.2 hg
      · exact eb.2 hg
  · simp only [Grown.bind_sat]
    simp only [Grown.Sat, Grown.pure, CaseIn, TmIn.den_lift, Grown.val_den, isK_den, selF_den]
    exact ⟨trivial, fun _ => trivial⟩

end G

namespace B

theorem selK_made {s : SmtSort} {d k j : Nat} (t : Tm (.dt d)) : ∀ {st : TermTable}, t.Valid st →
    Made st (selK (s := s) d k j t st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = M.sel d k j (T.den M t.id) :=
  fun ht => B.typed_den (V := fun M v => M.sel d k j v) ht fun M => G.selK_den _ M

/-- `caseK`'s contract: its flag is the tester's value, and where it holds its value is the selector's. -/
def CaseOk {s : SmtSort} (T : TermTable) (M : SolverModel) (d k j : Nat) (t : Tm (.dt d)) (r : Tm .bool × Tm s) :
    Prop :=
  T.den M r.1.id = .bool ((T.den M t.id).is d k) ∧
    (T.den M r.1.id = .bool true → T.den M r.2.id = M.sel d k j (T.den M t.id))

theorem caseK_made {s : SmtSort} {d k j : Nat} (t : Tm (.dt d)) : ∀ {st : TermTable}, t.Valid st →
    Made st (caseK (s := s) d k j t st) fun T r => (r.1.Valid T ∧ r.2.Valid T) ∧ ∀ M, CaseOk T M d k j t r :=
  fun {st} ht => B.typed_made ht fun T hT => by
    have hle := (G.caseK (s := s) d k j ⟨t.id, ht⟩).le
    refine ⟨⟨(G.caseK (s := s) d k j _).val.1.valid.le hT, (G.caseK (s := s) d k j _).val.2.valid.le hT⟩,
      fun M => ?_⟩
    have e := G.caseK_sat (s := s) (k := k) (j := j) (⟨t.id, ht⟩ : TmIn st _) M
    simp only [Grown.Sat, G.CaseIn, TmIn.den] at e
    simp only [CaseOk, TmIn.tm, TermTable.den_le hT M (TmIn.id_lt _), TermTable.den_le (hle.trans hT) M ht.1]
    exact e

theorem testK_made {d k : Nat} (t : Tm (.dt d)) : ∀ {st : TermTable}, t.Valid st →
    Made st (testK d k t st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool ((T.den M t.id).is d k) :=
  fun ht => B.typed_den (V := fun _ v => .bool (v.is d k)) ht fun M => G.testK_den _ M


theorem itemsOf?_spec {t : TermTable} : (ss : List SmtSort) → (xs : List Nat) → {ys : SlotItems ss} →
    itemsOf? t ss xs = some ys → (∀ x ∈ xs, x < t.size) →
    xs.length = ss.length ∧ ys.Valid t ∧ ∀ T M, ys.dens T M = xs.map (T.den M)
  | [], [], _, h, _ => by cases h; exact ⟨rfl, trivial, fun _ _ => rfl⟩
  | s :: ss, x :: xs, ys, h, hl => by
    simp only [itemsOf?] at h
    split at h
    · rename_i hs
      obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      have ih := itemsOf?_spec ss xs hz fun y hy => hl y (List.mem_cons_of_mem _ hy)
      exact ⟨by simp [ih.1], ⟨⟨hl x List.mem_cons_self, hs⟩, ih.2.1⟩, fun T M => by
        simp [SlotItems.dens, ih.2.2 T M]⟩
    · cases h
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [itemsOf?] at h

/-- `slotK`'s contract: its flag is the slot's flag, and where it holds its items are the slot's. -/
def SlotOk {ss : List SmtSort} (T : TermTable) (M : SolverModel) (dt : Nat) (v : Val) (r : Slot ss) : Prop :=
  T.den M r.1.id = M.sel dt 0 0 v ∧
    (T.den M r.1.id = .bool true → r.2.dens T M = (List.range' 1 ss.length).map fun i => M.sel dt 0 i v)

theorem slotK_made {dt : Nat} {ss : List SmtSort} (t : Tm (.dt dt)) : ∀ {st : TermTable}, t.Valid st →
    Made st (slotK dt ss t st) fun T r => (r.1.Valid T ∧ r.2.Valid T) ∧ ∀ M, SlotOk T M dt (T.den M t.id) r := by
  obtain ⟨i⟩ := t
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro st ht
  have dflt : Made st (slotK.slotSels dt ss ⟨i⟩ st) fun T r => (r.1.Valid T ∧ r.2.Valid T) ∧ ∀ M, SlotOk T M dt (T.den M i) r :=
    Made.bind' (B.sel_made (s := .bool) (k := 0) (j := 0) ht) fun f st1 h1 hf =>
      Made.bind' (SlotItems.sels_made (k := 0) (ht.le h1) ss 1) fun xs st2 h2 hxs =>
        Made.pure' fun T hT => ⟨⟨(hf T (h2.trans hT)).1, (hxs T hT).1⟩, fun M =>
          ⟨(hf T (h2.trans hT)).2 M, fun _ => (hxs T hT).2 M⟩⟩
  rw [slotK]
  split
  · rename_i c a b hn
    · obtain ⟨hc, ha, hb, hd⟩ := ite_node ht hn
      dsimp only
      have g1 := ih a (below hn (by simp [NodeF.kids])) ha
      generalize slotK dt ss ⟨a⟩ st = r1 at g1
      obtain ⟨⟨fa, xa⟩, st1⟩ := r1
      dsimp only
      have h1 := Made.le g1
      have g2 := ih b (below hn (by simp [NodeF.kids])) (hb.le h1)
      generalize slotK dt ss ⟨b⟩ st1 = r2 at g2
      obtain ⟨⟨fb, xb⟩, st2⟩ := r2
      dsimp only
      have h2 := Made.le g2
      have va := (g1.2 _ h2).1
      have vb := (g2.2 _ (Le.refl _)).1
      have hc2 := hc.le (h1.trans h2)
      have g3 := iteG_made hc2 va.1 vb.1
      generalize iteG ⟨c⟩ fa fb st2 = r3 at g3
      obtain ⟨f, st3⟩ := r3
      dsimp only
      have h3 := Made.le g3
      have g4 := pick_made (mk := SlotItems.ite ⟨c⟩) (c := ⟨c⟩) (a := fa) (b := fb) (x := xa) (y := xb)
        (st := st3) (fun T M x => x.dens T M) (fun T x => x.Valid T)
        (fun T hT => ⟨va.2.le (h3.trans hT), vb.2.le (h3.trans hT)⟩)
        (SlotItems.ite_made (hc2.le h3) (va.2.le h3) (vb.2.le h3))
      generalize pick (SlotItems.ite ⟨c⟩) fa fb xa xb st3 = r4 at g4
      obtain ⟨x, st4⟩ := r4
      dsimp only
      have h4 := Made.le g4
      refine ⟨h1.trans (h2.trans (h3.trans h4)), fun T hT => ⟨⟨(g3.2 T (h4.trans hT)).1, (g4.2 T hT).1⟩, fun M => ?_⟩⟩
      have eg := (g3.2 T (h4.trans hT)).2 M
      have ea := (g1.2 T (h2.trans (h3.trans (h4.trans hT)))).2 M
      have eb := (g2.2 T (h3.trans (h4.trans hT))).2 M
      have et := hd T (h1.trans (h2.trans (h3.trans (h4.trans hT)))) M
      have ex := (g4.2 T hT).2 M
      simp only at eg ex
      refine ⟨?_, fun hg => ?_⟩
      · rw [eg, ea.1, eb.1, et]; split <;> rfl
      · rw [eg] at hg
        rw [ex hg, et]
        split <;> rename_i hcv <;> simp only [hcv, ite_true, ite_false, Bool.false_eq_true] at hg ⊢
        · exact ea.2 hg
        · exact eb.2 hg
  · rename_i d' k fs hn
    split
    · rename_i r hk hr
      obtain rfl : k = 0 := by simpa using hk
      rw [ctor_dt ht hn] at hn
      have hl : ∀ j ∈ fs.toList, j < st.size := fun j hj => by
        have h1 : j < i := below hn (by simpa [NodeF.kids] using hj)
        have h2 : i < st.size := ht.1
        omega
      generalize hfs : fs.toList = l at hr hl
      match l, hr, hl with
      | f :: xs, hr, hl =>
        simp only [flagItems?] at hr
        split at hr
        · rename_i hfb
          obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 hr
          obtain ⟨hlen, hv, hd⟩ := itemsOf?_spec ss xs hy fun y hy => hl y (List.mem_cons_of_mem _ hy)
          refine Made.pure' fun T hT => ⟨⟨(show (⟨f⟩ : Tm .bool).Valid st from
            ⟨hl f List.mem_cons_self, hfb⟩).le hT, hv.le hT⟩, fun M => ?_⟩
          have et : T.den M i = .ctor dt 0 (T.den M f :: xs.map (T.den M)) := by
            rw [den_get (hT _ _ hn)]; simp [NodeF.map, NodeF.eval, hfs]
          simp only [SlotOk, et]
          refine ⟨by simp, fun _ => ?_⟩
          rw [hd T M, sels_ctor M 1 ss.length (by simp [hlen]; omega)]
          simp
        · cases hr
    · exact dflt
  · exact dflt

/-- The slot `sl` reads the slot value `p`: its flag's value is `p.1`, and where that holds its items' are `p.2`. -/
def SlotReads {ss : List SmtSort} (T : TermTable) (M : SolverModel) (p : Bool × List Val) (sl : Slot ss) : Prop :=
  T.den M sl.1.id = .bool p.1 ∧ (p.1 = true → sl.2.dens T M = p.2)

end B

theorem toBool_eq_true {v : Val} (h : v.toBool = true) : v = .bool true := by
  cases v <;> simp_all [Val.toBool]

theorem slotReads_den {ss : List SmtSort} {T : TermTable} {M : SolverModel} : {sv : List (Bool × List Val)} →
    {S : List (Slot ss)} → Forall2 (B.SlotReads T M) sv S → ∃ sv', SlotsDen T M S sv' ∧ occupied sv' = occupied sv
  | [], [], _ => ⟨[], trivial, rfl⟩
  | (b, vs) :: sv, (f, xs) :: S, ⟨⟨hf, hx⟩, h⟩ => by
    obtain ⟨sv', h1, h2⟩ := slotReads_den h
    refine ⟨(b, xs.dens T M) :: sv', ⟨hf, rfl, h1⟩, ?_⟩
    cases b
    · simpa [occupied] using h2
    · simp only [occupied, List.filterMap_cons, ite_true, hx rfl] at h2 ⊢
      rw [h2]

theorem slotReads_live {ss : List SmtSort} {t T : TermTable} (hle : t.Le T) {M : SolverModel} :
    {sv : List (Bool × List Val)} → {S : List (Slot ss)} → Forall2 (B.SlotReads T M) sv S →
    ∃ sv', SlotsDen T M (S.filter fun sl => !B.isFalse t sl.1) sv' ∧ occupied sv' = occupied sv
  | [], [], _ => ⟨[], trivial, rfl⟩
  | (b, vs) :: sv, (f, xs) :: S, ⟨⟨hf, hx⟩, h⟩ => by
    obtain ⟨sv', h1, h2⟩ := slotReads_live hle h
    rw [List.filter_cons]
    by_cases hl : B.isFalse t f = true
    · simp only [hl, Bool.not_true, Bool.false_eq_true, ite_false]
      have : b = false := by have := hf.symm.trans (B.isFalse_den hle hl M); cases this; rfl
      subst this
      exact ⟨sv', h1, by simpa [occupied] using h2⟩
    · simp only [hl, Bool.not_false, ite_true]
      refine ⟨(b, xs.dens T M) :: sv', ⟨hf, rfl, h1⟩, ?_⟩
      cases b
      · simpa [occupied] using h2
      · simp only [occupied, List.filterMap_cons, ite_true, hx rfl] at h2 ⊢
        rw [h2]

theorem SlotsDen.holds2 {ss : List SmtSort} {T : TermTable} {M : SolverModel} {α : Type} {E : α → List Val → Prop}
    {ys : List α} {S : List (Slot ss)} {sv : List (Bool × List Val)}
    (h : ∃ sv', SlotsDen T M S sv' ∧ occupied sv' = occupied sv) (hh : Holds2 E ys sv) :
    ∃ sv', SlotsDen T M S sv' ∧ Holds2 E ys sv' := by
  obtain ⟨sv', h1, h2⟩ := h
  exact ⟨sv', h1, by unfold Holds2 at hh ⊢; rw [h2]; exact hh⟩

theorem forall2_range' {α β : Type} {Q : Nat → β → Prop} {R : α → β → Prop} :
    (k : Nat) → (sv : List α) → {S : List β} → Forall2 Q (List.range' k sv.length) S →
    (∀ i (h : i < sv.length) y, Q (k + i) y → R sv[i] y) → Forall2 R sv S
  | _, [], [], _, _ => trivial
  | k, a :: sv, y :: S, ⟨hq, h⟩, hr =>
    ⟨hr 0 (by simp) y (by simpa using hq), forall2_range' (k + 1) sv h fun i hi y hy => by
      have h' := hr (i + 1) (by simp; omega) y (by rw [show k + (i + 1) = k + 1 + i by omega]; exact hy)
      rwa [List.getElem_cons_succ] at h'⟩
  | _, [], _ :: _, h, _ | _, _ :: _, [], h, _ => h.elim

/-- Slots read from a collection of value `slotsVal d dt sv` read `sv`. -/
theorem slotReads_of {T : TermTable} {M : SolverModel} {d dt : Nat} {ss : List SmtSort} {v : Val}
    {sv : List (Bool × List Val)} (hv : v = slotsVal d dt sv) (hw : ∀ p ∈ sv, p.2.length = ss.length)
    {S : List (Slot ss)} (h : Forall2 (fun i sl => B.SlotOk T M dt (M.sel d 0 i v) sl) (List.range sv.length) S) :
    Forall2 (B.SlotReads T M) sv S := by
  rw [List.range_eq_range'] at h
  refine forall2_range' 0 sv h fun i hi sl hs => ?_
  have e : M.sel d 0 (0 + i) v = .ctor dt 0 (.bool sv[i].1 :: sv[i].2) := by simp [hv, slotsVal, hi]
  rw [e] at hs
  refine ⟨by rw [hs.1]; simp, fun hb => ?_⟩
  rw [hs.2 (by rw [hs.1]; simp [hb]), sels_ctor M 1 ss.length (by simp [hw _ (List.getElem_mem hi)]; omega)]
  simp

theorem knownSlotsAll_made {d dt n : Nat} {ss : List SmtSort} {lst : Tm (.dt d)} (hl : lst.Valid st) :
    Made st (knownSlotsAll d dt n ss lst st) fun T S => SlotsValid T S ∧ S.length = n ∧ ∀ M sv,
      T.den M lst.id = slotsVal d dt sv → sv.length = n → (∀ p ∈ sv, p.2.length = ss.length) →
      Forall2 (B.SlotReads T M) sv S := by
  unfold knownSlotsAll
  refine (B.mapL_made (st0 := st) (P := fun i T sl => (sl.1.Valid T ∧ sl.2.Valid T) ∧
      ∀ M, B.SlotOk T M dt (M.sel d 0 i (T.den M lst.id)) sl) (Le.refl _) (List.range n)
    fun i _ st' h' => ?_).mono fun T S _ h => ⟨slotsValid_of_forall2 (fun _ _ h => h.1) h,
      by have := Ir.forall2_length h; simp at this; omega, fun M sv hv hn hw =>
        slotReads_of hv hw (by rw [hn]; exact Ir.forall2_imp (fun _ _ h => h.2 M) h)⟩
  refine Made.bind' (B.selK_made (s := .dt dt) (k := 0) (j := i) lst (hl.le h')) fun x st1 h1 hx => ?_
  exact (B.slotK_made x (hx _ (Le.refl _)).1).mono fun T sl hT hs => ⟨hs.1, fun M => by
    have := (hx T ((Made.le (B.slotK_made (ss := ss) x (hx _ (Le.refl _)).1)).trans hT)).2 M
    rw [← this]; exact hs.2 M⟩

theorem knownSlots_made {d dt n : Nat} {ss : List SmtSort} {lst : Tm (.dt d)} (hl : lst.Valid st) :
    Made st (knownSlots d dt n ss lst st) fun T S => SlotsValid T S ∧ ∀ M sv,
      T.den M lst.id = slotsVal d dt sv → sv.length = n → (∀ p ∈ sv, p.2.length = ss.length) →
      ∃ sv', SlotsDen T M S sv' ∧ occupied sv' = occupied sv := by
  unfold knownSlots
  refine Made.bind' (knownSlotsAll_made hl) fun S st1 h1 hS => ?_
  refine Made.pure' fun T hT => ⟨fun sl hsl => (hS T hT).1 sl (List.mem_filter.1 hsl).1, fun M sv hv hn hw =>
    slotReads_live hT ((hS T hT).2.2 M sv hv hn hw)⟩

theorem knownOkSlots_made {d dl dt n : Nat} {ss : List SmtSort} {r : Tm (.dt d)} (hr : r.Valid st) :
    Made st (knownOkSlots d dl dt n ss r st) fun T S => SlotsValid T S ∧ ∀ M,
      ((T.den M r.id).is d 0 = false → ∃ sv', SlotsDen T M S sv' ∧ occupied sv' = []) ∧
      ∀ sv, M.sel d 0 0 (T.den M r.id) = slotsVal dl dt sv → sv.length = n → (∀ p ∈ sv, p.2.length = ss.length) →
        ((T.den M r.id).is d 0 = true → ∃ sv', SlotsDen T M S sv' ∧ occupied sv' = occupied sv) := by
  unfold knownOkSlots
  refine Made.bind' (B.caseK_made (s := .dt dl) (k := 0) (j := 0) r hr) fun gl st1 h1 hgl => ?_
  obtain ⟨g, lst⟩ := gl
  dsimp only
  have vg := (hgl _ (Le.refl _)).1
  refine Made.bind' (B.mapL_made (st0 := st1) (P := fun i T sl => (sl.1.Valid T ∧ sl.2.Valid T) ∧ ∀ M,
      (T.den M g.id = .bool false → T.den M sl.1.id = .bool false) ∧
      (T.den M g.id = .bool true → T.den M sl.1.id = .bool (M.sel dt 0 0 (M.sel dl 0 i (T.den M lst.id))).toBool ∧
        (T.den M sl.1.id = .bool true → sl.2.dens T M =
          (List.range' 1 ss.length).map fun j => M.sel dt 0 j (M.sel dl 0 i (T.den M lst.id)))))
    (Le.refl _) (List.range n) fun i _ st' h' => ?_) fun S st2 h2 hS => ?_
  · refine Made.bind' (B.selK_made (s := .dt dt) (k := 0) (j := i) lst (vg.2.le h')) fun x st3 h3 hx => ?_
    refine Made.bind' (B.slotK_made (ss := ss) x (hx _ (Le.refl _)).1) fun fx st4 h4 hfx => ?_
    obtain ⟨f, xs⟩ := fx
    dsimp only
    have vf := (hfx _ (Le.refl _)).1
    refine Made.bind' (B.andK_made (vg.1.le (h'.trans (h3.trans h4))) vf.1) fun a st5 h5 ha => ?_
    refine Made.pure' fun T hT => ⟨⟨(ha T hT).1, vf.2.le (h5.trans hT)⟩, fun M => ?_⟩
    have ea := (ha T hT).2 M
    have ef := (hfx T (h5.trans hT)).2 M
    have ex := (hx T (h4.trans (h5.trans hT))).2 M
    refine ⟨fun hg => by rw [ea, hg]; rfl, fun hg => ?_⟩
    have e1 : T.den M a.id = .bool (M.sel dt 0 0 (M.sel dl 0 i (T.den M lst.id))).toBool := by
      rw [ea, hg, ef.1, ex]; rfl
    refine ⟨e1, fun hb => ?_⟩
    rw [ef.2 (by
      rw [e1] at hb
      rw [ef.1, ex]
      cases hv : M.sel dt 0 0 (M.sel dl 0 i (T.den M lst.id)) <;> simp_all [Val.toBool]), ex]
  · refine Made.pure' fun T hT => ⟨fun sl hsl => by
      obtain ⟨i, -, h⟩ := Ir.forall2_mem_right (hS T hT) sl (List.mem_filter.1 hsl).1
      exact h.1, fun M => ?_⟩
    have hP := hS T hT
    have hc := (hgl T (h2.trans hT)).2 M
    have hn := Ir.forall2_length hP
    simp only [List.length_range] at hn
    refine ⟨fun hf => ?_, fun sv hv hl hw ht => ?_⟩
    · have hg : T.den M g.id = .bool false := by rw [hc.1, hf]
      have hR : Forall2 (B.SlotReads T M) (List.replicate n (false, ([] : List Val))) S := by
        rw [List.range_eq_range'] at hP
        refine forall2_range' 0 _ (by simpa using hP) fun i hi sl h => ⟨?_, fun h => by simp at h⟩
        simpa using (h.2 M).1 hg
      obtain ⟨sv', h1, h2⟩ := slotReads_live hT hR
      exact ⟨sv', h1, by rw [h2]; exact occupied_empty [] n⟩
    · have hg : T.den M g.id = .bool true := by rw [hc.1, ht]
      have hlst : T.den M lst.id = slotsVal dl dt sv := by rw [hc.2 hg]; exact hv
      have hR : Forall2 (B.SlotReads T M) sv S := by
        rw [List.range_eq_range', ← hl] at hP
        refine forall2_range' 0 sv hP fun i hi sl h => ?_
        have e : M.sel dl 0 (0 + i) (T.den M lst.id) = .ctor dt 0 (.bool sv[i].1 :: sv[i].2) := by
          simp [hlst, slotsVal, hi]
        obtain ⟨h1, h2⟩ := (h.2 M).2 hg
        rw [e] at h1 h2
        refine ⟨by rw [h1]; simp [Val.toBool], fun hb => ?_⟩
        rw [h2 (by rw [h1]; simp [Val.toBool, hb]), sels_ctor M 1 ss.length
          (by simp [hw _ (List.getElem_mem hi)]; omega)]
        simp
      exact slotReads_live hT hR

end

end Tazuna.Smt
