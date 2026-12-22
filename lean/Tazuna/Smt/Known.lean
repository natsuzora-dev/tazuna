import Tazuna.Smt.Slots

namespace Tazuna.Smt

open Tazuna.Ir (Forall2 forall2_append)

/-! A handler's body is a term the encoder built: its branches (`ite`) and constructors are in the open. Called at
arguments with those parts built at the call (`G.openCall`), the result shows which constructor each branch builds,
and a field read of it needs no solver: GHC's case-of-known-constructor and its constructed-product-result split. A
read across branches keeps one value per branch, each under its branch's condition, and drops a branch that builds
another constructor: Rosette's symbolic unions. So each event slot of a step holds the constructor its handler
builds, and a slot whose flag is the literal `false` is left out. -/

namespace B

/-- Whether the node at `g` is the literal `false`. -/
def isFalse (t : TermTable) (g : Tm .bool) : Bool := t.litAt? g.id == some (.bool false)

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

def selK {s : SmtSort} (d k j : Nat) (t : Tm (.dt d)) : B (Tm s) := B.typed t (G.selK d k j) TmIn.tm (sel d k j t)

def caseK {s : SmtSort} (d k j : Nat) (t : Tm (.dt d)) : B (Tm .bool × Tm s) :=
  B.typed t (G.caseK d k j) (fun r => (r.1.tm, r.2.tm)) (do pure (← is d k t, ← sel d k j t))

end B

namespace G

variable {t : TermTable}

/-! The folds: each builds its operation, or the value where an operand is a literal that decides it. -/

def notK (a : TmIn t .bool) : Grown t (TmIn · .bool) :=
  match a.node.lit? with
  | some (.bool b) => lit (!b)
  | _ => not a

def andK (a b : TmIn t .bool) : Grown t (TmIn · .bool) :=
  match a.node.lit?, b.node.lit? with
  | some (.bool false), _ | _, some (.bool false) => lit false
  | some (.bool true), some (.bool true) => lit true
  | _, _ => and a b

def orK (a b : TmIn t .bool) : Grown t (TmIn · .bool) :=
  match a.node.lit?, b.node.lit? with
  | some (.bool true), _ | _, some (.bool true) => lit true
  | some (.bool false), some (.bool false) => lit false
  | _, _ => or a b

end G

namespace G

variable {t : TermTable} {ss : List SmtSort}

/-- The children `xs` of a node of `t` as items of the sorts `ss`, where they have them. -/
def itemsIn? (t : TermTable) : (ss : List SmtSort) → (xs : List Nat) → (∀ x ∈ xs, x < t.size) → Option (ItemsIn t ss)
  | [], [], _ => some ⟨(), trivial⟩
  | s :: ss, x :: xs, h =>
    if hs : t.sortAt x = s then
      (itemsIn? t ss xs fun y hy => h y (List.mem_cons_of_mem _ hy)).map fun ys =>
        ⟨(⟨x⟩, ys.items), ⟨h x List.mem_cons_self, hs⟩, ys.valid⟩
    else none
  | _, _, _ => none

/-- The children `xs` of a node of `t` as a slot's flag and items, where they have their sorts. -/
def flagItemsIn? (t : TermTable) (ss : List SmtSort) : (xs : List Nat) → (∀ x ∈ xs, x < t.size) → Option (SlotIn t ss)
  | f :: xs, h =>
    if hf : t.sortAt f = .bool then
      (itemsIn? t ss xs fun y hy => h y (List.mem_cons_of_mem _ hy)).map fun ys =>
        ⟨⟨f, h f List.mem_cons_self, hf⟩, ys⟩
    else none
  | [], _ => none

/-- `pick` for items. -/
def pickItems (c a b : TmIn t .bool) (x y : ItemsIn t ss) : Grown t (ItemsIn · ss) :=
  if B.isFalse t b.tm then .pure x else if B.isFalse t a.tm then .pure y else itemsIte c x y

/-- The slot `x` holds, read by its selectors. -/
def slotSels (dt : Nat) (ss : List SmtSort) (x : TmIn t (.dt dt)) : Grown t (SlotIn · ss) :=
  (sel dt 0 0 x).bind fun h1 f => (sels dt 0 (x.lift h1) ss 1).bind fun h2 xs => .pure ⟨f.lift h2, xs⟩

/-- A slot's flag and its items through the branches and constructors `x` builds: the flag's value, and the items'
where the flag holds. -/
def slotK (dt : Nat) (ss : List SmtSort) {t : TermTable} (x : TmIn t (.dt dt)) : Grown t (SlotIn · ss) :=
  match h : x.node with
  | .ite _ c a b =>
    have hk := TmIn.ite_kids h
    (slotK dt ss ⟨a, hk.1.2.1⟩).bind fun h1 ra =>
    (slotK dt ss ((⟨b, hk.1.2.2⟩ : TmIn t _).lift h1)).bind fun h2 rb =>
    let c := ((⟨c, hk.1.1⟩ : TmIn t .bool).lift h1).lift h2
    let fa := ra.flag.lift h2
    let xa := ra.items.lift h2
    (iteG c fa rb.flag).bind fun h3 f =>
    (pickItems (c.lift h3) (fa.lift h3) (rb.flag.lift h3) (xa.lift h3) (rb.items.lift h3)).bind fun h4 xs =>
    .pure ⟨f.lift h4, xs⟩
  | .ctor _ k fs =>
    match k == 0, flagItemsIn? t ss fs.toList (fun f hf => TmIn.kid_lt h (by simpa [NodeF.kids] using hf)) with
    | true, some r => .pure r
    | _, _ => slotSels dt ss x
  | _ => slotSels dt ss x
termination_by x.id
decreasing_by all_goals (try simp only [TmIn.lift_id]); have := hk.2.1; omega

end G

namespace B

def slotK (dt : Nat) (ss : List SmtSort) (t : Tm (.dt dt)) : B (Slot ss) :=
  B.typed t (G.slotK dt ss) SlotIn.slot (do pure (← sel dt 0 0 t, ← SlotItems.sels dt 0 t ss 1))

end B

/-- `G.andK` for handles not typed by their table yet. -/
def B.andK (a b : Tm .bool) : B (Tm .bool) := B.typed₂ a b G.andK TmIn.tm (and a b)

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

/-- `j` is `i` opened at `as` in `T`: a node of `i`'s sort whose value is `i`'s read at `as`. -/
def OpensAt (T : TermTable) (as : List (Σ s, Tm s)) (i j : Nat) : Prop :=
  j < T.size ∧ T.sortAt j = T.sortAt i ∧ ∀ M, T.den M j = T.den (M.at (T.dens M as)) i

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

end B

namespace TmIn

variable {t : TermTable} {σ : SmtSort}

/-- The parts of a handle whose node is a call: its body and arguments in `t`, and its value from theirs. -/
theorem call_kids {x : TmIn t σ} {s' : SmtSort} {b : Nat} {xs : Array Nat} (h : x.node = .call s' b xs) :
    (⟨b⟩ : Tm σ).Valid t ∧ t.AllValid (xs.toList.map fun y => ⟨t.sortAt y, ⟨y⟩⟩) ∧
      ∀ M, x.den M = t.den (M.at (t.dens M (xs.toList.map fun y => ⟨t.sortAt y, ⟨y⟩⟩))) b := by
  have hn := x.get?_id h
  have hs : s' = σ := by have := x.sortAt_id; rw [TermTable.sortAt_get hn] at this; exact this
  subst hs
  have hbs : t.sortAt b = s' :=
    TermTable.wants_sorts hn (TermTable.Le.refl _) (b, some s') (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) s' rfl
  have hlt : ∀ j ∈ b :: xs.toList, j < t.size := fun j hj =>
    Nat.lt_trans (TermTable.below hn (by simpa [NodeF.kids] using hj)) x.id_lt
  refine ⟨⟨hlt b List.mem_cons_self, hbs⟩, fun y hy => ?_, fun M => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact ⟨hlt z (List.mem_cons_of_mem _ hz), rfl⟩
  · simp only [TmIn.den]
    rw [TermTable.den_get hn]
    simp [NodeF.map, NodeF.eval, TermTable.dens, List.map_map, Function.comp_def]

end TmIn

theorem TermTable.sortAt_node {t : TermTable} {i : Nat} (hi : i < t.size) : t.sortAt i = (t.node i hi).sort :=
  TermTable.sortAt_get (TermTable.get?_node hi)

/-- A child `p.1` that a node fitting at the end of `t` wants at sort `s` is a node of `s` in `t`. -/
theorem TermTable.valid_of_fits {t : TermTable} {n : Node} (h : Seg.Fits t.get? t.size n) {p : Nat × Option SmtSort}
    (hp : p ∈ n.wants) {s : SmtSort} (hs : p.2 = some s) : (⟨p.1⟩ : Tm s).Valid t := by
  refine ⟨h.below p.1 (NodeF.mem_wants hp), ?_⟩
  obtain ⟨m, hm, e⟩ := h.typed p hp s hs
  rw [TermTable.sortAt_get hm, e]

namespace G

variable {t : TermTable} {s : SmtSort}

theorem notK_den (a : TmIn t .bool) (M : SolverModel) : (notK a).den M = .bool !(a.den M).toBool := by
  unfold notK
  split
  · rename_i b h; rw [lit_den, TmIn.den_lit _ h]; rfl
  · exact not_den a M

theorem andK_den (a b : TmIn t .bool) (M : SolverModel) :
    (andK a b).den M = .bool ((a.den M).toBool && (b.den M).toBool) := by
  unfold andK
  split
  · rename_i h; rw [lit_den, TmIn.den_lit _ h]; rfl
  · rename_i h _; rw [lit_den, TmIn.den_lit _ h]; simp [Val.toBool, Lit.val]
  · rename_i h1 h2; rw [lit_den, TmIn.den_lit _ h1, TmIn.den_lit _ h2]; rfl
  · exact and_den a b M

theorem orK_den (a b : TmIn t .bool) (M : SolverModel) :
    (orK a b).den M = .bool ((a.den M).toBool || (b.den M).toBool) := by
  unfold orK
  split
  · rename_i h; rw [lit_den, TmIn.den_lit _ h]; rfl
  · rename_i h _; rw [lit_den, TmIn.den_lit _ h]; simp [Val.toBool, Lit.val]
  · rename_i h1 h2; rw [lit_den, TmIn.den_lit _ h1, TmIn.den_lit _ h2]; rfl
  · exact or_den a b M

/-- `j` is `i` opened at `as` in every table that keeps `t`. -/
def Opens (t : TermTable) (as : List (Σ s, Tm s)) (i j : Nat) : Prop := ∀ T, t.Le T → B.OpensAt T as i j

theorem Opens.le {t t' : TermTable} {as : List (Σ s, Tm s)} {i j : Nat} (o : Opens t as i j) (h : t.Le t') :
    Opens t' as i j :=
  fun T hT => o T (h.trans hT)

/-- Opened ids by the id they open, for one list of arguments. -/
abbrev SubstMemo (t : TermTable) (as : List (Σ s, Tm s)) := IdMemo Nat Nat (Opens t as)

@[inline] def SubstMemo.grow {t t' : TermTable} {as : List (Σ s, Tm s)} (m : SubstMemo t as) (h : t.Le t') :
    SubstMemo t' as :=
  m.weaken fun _ _ o => o.le h

/-- What opening `i` at `as` gives: the id that opens it, and the memo. -/
abbrev Opened (as : List (Σ s, Tm s)) (i : Nat) (t' : TermTable) := {j // Opens t' as i j} × SubstMemo t' as

/-- A handle built from `t` whose value is `i`'s read at `as` opens `i`. -/
theorem opens_of {t t' : TermTable} {as : ArgsIn t} {i : Nat} (hi : i < t.size) (hle : t.Le t') {s : SmtSort}
    (r : TmIn t' s) (hs : t.sortAt i = s) (hr : ∀ M, r.den M = t.den (M.at (t.dens M as.args)) i) :
    Opens t' as.args i r.id := fun T hT => by
  have hvi : (⟨i⟩ : Tm s).Valid t := ⟨hi, hs⟩
  refine ⟨(r.valid.le hT).1, by rw [(r.valid.le hT).2, (hvi.le (hle.trans hT)).2], fun M => ?_⟩
  rw [TermTable.den_le hT M r.id_lt, TermTable.den_le (hle.trans hT) _ hi,
    TermTable.dens_le (hle.trans hT) M as.valid]
  exact hr M

/-- A node whose value does not read the arguments opens itself. -/
theorem opens_self {as : ArgsIn t} {i : Nat} (hi : i < t.size)
    (h : ∀ M, t.den M i = t.den (M.at (t.dens M as.args)) i) : Opens t as.args i i :=
  opens_of (s := t.sortAt i) hi (.refl t) ⟨i, hi, rfl⟩ rfl h

/-- The node at `i` with its children replaced by ids that open them fits at the end of their table. -/
theorem rebuild_fits {t t1 : TermTable} {as : List (Σ s, Tm s)} {i : Nat} {n : Node} (hg : t.get? i = some n)
    (h1 : t.Le t1) {rs : List Nat} (hr : Forall2 (Opens t1 as) n.kids rs) (hl : rs.length = n.kids.length) :
    Seg.Fits t1.get? t1.size (n.setKids rs hl) :=
  have hso := B.opensAt_sorts (Ir.forall2_imp (fun _ _ o => o t1 (.refl _)) hr)
  TermTable.accepts_fits (TermTable.accepts_setKids (TermTable.wants_sorts hg h1) hl hso.2 hso.1)

/-- A node other than a call or a parameter, rebuilt on ids that open its children, opens it. -/
theorem opens_rebuild {t t1 t2 : TermTable} {as : ArgsIn t} {i : Nat} {n : Node} (hg : t.get? i = some n)
    (h1 : t.Le t1) (h2 : t1.Le t2) {rs : List Nat} (hr : Forall2 (Opens t1 as.args) n.kids rs)
    (hl : rs.length = n.kids.length) (hc : n.call? = none) (hp : ∀ s k, n ≠ .param s k)
    (x : TmIn t2 (n.setKids rs hl).sort) (hx : ∀ M, x.den M = ((n.setKids rs hl).map fun j M' => t1.den M' j).eval M) :
    Opens t2 as.args i x.id :=
  have hi := TermTable.get?_lt hg
  opens_of hi (h1.trans h2) x (by rw [NodeF.sort_setKids, TermTable.sortAt_get hg]) fun M => by
    rw [hx M, B.den_opens hc hp M _ hl (Ir.forall2_imp (fun _ _ o => (o t1 (.refl _)).2.2 M) hr),
      ← TermTable.den_get (h1 _ _ hg), TermTable.den_le h1 _ hi, TermTable.dens_le h1 M as.valid]

/-- The argument `i` of `as`, where it has sort `s`; else the parameter called at `as`. -/
def paramAt (as : ArgsIn t) (s : SmtSort) (i : Nat) : Grown t (TmIn · s) :=
  match h : as.args[i]? with
  | some ⟨s', x⟩ =>
    if hs : s' = s then .pure ⟨x.id, by subst hs; exact as.valid _ (List.mem_of_getElem? h)⟩
    else (param s i).bind fun h1 p => call p (as.lift h1)
  | none => (param s i).bind fun h1 p => call p (as.lift h1)

theorem paramAt_den (as : ArgsIn t) (s : SmtSort) (i : Nat) (M : SolverModel) :
    (paramAt as s i).den M = (M.at (t.dens M as.args)).params i := by
  have hcall : ((param (t := t) s i).bind fun h1 p => call p (as.lift h1)).den M =
      (M.at (t.dens M as.args)).params i := by
    simp only [Grown.bind_den, call_den, ArgsIn.lift_args, Grown.val_den, param_den,
      TermTable.dens_le (param (t := t) s i).le M as.valid]
  unfold paramAt
  split
  · rename_i s' x h
    split
    · rename_i hs
      subst hs
      have e : (t.dens M as.args)[i]? = some (t.den M x.id) := by simp [TermTable.dens, h]
      exact (SolverModel.at_params M e).symm
    · exact hcall
  · exact hcall

/-- The parameter at node `i`, read at `as`, recorded as opening `i`. -/
def openParam (as : ArgsIn t) (i : Nat) (hi : i < t.size) {s : SmtSort} {p : Nat} (hn : t.node i hi = .param s p)
    (m : SubstMemo t as.args) : Grown t (Opened as.args i) :=
  (paramAt as s p).bindSat (P := fun r => ∀ M, r.den M = (M.at (t.dens M as.args)).params p) (paramAt_den as s p)
    fun h1 r hr =>
      have o := opens_of hi h1 r (by rw [TermTable.sortAt_node hi, hn]; rfl) fun M => by
        rw [hr M, TermTable.den_node hi, hn]; rfl
      .pure (⟨r.id, o⟩, (m.grow h1).set i r.id o)

mutual
/-- The node `i` read at the arguments `as` with its branches and constructors built here: a parameter is its
argument, a literal is itself, and each other part is called at `as`. Each id is opened once (the memo). -/
def openId {t : TermTable} (as : ArgsIn t) (i : Nat) (hi : i < t.size) (m : SubstMemo t as.args) :
    Grown t (Opened as.args i) :=
  match m.find? i with
  | some ⟨j, o⟩ => .pure (⟨j, o⟩, m)
  | none =>
    let n := t.node i hi
    match hn : n with
    | .param .. => openParam as i hi hn m
    | .lit _ => .pure (⟨i, opens_self hi fun M => by rw [TermTable.den_node hi, TermTable.den_node hi, show t.node i hi = _ from hn]; rfl⟩, m)
    | .ite .. | .ctor .. =>
      (openKids as i hi n.kids (fun j hj => t.node_below hi hj) m).bind fun h1 r =>
        have hl := (Ir.forall2_length r.1.2).symm
        (node _ (rebuild_fits (TermTable.get?_node hi) h1 r.1.2 hl)).bindSat
          (P := fun x => ∀ M, x.den M = ((n.setKids r.1.1 hl).map fun j M' => _ ).eval M)
          (fun M => node_den M) fun h2 x hx =>
            have o := opens_rebuild (TermTable.get?_node hi) h1 h2 r.1.2 hl (by rw [show t.node i hi = _ from hn]; rfl) (fun _ _ e => by rw [show t.node i hi = _ from hn] at e; cases e) x hx
            .pure (⟨x.id, o⟩, (r.2.grow h2).set i x.id o)
    | _ =>
      (call ⟨i, hi, rfl⟩ as).bindSat (P := fun r => ∀ M, r.den M = t.den (M.at (t.dens M as.args)) i)
        (fun M => call_den _ as M) fun h1 r hr =>
          have o := opens_of hi h1 r rfl hr
          .pure (⟨r.id, o⟩, (m.grow h1).set i r.id o)
termination_by (i, 1, 0)
def openKids {t : TermTable} (as : ArgsIn t) (i : Nat) (hi : i < t.size) :
    (ks : List Nat) → (∀ j ∈ ks, j < i) → SubstMemo t as.args →
    Grown t fun t' => {rs : List Nat // Forall2 (Opens t' as.args) ks rs} × SubstMemo t' as.args
  | [], _, m => .pure (⟨[], trivial⟩, m)
  | k :: ks, h, m =>
    (openId as k (Nat.lt_trans (h k List.mem_cons_self) hi) m).bind fun h1 r =>
    (openKids (as.lift h1) i (h1.lt hi) ks (fun j hj => h j (List.mem_cons_of_mem _ hj)) r.2).bind fun h2 rs =>
    .pure (⟨r.1.1 :: rs.1.1, ⟨r.1.2.le h2, rs.1.2⟩⟩, rs.2)
termination_by ks => (i, 0, ks.length)
decreasing_by
  · exact Prod.Lex.left _ _ (h k List.mem_cons_self)
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))
end

/-- `body` read at `as`, with its branches and constructors built at the call. -/
def openCall (body : TmIn t s) (as : ArgsIn t) : Grown t (TmIn · s) :=
  (openId as body.id body.id_lt .empty).bind fun h1 r =>
    .pure ⟨r.1.1, (r.1.2 _ (.refl _)).1, by rw [(r.1.2 _ (.refl _)).2.1, (body.valid.le h1).2]⟩

theorem openCall_den (body : TmIn t s) (as : ArgsIn t) (M : SolverModel) :
    (openCall body as).den M = body.den (M.at (t.dens M as.args)) := by
  have o := (openId as body.id body.id_lt .empty).val.1.2 _ (.refl _)
  have hle := (openId as body.id body.id_lt .empty).le
  simp only [openCall, Grown.bind_den, Grown.pure_den, TmIn.den]
  rw [o.2.2 M, TermTable.den_le hle _ body.id_lt, TermTable.dens_le hle M as.valid]

/-- A handler's result with each call in it opened (`openCall`), through the branches an arm dispatch builds
between calls. -/
def openRes {t : TermTable} (x : TmIn t s) : Grown t (TmIn · s) :=
  match h : x.node with
  | .call _ b _ =>
    have hk := TmIn.call_kids h
    openCall ⟨b, hk.1⟩ ⟨_, hk.2.1⟩
  | .ite _ c a b =>
    have hk := TmIn.ite_kids h
    (openRes ⟨a, hk.1.2.1⟩).bind fun h1 ra =>
    (openRes ((⟨b, hk.1.2.2⟩ : TmIn t _).lift h1)).bind fun h2 rb =>
    ite (((⟨c, hk.1.1⟩ : TmIn t .bool).lift h1).lift h2) (ra.lift h2) rb
  | _ => .pure x
termination_by x.id
decreasing_by all_goals (try simp only [TmIn.lift_id]); have := hk.2.1; omega

theorem openRes_den (x : TmIn t s) (M : SolverModel) : (openRes x).den M = x.den M := by
  obtain ⟨i, hv⟩ := x
  induction i using Nat.strongRecOn generalizing t with
  | _ i ih =>
  have ih' : ∀ {t : TermTable} (y : TmIn t s), y.id < i → (openRes y).den M = y.den M := fun y hy => by
    obtain ⟨b, hb⟩ := y; exact ih b hy hb
  rw [openRes]
  split
  · rename_i s' b xs h
    rw [openCall_den, (TmIn.call_kids h).2.2 M]; rfl
  · rename_i c a b h
    have hk := TmIn.ite_kids h
    have ea : (openRes (⟨a, hk.1.2.1⟩ : TmIn t _)).den M = t.den M a := ih' _ hk.2.1.2.1
    have eb : ∀ {t' : TermTable} (h1 : t.Le t'),
        (openRes ((⟨b, hk.1.2.2⟩ : TmIn t _).lift h1)).den M = t.den M b :=
      fun h1 => (ih' ((⟨b, hk.1.2.2⟩ : TmIn t _).lift h1) hk.2.1.2.2).trans (by rw [TmIn.den_lift]; rfl)
    simp only [Grown.bind_den, ite_den, TmIn.den_lift, Grown.val_den, ea, eb, hk.2.2 M]
    simp only [TmIn.den]
    split <;> simp_all
  · rfl

end G

namespace B

def openRes {s : SmtSort} (t : Tm s) : B (Tm s) := B.typed t G.openRes TmIn.tm (pure t)

theorem openRes_made {s : SmtSort} (t : Tm s) : ∀ {st : TermTable}, t.Valid st →
    Made st (openRes t st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den M t.id :=
  fun ht => B.typed_den (V := fun _ v => v) ht fun M => G.openRes_den _ M

theorem andK_made {st : TermTable} {a b : Tm .bool} (ha : a.Valid st) (hb : b.Valid st) :
    Made st (andK a b st) fun T r =>
      r.Valid T ∧ ∀ M, T.den M r.id = .bool ((T.den M a.id).toBool && (T.den M b.id).toBool) :=
  B.typed₂_den (V := fun _ u v => .bool (u.toBool && v.toBool)) ha hb fun M => G.andK_den _ _ M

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

variable {ss : List SmtSort}

theorem itemsIn?_spec : (ss : List SmtSort) → (xs : List Nat) → (h : ∀ x ∈ xs, x < t.size) → {ys : ItemsIn t ss} →
    itemsIn? t ss xs h = some ys → xs.length = ss.length ∧ ∀ M, ys.dens M = xs.map (t.den M)
  | [], [], _, _, hy => by cases hy; exact ⟨rfl, fun _ => rfl⟩
  | s :: ss, x :: xs, h, ys, hy => by
    simp only [itemsIn?] at hy
    split at hy
    · obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
      have ih := itemsIn?_spec ss xs _ hz
      refine ⟨by simp [ih.1], fun M => ?_⟩
      have e := ih.2 M
      simp only [ItemsIn.dens, SlotItems.dens, List.map_cons] at e ⊢
      rw [e]
    · cases hy
  | [], _ :: _, _, _, hy | _ :: _, [], _, _, hy => by simp [itemsIn?] at hy

theorem flagItemsIn?_spec : {xs : List Nat} → {h : ∀ x ∈ xs, x < t.size} → {r : SlotIn t ss} →
    flagItemsIn? t ss xs h = some r →
    ∃ f ys, xs = f :: ys ∧ r.flag.id = f ∧ ys.length = ss.length ∧ ∀ M, r.items.dens M = ys.map (t.den M)
  | f :: xs, h, r, hr => by
    simp only [flagItemsIn?] at hr
    split at hr
    · obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨hl, hd⟩ := itemsIn?_spec ss xs _ hz
      exact ⟨f, xs, rfl, rfl, hl, hd⟩
    · cases hr
  | [], _, _, hr => by simp [flagItemsIn?] at hr

theorem pickItems_sat (c a b : TmIn t .bool) (x y : ItemsIn t ss) (M : SolverModel)
    (hg : (if (c.den M).toBool then a.den M else b.den M) = .bool true) :
    (pickItems c a b x y).Sat fun r => r.dens M = if (c.den M).toBool then x.dens M else y.dens M := by
  unfold pickItems
  split
  · rename_i h
    have eb : b.den M = .bool false := B.isFalse_den (TermTable.Le.refl _) h M
    show x.dens M = _
    split
    · rfl
    · rename_i hc; simp only [hc, Bool.false_eq_true, ite_false, eb] at hg; cases hg
  · split
    · rename_i _ h
      have ea : a.den M = .bool false := B.isFalse_den (TermTable.Le.refl _) h M
      show y.dens M = _
      split
      · rename_i hc; simp only [hc, ite_true, ea] at hg; cases hg
      · rfl
    · exact itemsIte_sat c M x y

/-- `slotK`'s claim on what it built from a handle whose value is `v`: its flag is the slot's flag, and where it holds
its items are the slot's. -/
def SlotSat (M : SolverModel) (dt : Nat) (v : Val) {t' : TermTable} (r : SlotIn t' ss) : Prop :=
  r.flag.den M = M.sel dt 0 0 v ∧
    (r.flag.den M = .bool true → r.items.dens M = (List.range' 1 ss.length).map fun i => M.sel dt 0 i v)

theorem slotSels_sat (dt : Nat) (x : TmIn t (.dt dt)) (M : SolverModel) :
    (slotSels dt ss x).Sat (SlotSat M dt (x.den M)) := by
  have hs := sels_sat dt 0 M (x.lift (sel (s := .bool) dt 0 0 x).le) ss 1
  simp only [Grown.Sat, TmIn.den_lift] at hs
  simp only [slotSels, Grown.bind_sat]
  simp only [Grown.Sat, Grown.pure, SlotSat, TmIn.den_lift, Grown.val_den, sel_den]
  exact ⟨trivial, fun _ => hs⟩

theorem slotK_sat (dt : Nat) (ss : List SmtSort) (x : TmIn t (.dt dt)) (M : SolverModel) :
    (slotK dt ss x).Sat (SlotSat M dt (x.den M)) := by
  obtain ⟨i, hv⟩ := x
  induction i using Nat.strongRecOn generalizing t with
  | _ i ih =>
  have ih' : ∀ {t : TermTable} (y : TmIn t (.dt dt)), y.id < i → (slotK dt ss y).Sat (SlotSat M dt (y.den M)) :=
    fun y hy => by obtain ⟨b, hb⟩ := y; exact ih b hy hb
  rw [slotK]
  split
  · rename_i c a b h
    have hk := TmIn.ite_kids h
    have ea := ih' (⟨a, hk.1.2.1⟩ : TmIn t _) hk.2.1.2.1
    have eb := ih' ((⟨b, hk.1.2.2⟩ : TmIn t _).lift (slotK dt ss ⟨a, hk.1.2.1⟩).le) hk.2.1.2.2
    simp only [Grown.Sat, SlotSat, TmIn.den_lift] at ea eb
    simp only [Grown.bind_sat]
    simp only [Grown.Sat, Grown.pure, SlotSat, TmIn.den_lift, Grown.val_den, iteG_den]
    rw [hk.2.2 M]
    refine ⟨?_, fun hg => ?_⟩
    · rw [ea.1, eb.1]; simp only [TmIn.den]; split <;> simp_all
    · refine Eq.trans (pickItems_sat _ _ _ _ _ M ?hg) ?rest
      case hg => simpa only [TmIn.den_lift] using hg
      simp only [TmIn.den_lift, ItemsIn.dens_lift]
      simp only [TmIn.den] at hg ea eb ⊢
      split <;> rename_i hcv <;> simp only [hcv, ite_true, ite_false, Bool.false_eq_true] at hg ⊢
      · exact ea.2 hg
      · exact eb.2 hg
  · rename_i d' k fs h
    split
    · rename_i r hk0 hr
      obtain rfl : k = 0 := by simpa using hk0
      have hg := TmIn.get?_id _ h
      obtain rfl := B.ctor_dt (a := ⟨i⟩) hv hg
      obtain ⟨f, ys, hfs, hf, hlen, hd⟩ := flagItemsIn?_spec hr
      have et : t.den M i = .ctor d' 0 (t.den M f :: ys.map (t.den M)) := by
        rw [TermTable.den_get hg]; simp [NodeF.map, NodeF.eval, hfs]
      simp only [Grown.Sat, Grown.pure, SlotSat, TmIn.den, hf, et]
      refine ⟨by simp, fun _ => ?_⟩
      rw [hd M, sels_ctor M 1 ss.length (by simp [hlen]; omega)]
      simp
    · exact slotSels_sat dt _ M
  · exact slotSels_sat dt _ M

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

theorem _root_.Tazuna.Smt.G.caseK_keeps {s : SmtSort} {d k j : Nat} {t : TermTable} (x : TmIn t (.dt d)) :
    (G.caseK (s := s) d k j x).Keeps fun X r => ∀ M, CaseOk X M d k j x.tm (r.1.tm, r.2.tm) := fun X hX M => by
  have hle := (G.caseK (s := s) d k j x).le
  have e := G.caseK_sat (s := s) (k := k) (j := j) x M
  simp only [Grown.Sat, G.CaseIn, TmIn.den] at e
  simp only [CaseOk, TmIn.tm, TermTable.den_le hX M (TmIn.id_lt _), TermTable.den_le (hle.trans hX) M x.valid.1]
  exact e

theorem _root_.Tazuna.Smt.G.selK_keeps {s : SmtSort} {d k j : Nat} {t : TermTable} (x : TmIn t (.dt d)) :
    (G.selK d k j x : Grown t (TmIn · s)).Keeps fun X r => ∀ M, X.den M r.id = M.sel d k j (X.den M x.id) := fun X hX M => by
  rw [TmIn.den_at _ hX, Grown.val_den, G.selK_den, TmIn.den_at x ((G.selK d k j x : Grown t (TmIn · s)).le.trans hX)]

theorem _root_.Tazuna.Smt.G.andK_keeps {t : TermTable} (a b : TmIn t .bool) : (G.andK a b).Keeps fun X r =>
    ∀ M, X.den M r.id = .bool ((X.den M a.id).toBool && (X.den M b.id).toBool) := fun X hX M => by
  have hle := (G.andK a b).le.trans hX
  rw [TmIn.den_at _ hX, Grown.val_den, G.andK_den, TmIn.den_at a hle, TmIn.den_at b hle]

theorem _root_.Tazuna.Smt.G.testK_keeps {d k : Nat} {t : TermTable} (x : TmIn t (.dt d)) :
    (G.testK d k x).Keeps fun X r => ∀ M, X.den M r.id = .bool ((X.den M x.id).is d k) := fun X hX M => by
  rw [TmIn.den_at _ hX, Grown.val_den, G.testK_den, TmIn.den_at x ((G.testK d k x).le.trans hX)]

theorem caseK_made {s : SmtSort} {d k j : Nat} (t : Tm (.dt d)) : ∀ {st : TermTable}, t.Valid st →
    Made st (caseK (s := s) d k j t st) fun T r => (r.1.Valid T ∧ r.2.Valid T) ∧ ∀ M, CaseOk T M d k j t r :=
  fun {st} ht => B.typed_made ht fun T hT =>
    ⟨⟨(G.caseK (s := s) d k j _).val.1.valid.le hT, (G.caseK (s := s) d k j _).val.2.valid.le hT⟩,
      G.caseK_keeps (⟨t.id, ht⟩ : TmIn st _) T hT⟩

/-- `slotK`'s contract: its flag is the slot's flag, and where it holds its items are the slot's. -/
def SlotOk {ss : List SmtSort} (T : TermTable) (M : SolverModel) (dt : Nat) (v : Val) (r : Slot ss) : Prop :=
  T.den M r.1.id = M.sel dt 0 0 v ∧
    (T.den M r.1.id = .bool true → r.2.dens T M = (List.range' 1 ss.length).map fun i => M.sel dt 0 i v)

theorem slotK_made {dt : Nat} {ss : List SmtSort} (t : Tm (.dt dt)) : ∀ {st : TermTable}, t.Valid st →
    Made st (slotK dt ss t st) fun T r => (r.1.Valid T ∧ r.2.Valid T) ∧ ∀ M, SlotOk T M dt (T.den M t.id) r :=
  fun {st} ht => B.typed_made ht fun T hT => by
    have hle := (G.slotK dt ss ⟨t.id, ht⟩).le
    refine ⟨⟨(G.slotK dt ss _).val.flag.valid.le hT, (G.slotK dt ss _).val.items.valid.le hT⟩, fun M => ?_⟩
    have e := G.slotK_sat dt ss (⟨t.id, ht⟩ : TmIn st _) M
    simp only [Grown.Sat, G.SlotSat, TmIn.den, ItemsIn.dens] at e
    simp only [SlotOk, SlotIn.slot, TmIn.tm, TermTable.den_le hT M (TmIn.id_lt _),
      TermTable.den_le (hle.trans hT) M ht.1, SlotItems.dens_le hT M (G.slotK dt ss _).val.items.valid]
    exact e

/-- The slot `sl` reads the slot value `p`: its flag's value is `p.1`, and where that holds its items' are `p.2`. -/
def SlotReads {ss : List SmtSort} (T : TermTable) (M : SolverModel) (p : Bool × List Val) (sl : Slot ss) : Prop :=
  T.den M sl.1.id = .bool p.1 ∧ (p.1 = true → sl.2.dens T M = p.2)

end B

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
