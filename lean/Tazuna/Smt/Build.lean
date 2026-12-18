import Tazuna.Smt.Intern

/-! Building terms through the table: `B` threads the table, and with it the interning bridge's memo for the trees
the encoder's lower layers still build, until they build here too and the memo goes (G1.10). A builder checks its
node as it runs; on handles valid in the table, which is all the encoder passes, the check holds, and each builder's
lemma says what its result means there. -/

namespace Tazuna.Smt

/-- How the encoder builds terms. -/
abbrev B := StateM Interning

namespace Tm

/-- `x` names a node of sort `s` in `t`. -/
def Valid {s : SmtSort} (t : TermTable) (x : Tm s) : Prop := x.id < t.size ∧ t.sortAt x.id = s

theorem Valid.le {s : SmtSort} {t t' : TermTable} {x : Tm s} (h : x.Valid t) (hle : t.Le t') : x.Valid t' :=
  ⟨hle.lt h.1, by rw [TermTable.sortAt_eq, TermTable.unfold_le hle h.1, ← TermTable.sortAt_eq]; exact h.2⟩

end Tm

namespace TermTable

/-- The tree at a handle, at the handle's sort. -/
noncomputable def tree (t : TermTable) {s : SmtSort} (x : Tm s) : Term s := Op.asSort s (t.unfold x.id)

/-- The assertion at `x` holds in `M`. -/
def Holds (t : TermTable) (M : SolverModel) (x : Tm .bool) : Prop := (t.den M x.id).toBool = true

theorem Holds.le {t t' : TermTable} (hle : t.Le t') {M : SolverModel} {x : Tm .bool} (hx : x.id < t.size) :
    t'.Holds M x ↔ t.Holds M x := by
  simp only [Holds, den_le hle M hx]

theorem tree_denote {t : TermTable} {s : SmtSort} {x : Tm s} (hx : x.Valid t) (M : SolverModel) :
    (t.tree x).denote M = t.den M x.id := by
  have hs : (t.unfold x.id).1 = s := by rw [← sortAt_eq]; exact hx.2
  rw [den_eq, tree]
  generalize t.unfold x.id = u at hs
  obtain ⟨s', u⟩ := u
  cases hs
  simp

theorem strips_of {ks : List (Σ s, Term s)} (h : ∀ k ∈ ks, k.2.strip = k.2) : Term.strips ks = ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨s, u⟩ := k
    simp only [Term.strips, List.mem_cons, forall_eq_or_imp] at h ⊢
    rw [h.1, ih h.2]

theorem strip_asSort {s : SmtSort} {k : Σ s, Term s} (h : k.2.strip = k.2) : (Op.asSort s k).strip = Op.asSort s k := by
  obtain ⟨s', u⟩ := k
  simp only [Op.asSort]
  split
  · rename_i e; subst e; exact h
  · rfl

/-- A table's trees hold no `shared` marker: `Op.build` makes none. -/
theorem unfold_strip (t : TermTable) (i : Nat) : (t.unfold i).2.strip = (t.unfold i).2 := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    cases h : t.get? i with
    | none => rw [unfold_none h]; rfl
    | some n =>
      have hb := (t.wf.fits i n h).below
      rw [unfold_get h]
      have hk : ∀ k ∈ n.kids.toList.map t.unfold, k.2.strip = k.2 := by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
        exact ih j (hb j (Array.mem_toList_iff.1 hj))
      generalize n.kids.toList.map t.unfold = ks at hk
      generalize n.sort = s
      rcases ks with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ks⟩⟩⟩⟩ <;> cases n.op <;>
        simp only [Op.build, Term.strip, IntArgs.strip, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq] at hk ⊢ <;>
        (try rfl)
      all_goals (try simp_all [strip_asSort, strips_of])

theorem tree_le {t t' : TermTable} (hle : t.Le t') {s : SmtSort} {x : Tm s} (hx : x.id < t.size) :
    t'.tree x = t.tree x := by
  simp only [tree, unfold_le hle hx]

theorem holds_tree {t : TermTable} {x : Tm .bool} (hx : x.Valid t) (M : SolverModel) :
    ((t.tree x).denote M).toBool = true ↔ t.Holds M x := by
  rw [tree_denote hx]; rfl

theorem unfold_tree {t : TermTable} {x : Tm .bool} (hx : x.Valid t) : t.unfold x.id = ⟨.bool, (t.tree x).strip⟩ := by
  have hs : (t.unfold x.id).1 = .bool := by rw [← sortAt_eq]; exact hx.2
  have hst := unfold_strip t x.id
  simp only [tree]
  generalize t.unfold x.id = u at hs hst
  obtain ⟨s', u⟩ := u
  dsimp only at hs hst
  subst hs
  simp [hst]

end TermTable

namespace Interning

def empty : Interning := ⟨.empty, {}, InternMemo.ok_empty _⟩

/-- Building on `t`, the bridge's memo empty. -/
def on (t : TermTable) : Interning := ⟨t, {}, InternMemo.ok_empty t⟩

/-- The node of `op`, sort `s` and children `kids`, interned; where `st` does not accept it, which no valid
children allow, an id past the table and `st` as it is. -/
def mkNode (st : Interning) (op : Op) (s : SmtSort) (kids : Array Nat) : Tm s × Interning :=
  match st with
  | ⟨tab, memo, ok⟩ =>
    if h : tab.accepts op s kids = true then
      match tab.mk op s kids h with
      | ⟨(tab', i), hm⟩ => (⟨i⟩, ⟨tab', memo, ok.le hm.1⟩)
    else (⟨tab.size⟩, ⟨tab, memo, ok⟩)

theorem mkNode_le (st : Interning) (op : Op) (s : SmtSort) (kids : Array Nat) :
    st.tab.Le (st.mkNode op s kids).2.tab := by
  obtain ⟨tab, memo, ok⟩ := st
  simp only [mkNode]
  split
  · exact (tab.mk op s kids _).2.1
  · exact TermTable.Le.refl _

theorem mkNode_get {st : Interning} {op : Op} {s : SmtSort} {kids : Array Nat} (h : st.tab.accepts op s kids = true) :
    (st.mkNode op s kids).2.tab.get? (st.mkNode op s kids).1.id = some (st.tab.node op s kids) := by
  obtain ⟨tab, memo, ok⟩ := st
  simp only [mkNode, h, dite_true]
  exact (tab.mk op s kids _).2.2

/-- The children's values in the table that holds them, and what `mkNode` makes of them there. -/
theorem mkNode_den {st : Interning} {op : Op} {s : SmtSort} {kids : Array Nat} (h : st.tab.accepts op s kids = true)
    (M : SolverModel) :
    (st.mkNode op s kids).2.tab.den M (st.mkNode op s kids).1.id =
      op.eval M (kids.toList.map fun j M' => st.tab.den M' j) := by
  rw [TermTable.den_get (mkNode_get h)]
  simp only [TermTable.node]
  congr 1
  refine List.map_congr_left fun j hj => funext fun M' => TermTable.den_le (mkNode_le st op s kids) M' ?_
  simp only [TermTable.accepts, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, decide_eq_true_eq] at h
  exact h.1 j (Array.mem_toList_iff.1 hj)

theorem mkNode_valid {st : Interning} {op : Op} {s : SmtSort} {kids : Array Nat} (h : st.tab.accepts op s kids = true) :
    (st.mkNode op s kids).1.Valid (st.mkNode op s kids).2.tab := by
  have hg := mkNode_get h
  exact ⟨TermTable.get?_lt hg, by simp [TermTable.sortAt, Seg.sortIn, hg, TermTable.node]⟩

theorem accepts_iff {t : TermTable} {op : Op} {s : SmtSort} {kids : List Nat} (hk : ∀ j ∈ kids, j < t.size) :
    t.accepts op s kids.toArray = true ↔ op.fits s (kids.map t.sortAt) = true := by
  simp only [TermTable.accepts, Bool.and_eq_true, List.all_toArray, List.all_eq_true, decide_eq_true_eq,
    ]
  exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩

end Interning

namespace B

/-- `x` interned: the bridge, for a tree a lower layer built. -/
def intern {s : SmtSort} (x : Term s) : B (Tm s) := fun st =>
  match st.intern x with
  | ⟨(st', i), _⟩ => (⟨i⟩, st')

/-- Each of `xs` interned, left to right. -/
def internAll : List (Term .bool) → B (List (Tm .bool))
  | [] => fun st => ([], st)
  | x :: xs => fun st => match B.intern x st with
    | (i, st1) => match internAll xs st1 with
      | (is, st2) => (i :: is, st2)

def lit (b : Bool) : B (Tm .bool) := fun st => st.mkNode (.bool b) .bool #[]

def not (a : Tm .bool) : B (Tm .bool) := fun st => st.mkNode .not .bool #[a.id]

def or (a b : Tm .bool) : B (Tm .bool) := fun st => st.mkNode .or .bool #[a.id, b.id]

/-- Whether the node at `a` is the literal `true`. -/
def isTrue (t : TermTable) (a : Tm .bool) : Bool := (t.get? a.id).any (·.op == .bool true)

/-- `andT`: a `true` side gives the other. -/
def and (a b : Tm .bool) : B (Tm .bool) := fun st =>
  if isTrue st.tab a then (b, st) else if isTrue st.tab b then (a, st) else st.mkNode .and .bool #[a.id, b.id]

/-- `allT`: `true`, and each one before it. -/
def all : List (Tm .bool) → B (Tm .bool)
  | [] => lit true
  | a :: r => fun st => match all r st with
    | (t, st') => st'.mkNode .and .bool #[a.id, t.id]

/-- What `x` and `y` build, one after the other, put together by `f`. -/
def both (f : Tm .bool → Tm .bool → B (Tm .bool)) (x y : B (Tm .bool)) : B (Tm .bool) := fun st =>
  match x st with
  | (a, st1) => match y st1 with
    | (b, st2) => f a b st2

/-- What `f` builds of each of `xs`, left to right. -/
def each {α : Type} (f : α → B (Tm .bool)) : List α → B (List (Tm .bool))
  | [] => fun st => ([], st)
  | x :: xs => fun st => match f x st with
    | (i, st1) => match each f xs st1 with
      | (is, st2) => (i :: is, st2)

/-- `all` of what `f` builds of each of `xs`. -/
def allMap {α : Type} (f : α → B (Tm .bool)) (xs : List α) : B (Tm .bool) := fun st =>
  match each f xs st with
  | (is, st1) => all is st1

end B

section
open TermTable

/-- What running a builder from `st` gives: a table that keeps `st`'s, and a valid result. -/
structure Built {s : SmtSort} (st : Interning) (r : Tm s × Interning) : Prop where
  le : st.tab.Le r.2.tab
  valid : r.1.Valid r.2.tab

theorem Built.lt {s : SmtSort} {st : Interning} {r : Tm s × Interning} (h : Built st r) : r.1.id < r.2.tab.size :=
  h.valid.1

variable {st : Interning} {M : SolverModel}

theorem B.intern_spec {s : SmtSort} (x : Term s) :
    Built st (B.intern x st) ∧ ∀ M, (B.intern x st).2.tab.den M (B.intern x st).1.id = x.denote M := by
  unfold B.intern
  generalize st.intern x = r
  obtain ⟨⟨st', i⟩, hle, hi, hu⟩ := r
  have hv : (⟨i⟩ : Tm s).Valid st'.tab := ⟨hi, by rw [sortAt_eq, hu]⟩
  refine ⟨⟨hle, hv⟩, fun M => ?_⟩
  rw [den_eq]
  show (st'.tab.unfold i).2.denote M = x.denote M
  rw [hu]; exact Term.denote_strip M x

theorem B.intern_tree {s : SmtSort} (x : Term s) : (B.intern x st).2.tab.tree (B.intern x st).1 = x.strip := by
  unfold B.intern
  generalize st.intern x = r
  obtain ⟨⟨st', i⟩, -, -, hu⟩ := r
  show Op.asSort s (st'.tab.unfold i) = x.strip
  rw [hu, Op.asSort_self]

/-- What interning a list gives: a table that keeps `st`'s, valid ids, and the trees without `shared` markers. -/
theorem B.internAll_spec : {st : Interning} → (xs : List (Term .bool)) →
    st.tab.Le (B.internAll xs st).2.tab ∧ (∀ x ∈ (B.internAll xs st).1, x.Valid (B.internAll xs st).2.tab) ∧
      (B.internAll xs st).1.map (B.internAll xs st).2.tab.tree = xs.map Term.strip
  | st, [] => ⟨Le.refl _, by simp [B.internAll], by simp [B.internAll]⟩
  | st, x :: xs => by
    rw [show B.internAll (x :: xs) st = (match B.intern x st with
      | (i, st1) => match B.internAll xs st1 with
        | (is, st2) => (i :: is, st2)) from rfl]
    have h1 := (B.intern_spec (st := st) x).1
    have ht := B.intern_tree (st := st) x
    generalize B.intern x st = r1 at h1 ht
    obtain ⟨i, st1⟩ := r1
    dsimp only
    have ih := B.internAll_spec (st := st1) xs
    generalize B.internAll xs st1 = r2 at ih
    obtain ⟨is, st2⟩ := r2
    dsimp only at ih ⊢
    refine ⟨h1.le.trans ih.1, ?_, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨h1.valid.le ih.1, ih.2.1⟩
    · simp only [List.map_cons, ih.2.2, tree_le ih.1 h1.valid.1]
      exact congrArg (· :: _) ht

theorem Term.strip_strip {s : SmtSort} (x : Term s) : x.strip.strip = x.strip := by
  have h := B.intern_tree (st := Interning.empty) x
  have hs := strip_asSort (s := s) (unfold_strip (B.intern x Interning.empty).2.tab (B.intern x Interning.empty).1.id)
  simp only [tree] at h
  rw [h] at hs
  exact hs

theorem B.intern_holds (x : Term .bool) :
    Built st (B.intern x st) ∧ ∀ M, ((B.intern x st).2.tab.Holds M (B.intern x st).1 ↔ (x.denote M).toBool = true) :=
  ⟨(B.intern_spec x).1, fun M => by simp only [Holds, (B.intern_spec x).2 M]⟩

theorem B.lit_spec (b : Bool) : Built st (B.lit b st) ∧ ∀ M, ((B.lit b st).2.tab.Holds M (B.lit b st).1 ↔ b = true) := by
  have ha : st.tab.accepts (.bool b) .bool #[] = true := by simp [accepts, Op.fits]
  refine ⟨⟨Interning.mkNode_le _ _ _ _, Interning.mkNode_valid ha⟩, fun M => ?_⟩
  simp only [B.lit, Holds, Interning.mkNode_den ha M, Op.eval, Val.toBool]

theorem B.not_spec {a : Tm .bool} (ha : a.Valid st.tab) :
    Built st (B.not a st) ∧ ∀ M, ((B.not a st).2.tab.Holds M (B.not a st).1 ↔ ¬ st.tab.Holds M a) := by
  have hc : st.tab.accepts .not .bool #[a.id] = true :=
    (Interning.accepts_iff (kids := [a.id]) (by simpa using ha.1)).2 (by simp [Op.fits, ha.2])
  refine ⟨⟨Interning.mkNode_le _ _ _ _, Interning.mkNode_valid hc⟩, fun M => ?_⟩
  simp only [B.not, Holds, Interning.mkNode_den hc M, Op.eval, Val.toBool]
  simp

theorem B.or_spec {a b : Tm .bool} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Built st (B.or a b st) ∧
      ∀ M, ((B.or a b st).2.tab.Holds M (B.or a b st).1 ↔ st.tab.Holds M a ∨ st.tab.Holds M b) := by
  have hc : st.tab.accepts .or .bool #[a.id, b.id] = true :=
    (Interning.accepts_iff (kids := [a.id, b.id]) (by simp [ha.1, hb.1])).2 (by simp [Op.fits, ha.2, hb.2])
  refine ⟨⟨Interning.mkNode_le _ _ _ _, Interning.mkNode_valid hc⟩, fun M => ?_⟩
  simp only [B.or, Holds, Interning.mkNode_den hc M, Op.eval, Val.toBool]
  simp

theorem holds_of_isTrue {a : Tm .bool} (h : B.isTrue st.tab a = true) (M : SolverModel) : st.tab.Holds M a := by
  simp only [B.isTrue, Option.any_eq_true, beq_iff_eq] at h
  obtain ⟨n, hn, hop⟩ := h
  rw [Holds, den_get hn, hop]
  rfl

theorem B.and_spec {a b : Tm .bool} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Built st (B.and a b st) ∧
      ∀ M, ((B.and a b st).2.tab.Holds M (B.and a b st).1 ↔ st.tab.Holds M a ∧ st.tab.Holds M b) := by
  unfold B.and
  split
  · rename_i h
    exact ⟨⟨Le.refl _, hb⟩, fun M => ⟨fun hb' => ⟨holds_of_isTrue h M, hb'⟩, fun h' => h'.2⟩⟩
  · split
    · rename_i h
      exact ⟨⟨Le.refl _, ha⟩, fun M => ⟨fun ha' => ⟨ha', holds_of_isTrue h M⟩, fun h' => h'.1⟩⟩
    · have hc : st.tab.accepts .and .bool #[a.id, b.id] = true :=
        (Interning.accepts_iff (kids := [a.id, b.id]) (by simp [ha.1, hb.1])).2 (by simp [Op.fits, ha.2, hb.2])
      refine ⟨⟨Interning.mkNode_le _ _ _ _, Interning.mkNode_valid hc⟩, fun M => ?_⟩
      simp only [Holds, Interning.mkNode_den hc M, Op.eval, Val.toBool]
      simp

theorem B.all_spec : {st : Interning} → {as : List (Tm .bool)} → (∀ a ∈ as, a.Valid st.tab) →
    Built st (B.all as st) ∧ ∀ M, ((B.all as st).2.tab.Holds M (B.all as st).1 ↔ ∀ a ∈ as, st.tab.Holds M a)
  | st, [], _ => ⟨(B.lit_spec true).1, fun M => by
    show (B.lit true st).2.tab.Holds M (B.lit true st).1 ↔ _
    simpa using (B.lit_spec (st := st) true).2 M⟩
  | st, a :: r, h => by
    have ih := B.all_spec (st := st) (as := r) fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [show B.all (a :: r) st = (match B.all r st with | (t, st') => st'.mkNode .and .bool #[a.id, t.id]) from rfl]
    generalize B.all r st = q at ih
    obtain ⟨t, st'⟩ := q
    have ha := (h a List.mem_cons_self).le ih.1.le
    have hc : st'.tab.accepts .and .bool #[a.id, t.id] = true :=
      (Interning.accepts_iff (kids := [a.id, t.id]) (by simp [ha.1, ih.1.valid.1])).2
        (by simp [Op.fits, ha.2, ih.1.valid.2])
    refine ⟨⟨ih.1.le.trans (Interning.mkNode_le _ _ _ _), Interning.mkNode_valid hc⟩, fun M => ?_⟩
    have hr := ih.2 M
    have hl := Holds.le ih.1.le (h a List.mem_cons_self).1 (M := M) (x := a)
    simp only [Holds] at hr hl ⊢
    rw [Interning.mkNode_den hc M]
    simp only [Op.eval, List.map_cons, List.map_nil]
    show (_ && _) = true ↔ _
    simp only [Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    exact and_congr hl hr

/-- What running a builder from `st` gives, with what it means: a valid node that holds where `P` does. -/
structure Builds (st : Interning) (r : Tm .bool × Interning) (P : SolverModel → Prop) : Prop extends Built st r where
  holds : ∀ M, r.2.tab.Holds M r.1 ↔ P M

theorem Builds.intern (st : Interning) (x : Term .bool) :
    Builds st (B.intern x st) fun M => (x.denote M).toBool = true :=
  ⟨(B.intern_holds x).1, (B.intern_holds x).2⟩

theorem B.both_spec {f : Tm .bool → Tm .bool → B (Tm .bool)} {x y : B (Tm .bool)} {P Q : SolverModel → Prop}
    {R : (SolverModel → Prop) → (SolverModel → Prop) → SolverModel → Prop}
    (hf : ∀ st a b (P' Q' : SolverModel → Prop), a.Valid st.tab → b.Valid st.tab → (∀ M, st.tab.Holds M a ↔ P' M) →
      (∀ M, st.tab.Holds M b ↔ Q' M) → Builds st (f a b st) (R P' Q'))
    (hx : ∀ st, Builds st (x st) P) (hy : ∀ st, Builds st (y st) Q) (st : Interning) :
    Builds st (B.both f x y st) (R P Q) := by
  unfold B.both
  have h1 := hx st
  generalize x st = r1 at h1
  obtain ⟨a, st1⟩ := r1
  dsimp only
  have h2 := hy st1
  generalize y st1 = r2 at h2
  obtain ⟨b, st2⟩ := r2
  dsimp only at h1 h2 ⊢
  have h3 := hf st2 a b P Q (h1.valid.le h2.le) h2.valid
    (fun M => (Holds.le h2.le h1.lt).trans (h1.holds M)) h2.holds
  exact ⟨⟨h1.le.trans (h2.le.trans h3.le), h3.valid⟩, h3.holds⟩

theorem B.and_builds (st : Interning) (a b : Tm .bool) (P Q : SolverModel → Prop) (ha : a.Valid st.tab)
    (hb : b.Valid st.tab) (hA : ∀ M, st.tab.Holds M a ↔ P M) (hB : ∀ M, st.tab.Holds M b ↔ Q M) :
    Builds st (B.and a b st) (fun M => P M ∧ Q M) :=
  ⟨(B.and_spec ha hb).1, fun M => ((B.and_spec ha hb).2 M).trans (and_congr (hA M) (hB M))⟩

theorem B.or_builds (st : Interning) (a b : Tm .bool) (P Q : SolverModel → Prop) (ha : a.Valid st.tab)
    (hb : b.Valid st.tab) (hA : ∀ M, st.tab.Holds M a ↔ P M) (hB : ∀ M, st.tab.Holds M b ↔ Q M) :
    Builds st (B.or a b st) (fun M => P M ∨ Q M) :=
  ⟨(B.or_spec ha hb).1, fun M => ((B.or_spec ha hb).2 M).trans (or_congr (hA M) (hB M))⟩

theorem B.not_builds (st : Interning) (a : Tm .bool) (P : SolverModel → Prop) (ha : a.Valid st.tab)
    (hA : ∀ M, st.tab.Holds M a ↔ P M) : Builds st (B.not a st) (fun M => ¬ P M) :=
  ⟨(B.not_spec ha).1, fun M => ((B.not_spec ha).2 M).trans (not_congr (hA M))⟩

theorem B.each_spec {α : Type} {f : α → B (Tm .bool)} {P : α → SolverModel → Prop}
    (hf : ∀ st x, Builds st (f x st) (P x)) : {st : Interning} → (xs : List α) →
    st.tab.Le (B.each f xs st).2.tab ∧ (∀ i ∈ (B.each f xs st).1, i.Valid (B.each f xs st).2.tab) ∧
      ∀ M, ((∀ i ∈ (B.each f xs st).1, (B.each f xs st).2.tab.Holds M i) ↔ ∀ x ∈ xs, P x M)
  | st, [] => ⟨Le.refl _, by simp [B.each], fun M => by simp [B.each]⟩
  | st, x :: xs => by
    rw [show B.each f (x :: xs) st = (match f x st with
      | (i, st1) => match B.each f xs st1 with
        | (is, st2) => (i :: is, st2)) from rfl]
    have h1 := hf st x
    generalize f x st = r1 at h1
    obtain ⟨i, st1⟩ := r1
    dsimp only at h1 ⊢
    have ih := B.each_spec hf (st := st1) xs
    generalize B.each f xs st1 = r2 at ih
    obtain ⟨is, st2⟩ := r2
    dsimp only at ih ⊢
    refine ⟨h1.le.trans ih.1, ?_, fun M => ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨h1.valid.le ih.1, ih.2.1⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact and_congr ((Holds.le ih.1 h1.lt).trans (h1.holds M)) (ih.2.2 M)

theorem B.allMap_spec {α : Type} {f : α → B (Tm .bool)} {P : α → SolverModel → Prop}
    (hf : ∀ st x, Builds st (f x st) (P x)) (st : Interning) (xs : List α) :
    Builds st (B.allMap f xs st) (fun M => ∀ x ∈ xs, P x M) := by
  unfold B.allMap
  have h1 := B.each_spec hf (st := st) xs
  generalize B.each f xs st = r1 at h1
  obtain ⟨is, st1⟩ := r1
  dsimp only at h1 ⊢
  have h2 := B.all_spec (st := st1) h1.2.1
  exact ⟨⟨h1.1.trans h2.1.le, h2.1.valid⟩, fun M => (h2.2 M).trans (h1.2.2 M)⟩

end

end Tazuna.Smt
