import Tazuna.Smt.Script

/-! z3's string theory is slow on most scripts of a realistic spec, though most strings there are only compared, or
put together for an output nobody constrains. -/

namespace Tazuna.Smt

@[reducible] def SmtSort.code : SmtSort → SmtSort
  | .str => .int
  | s => s

def Datatype.code (d : Datatype) : Datatype := ⟨d.ctors.map (·.map SmtSort.code)⟩

def fieldsOf (dts : List Datatype) (d k : Nat) : Option (List SmtSort) := dts[d]?.bind (·.ctors[k]?)

namespace Term

section
variable (dts : List Datatype) (vars : List SmtSort) (lit : String → Option Nat)

mutual
/-- The term with strings as codes: a literal `s` is the variable `lit s`, `str.<` is `<`, `str.++` is `u0` and
`str.len` is `u1`. None where a variable is used at a sort other than its declaration's, a constructor's arguments or a
selector's result have sorts other than the datatype's declaration, a literal has no variable, or a function occurs. -/
def scode (pars : List SmtSort) {s : SmtSort} : Term s → Option (Term s.code)
  | .var n => if vars[n]? = some s then some (.var n) else none
  | .int n => some (.int n)
  | .bool b => some (.bool b)
  | .str x => (lit x).map fun i => .var i
  | .app .. => none
  | .not a => a.scode pars |>.map .not
  | .len a => a.scode pars |>.map fun x => .app .len (.cons x .nil)
  | .and a b => do pure (.and (← a.scode pars) (← b.scode pars))
  | .or a b => do pure (.or (← a.scode pars) (← b.scode pars))
  | .lt a b => do pure (.lt (← a.scode pars) (← b.scode pars))
  | .le a b => do pure (.le (← a.scode pars) (← b.scode pars))
  | .add a b => do pure (.add (← a.scode pars) (← b.scode pars))
  | .sub a b => do pure (.sub (← a.scode pars) (← b.scode pars))
  | .mul a b => do pure (.mul (← a.scode pars) (← b.scode pars))
  | .div a b => do pure (.div (← a.scode pars) (← b.scode pars))
  | .mod a b => do pure (.mod (← a.scode pars) (← b.scode pars))
  | .cat a b => do pure (.app .cat (.cons (← a.scode pars) (.cons (← b.scode pars) .nil)))
  | .slt a b => do pure (.lt (← a.scode pars) (← b.scode pars))
  | .eq a b => do pure (.eq (← a.scode pars) (← b.scode pars))
  | .ite x a b => do pure (.ite (← x.scode pars) (← a.scode pars) (← b.scode pars))
  | .ctor e k args => (scodes pars args).bind fun ys =>
    if fieldsOf dts e k = some (ys.map (·.1)) then some (.ctor e k (ys.map fun y => ⟨y.1.code, y.2⟩)) else none
  | .is e k a => a.scode pars |>.map (.is e k)
  | @Term.sel s e k j a => a.scode pars |>.bind fun x => if fieldSort? dts e k j = some s then some (.sel e k j x) else none
  | .param i => if pars[i]? = some s then some (.param i) else none
  | .call b args => do
    let ys ← scodes pars args
    pure (.call (← b.scode (args.map (·.1))) (ys.map fun y => ⟨y.1.code, y.2⟩))
def scodes (pars : List SmtSort) : List (Σ s, Term s) → Option (List (Σ s : SmtSort, Term s.code))
  | [] => some []
  | ⟨s, t⟩ :: ts => do pure (⟨s, ← t.scode pars⟩ :: (← scodes pars ts))
end

end

end Term

/-- `x` is a literal at or below node `i` of `t`. -/
inductive TermTable.StrBelow (t : TermTable) : Nat → String → Prop
  | here {i : Nat} {x : Str} : t.litAt? i = some (.str x) → t.StrBelow i x.val
  | kid {i : Nat} {n : Node} {j : Nat} {x : String} : t.get? i = some n → j ∈ n.kids → t.StrBelow j x →
    t.StrBelow i x

theorem TermTable.StrBelow.of_le {t t' : TermTable} (h : t.Le t') {i : Nat} {x : String} (hx : t'.StrBelow i x)
    (hi : i < t.size) : t.StrBelow i x := by
  induction hx with
  | here hs => exact .here (by rwa [TermTable.litAt?_le h hi] at hs)
  | kid hg hj _ ih =>
    obtain ⟨n', hn'⟩ := TermTable.get?_of_lt hi
    rw [h _ _ hn'] at hg; cases hg
    exact .kid hn' hj (ih (Nat.lt_trans (TermTable.below hn' hj) hi))

/-- The literals below the node at `i` are those below its children, and its own if it is a string literal. -/
theorem TermTable.strBelow_node {t : TermTable} {i : Nat} (hi : i < t.size) {x : String} (hx : t.StrBelow i x) :
    (∃ y : Str, t.litAt? i = some (.str y) ∧ y.val = x) ∨ ∃ j ∈ (t.node i hi).kids, t.StrBelow j x := by
  cases hx with
  | here hs => exact .inl ⟨_, hs, rfl⟩
  | kid hg hj hx' =>
    rw [← TermTable.node_eq hg hi] at hj
    exact .inr ⟨_, hj, hx'⟩

/-- Where the literal walk over `t`'s nodes stands: the literals it met, and the nodes it walked, each with every
literal at and below it met. -/
structure LitWalk (t : TermTable) where
  lits : Std.HashSet String
  seen : IdMemo Nat Unit fun i _ => i < t.size ∧ ∀ x, t.StrBelow i x → x ∈ lits

namespace LitWalk
variable {t : TermTable}

def empty : LitWalk t := ⟨{}, .empty⟩

/-- The literals met, sorted. -/
def sorted (w : LitWalk t) : List String := (w.lits.toArray.qsort (· < ·)).toList

/-- `w` with the literal `x` met. -/
def add (w : LitWalk t) (x : String) : LitWalk t :=
  ⟨w.lits.insert x, w.seen.weaken fun _ _ h => ⟨h.1, fun y hy => Std.HashSet.mem_insert.2 (.inr (h.2 y hy))⟩⟩

/-- The walk in a table that keeps `t`: a node it walked has the same literals below it there. -/
def grow {t' : TermTable} (w : LitWalk t) (h : t.Le t') : LitWalk t' :=
  ⟨w.lits, w.seen.weaken fun _ _ hs => ⟨h.lt hs.1, fun x hx => hs.2 x (hx.of_le h hs.1)⟩⟩

end LitWalk

mutual
/-- The literals at and below `i` added to `w`, each node walked once. -/
def TermTable.litsAt (t : TermTable) (i : Nat) (hi : i < t.size) (w : LitWalk t) :
    {w' : LitWalk t // (∀ x ∈ w.lits, x ∈ w'.lits) ∧ ∀ x, t.StrBelow i x → x ∈ w'.lits} :=
  match w.seen.find? i with
  | some ⟨_, h⟩ => ⟨w, fun _ hx => hx, h.2⟩
  | none =>
    let n := t.node i hi
    let r := t.litsKids i hi (n.kids.attachWith _ fun _ => t.node_below hi) w
    have kids : ∀ x, t.StrBelow i x → (∀ y : Str, t.litAt? i = some (.str y) → y.val = x → False) → x ∈ r.1.lits :=
      fun x hx hs => by
        rcases TermTable.strBelow_node hi hx with ⟨y, hy, e⟩ | ⟨j, hj, hx'⟩
        · exact (hs y hy e).elim
        · exact r.2.2 ⟨j, t.node_below hi hj⟩ ((List.mem_attachWith _ _).2 hj) x hx'
    let rest (hn : ∀ y : Str, t.litAt? i ≠ some (.str y)) :
        {w' : LitWalk t // (∀ x ∈ w.lits, x ∈ w'.lits) ∧ ∀ x, t.StrBelow i x → x ∈ w'.lits} :=
      have hall : ∀ x, t.StrBelow i x → x ∈ r.1.lits := fun x hx => kids x hx fun y hy _ => hn y hy
      ⟨⟨r.1.lits, r.1.seen.set i () ⟨hi, hall⟩⟩, r.2.1, hall⟩
    match hl : n.lit? with
    | some (.str y) =>
      have hy : t.litAt? i = some (.str y) := (TermTable.node_lit? hi).symm.trans hl
      let w2 := r.1.add y.val
      have hall : ∀ x, t.StrBelow i x → x ∈ w2.lits := fun x hx => by
        by_cases e : x = y.val
        · exact Std.HashSet.mem_insert.2 (.inl (by simp [e]))
        · exact Std.HashSet.mem_insert.2 (.inr (kids x hx fun z hz hzx => e (by
            rw [hy] at hz; cases hz; exact hzx.symm)))
      ⟨⟨w2.lits, w2.seen.set i () ⟨hi, hall⟩⟩, fun x hx => Std.HashSet.mem_insert.2 (.inr (r.2.1 x hx)), hall⟩
    | some (.int _) | some (.bool _) | none =>
      rest fun y hy => by rw [← TermTable.node_lit? hi, hl] at hy; cases hy
termination_by (i, 1, 0)

/-- `litsAt` of each of `ks`, left to right. -/
def TermTable.litsKids (t : TermTable) (i : Nat) (hi : i < t.size) : (ks : List {j // j < i}) → (w : LitWalk t) →
    {w' : LitWalk t // (∀ x ∈ w.lits, x ∈ w'.lits) ∧ ∀ j ∈ ks, ∀ x, t.StrBelow j.1 x → x ∈ w'.lits}
  | [], w => ⟨w, fun _ hx => hx, by simp⟩
  | k :: ks, w =>
    let r1 := t.litsAt k.1 (Nat.lt_trans k.2 hi) w
    let r2 := t.litsKids i hi ks r1.1
    ⟨r2.1, fun x hx => r2.2.1 x (r1.2.1 x hx), by
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨fun x hx => r2.2.1 x (r1.2.2 x hx), r2.2.2⟩⟩
termination_by ks => (i, 0, ks.length)
decreasing_by
  · exact Prod.Lex.left _ _ k.2
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))
end

/-- The walk continued over the assertions `xs`, nodes of `t`. Irreducible, so that elaborating a question's claim never
runs the walk on a symbolic table. -/
@[irreducible] def TermTable.litsAdd (t : TermTable) (w : LitWalk t) (xs : List (Tm .bool)) (h : ∀ x ∈ xs, x.Valid t) :
    LitWalk t :=
  xs.attach.foldl (fun w x => (t.litsAt x.1.id (h x.1 x.2).1 w).1) w

/-- Whether a script of datatypes `dts` and variables `vars` with literals `lits` reads a string: a literal, a
variable, or a datatype a variable's sort reaches. A datatype nothing reaches, such as the type of an unused local, leaves
the script as it is. -/
def hasStrings (dts : List Datatype) (vars : List SmtSort) (lits : List String) : Bool :=
  !lits.isEmpty || vars.contains .str ||
    (DatatypeNames.of dts vars).back.toList.any fun g => (dts[g]?).any (·.ctors.any (·.contains .str))

def litVar (lits : List String) (base : Nat) (x : String) : Option Nat := (lits.idxOf? x).map (base + ·)

def litOrder (lits : List String) (base : Nat) : List (Term .bool) :=
  (lits.zip (lits.drop 1)).filterMap fun (a, b) =>
    if a < b then do pure (.lt (.var (← litVar lits base a)) (.var (← litVar lits base b))) else none

def TreeScript.absBase (s : TreeScript) (lits : List String) : TreeScript :=
  ⟨s.datatypes.map Datatype.code, s.vars.map SmtSort.code ++ lits.map (fun _ => SmtSort.int), true, [],
    List.range (s.vars.length + lits.length)⟩

/-- The script with strings as codes (`Term.scode`), declaring `u0` (`str.++`) and `u1` (`str.len`) and a variable for
each of the literals `lits` after its own, all of which a sat answer shows; none where the script holds no strings, is
an abstract variant already, or an assertion has no variant (a literal not among `lits` has none). The literals are an
argument: prove passes the script's own (`TreeScript.lits`), search a depth's, which every cube's goal at that depth
reads from. This is the variant's meaning; the engine codes it from the table (`ScriptPrefix.absPrefix`). -/
def TreeScript.absWith (lits : List String) (s : TreeScript) : Option TreeScript := do
  guard !s.abstract
  guard (hasStrings s.datatypes s.vars lits)
  let ps ← s.asserts.mapM (·.scode s.datatypes s.vars (litVar lits s.vars.length) [])
  pure { s.absBase lits with asserts := ps ++ litOrder lits s.vars.length }

theorem TreeScript.absWith_eq {lits : List String} {s s' : TreeScript} (h : s.absWith lits = some s') :
    s.abstract = false ∧ hasStrings s.datatypes s.vars lits = true ∧ ∃ ps,
      s.asserts.mapM (·.scode s.datatypes s.vars (litVar lits s.vars.length) []) = some ps ∧
      s' = ⟨s.datatypes.map Datatype.code, s.vars.map SmtSort.code ++ lits.map (fun _ => SmtSort.int), true,
        ps ++ litOrder lits s.vars.length, List.range (s.vars.length + lits.length)⟩ := by
  unfold TreeScript.absWith at h
  by_cases h1 : s.abstract = false
  case neg => simp [h1, guard, show (failure : Option Unit) = none from rfl] at h
  by_cases h2 : hasStrings s.datatypes s.vars lits = true
  case neg => simp [h1, h2, guard, show (failure : Option Unit) = none from rfl] at h
  rcases hp : s.asserts.mapM (·.scode s.datatypes s.vars (litVar lits s.vars.length) []) with _ | ps
  · simp [h1, h2, guard, hp] at h
  simp only [h1, h2, guard, hp, Bool.not_false, ite_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    Option.some.injEq] at h
  exact ⟨h1, h2, ps, hp, h.symm⟩

/-! The variant on the table: a node's variant is built from its children's, so a node read twice is coded once, by
its id. -/

/-- The parameters' sorts each child of a node is coded at, from the children's sorts: a call's body at its
arguments' sorts, any other child at the node's `pars`. -/
def NodeF.kidPars (pars : List SmtSort) : NodeF SmtSort → List (List SmtSort)
  | .call _ _ as => as.toList :: as.toList.map fun _ => pars
  | n => n.kids.map fun _ => pars

theorem NodeF.kidPars_length (pars : List SmtSort) (n : NodeF SmtSort) : (n.kidPars pars).length = n.kids.length := by
  cases n <;> simp [kidPars, kids]

section
variable (dts : List Datatype) (vars : List SmtSort) (lit : String → Option Nat)

/-- A tree's variant (`Term.scode`), at its coded sort. -/
def Term.scodeS (pars : List SmtSort) (x : Σ s, Term s) : Option (Σ s, Term s) :=
  (x.2.scode dts vars lit pars).map (⟨x.1.code, ·⟩)

/-- The variant of a node whose children are given with their sorts, over the same children; none where the node has
none, whatever its children's are. -/
def NodeF.scode {κ : Type} (pars : List SmtSort) : NodeF (κ × SmtSort) → Option (NodeF κ)
  | .var s n => if vars[n]? = some s then some (.var s.code n) else none
  | .param s i => if pars[i]? = some s then some (.param s.code i) else none
  | .lit (.str x) => (lit x).map fun i => .var .int i
  | .lit (.int n) => some (.lit (.int n))
  | .lit (.bool b) => some (.lit (.bool b))
  | .not a => some (.not a.1)
  | .and a b => some (.and a.1 b.1)
  | .or a b => some (.or a.1 b.1)
  | .ite s c a b => some (.ite s.code c.1 a.1 b.1)
  | .eq s a b => some (.eq s.code a.1 b.1)
  | .lt a b => some (.lt a.1 b.1)
  | .le a b => some (.le a.1 b.1)
  | .add a b => some (.add a.1 b.1)
  | .sub a b => some (.sub a.1 b.1)
  | .mul a b => some (.mul a.1 b.1)
  | .div a b => some (.div a.1 b.1)
  | .mod a b => some (.mod a.1 b.1)
  | .len a => some (.app .len #v[a.1])
  | .cat a b => some (.app .cat #v[a.1, b.1])
  | .slt a b => some (.lt a.1 b.1)
  | .ctor d k as => if fieldsOf dts d k = some (as.toList.map (·.2)) then some (.ctor d k (as.map (·.1))) else none
  | .is d k a => some (.is d k a.1)
  | .sel s d k j a => if fieldSort? dts d k j = some s then some (.sel s.code d k j a.1) else none
  | .app .. => none
  | .call s b as => some (.call s.code b.1 (as.map (·.1)))

variable {dts vars lit}

theorem NodeF.scode_map {κ κ' : Type} {pars : List SmtSort} (f : κ → κ') (n : NodeF (κ × SmtSort)) :
    NodeF.scode dts vars lit pars (n.map fun p => (f p.1, p.2)) = (NodeF.scode dts vars lit pars n).map (NodeF.map f) := by
  cases n
  case lit l =>
    cases l <;> simp [scode, map]
    cases lit _ <;> rfl
  case ctor d k as =>
    simp only [scode, map, Array.toList_map, List.map_map, Function.comp_def]
    split <;> simp [Array.map_map, Function.comp_def, map]
  case len => simp [scode, map]
  case cat => simp [scode, map]
  all_goals simp only [scode, map]
  all_goals first | rfl | (split <;> rfl) | simp [Array.map_map, Function.comp_def, map]

theorem NodeF.scode_kids {κ : Type} {pars : List SmtSort} {n : NodeF (κ × SmtSort)} {c : NodeF κ}
    (h : NodeF.scode dts vars lit pars n = some c) : c.kids = n.kids.map (·.1) := by
  cases n
  case lit l => cases l <;> simp [scode] at h <;> (try obtain ⟨_, -, rfl⟩ := h) <;> (try subst h) <;> rfl
  all_goals simp only [scode] at h
  all_goals (try split at h) <;> simp at h <;> subst h <;> simp [kids, Vector.toList]

theorem NodeF.scode_kidSorts {κ : Type} {pars : List SmtSort} {n : NodeF (κ × SmtSort)} {c : NodeF κ}
    (h : NodeF.scode dts vars lit pars n = some c) : c.kidSorts = n.kidSorts.map (Option.map SmtSort.code) := by
  cases n
  case lit l => cases l <;> simp [scode] at h <;> (try obtain ⟨_, -, rfl⟩ := h) <;> (try subst h) <;> rfl
  all_goals simp only [scode] at h
  all_goals (try split at h) <;> simp at h <;> subst h <;> simp [kidSorts, Vector.toList, Function.comp_def]

/-- The variant of a node of `E` over its children's in `Q` fits at the end of `Q`. -/
theorem NodeF.scode_fits {E Q : TermTable} {i : Nat} {n : Node} (hn : E.get? i = some n) {pars : List SmtSort} {c : Node}
    (hc : NodeF.scode dts vars lit pars (n.map fun j => (j, E.sortAt j)) = some c) {cs : List Nat} (hl : cs.length = c.kids.length)
    (hcs : ∀ j ∈ cs, j < Q.size) (hs : cs.map Q.sortAt = n.kids.map fun j => (E.sortAt j).code) :
    Seg.Fits Q.get? Q.size (c.setKids cs hl) := by
  refine TermTable.fits_of fun p hp => ?_
  simp only [NodeF.wants, NodeF.kids_setKids, NodeF.kidSorts_setKids] at hp
  refine ⟨hcs _ (List.of_mem_zip hp).1, fun s hs' => ?_⟩
  have hp' := List.mem_map_of_mem (f := Prod.map Q.sortAt id) hp
  rw [← List.zip_map_left, hs, NodeF.scode_kidSorts hc, NodeF.kidSorts_map, List.zip_map] at hp'
  obtain ⟨q, hq, e⟩ := List.mem_map.1 hp'
  simp only [Prod.map, Prod.mk.injEq, id] at e
  obtain ⟨e1, e2⟩ := e
  rw [← e2] at hs'
  obtain ⟨s0, hs0, rfl⟩ := Option.map_eq_some_iff.1 hs'
  rw [← e1, TermTable.wants_sorts hn (.refl _) q hq s0 hs0]

theorem Term.scodeS_fst {pars : List SmtSort} {x y : Σ s, Term s} (h : Term.scodeS dts vars lit pars x = some y) :
    y.1 = x.1.code := by
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
  rfl

theorem Term.mapM_scodeS_fst : {zs : List ((Σ s, Term s) × List SmtSort)} → {ys : List (Σ s, Term s)} →
    zs.mapM (fun p => Term.scodeS dts vars lit p.2 p.1) = some ys → ys.map (·.1) = zs.map (·.1.1.code)
  | [], ys, h => by cases h; rfl
  | z :: zs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    simp [Term.scodeS_fst hy, Term.mapM_scodeS_fst hys]

theorem Term.mapM_scodeS_length : {zs : List ((Σ s, Term s) × List SmtSort)} → {ys : List (Σ s, Term s)} →
    zs.mapM (fun p => Term.scodeS dts vars lit p.2 p.1) = some ys → ys.length = zs.length := fun h => by
  simpa using congrArg List.length (Term.mapM_scodeS_fst h)

theorem Term.scodes_map {pars : List SmtSort} : (ks : List (Σ s, Term s)) →
    (Term.scodes dts vars lit pars ks).map (List.map fun y => ⟨y.1.code, y.2⟩) = ks.mapM (Term.scodeS dts vars lit pars)
  | [] => rfl
  | ⟨s, t⟩ :: ks => by
    have ih := Term.scodes_map (pars := pars) ks
    simp only [List.mapM_cons]
    rw [← ih]
    simp only [Term.scodes, Term.scodeS]
    cases t.scode dts vars lit pars <;> cases Term.scodes dts vars lit pars ks <;> simp

theorem Term.scodes_fst {pars : List SmtSort} : (ks : List (Σ s, Term s)) → (ys : List (Σ s : SmtSort, Term s.code)) →
    Term.scodes dts vars lit pars ks = some ys → ys.map (·.1) = ks.map (·.1)
  | [], ys, h => by cases h; rfl
  | ⟨s, t⟩ :: ks, ys, h => by
    simp only [Term.scodes, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, -, zs, hz, rfl⟩ := h
    simp [Term.scodes_fst ks zs hz]

theorem mapM_zip_const {α β γ : Type} (g : β → α → Option γ) (p : β) :
    (ks : List α) → (ks.zip (ks.map fun _ => p)).mapM (fun x => g x.2 x.1) = ks.mapM (g p)
  | [] => rfl
  | k :: ks => by simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, mapM_zip_const g p ks]

/-- A child's variant, read at the sort its node wants of it. -/
theorem Term.scode_cast {pars : List SmtSort} {a b : Σ s, Term s} {s : SmtSort}
    (h : Term.scodeS dts vars lit pars a = some b) (ha : a.1 = s) :
    (a.2.cast ha).scode dts vars lit pars = some (b.2.cast (by rw [Term.scodeS_fst h, ha])) := by
  obtain ⟨sa, a⟩ := a
  obtain ⟨sb, b⟩ := b
  dsimp only at ha
  subst ha
  have e := Term.scodeS_fst h
  dsimp only at e
  subst e
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  exact hx

theorem Term.scode_cast_none {pars : List SmtSort} {a : Σ s, Term s} {s : SmtSort}
    (h : Term.scodeS dts vars lit pars a = none) (ha : a.1 = s) : (a.2.cast ha).scode dts vars lit pars = none := by
  obtain ⟨sa, a⟩ := a
  dsimp only at ha
  subst ha
  exact Option.map_eq_none_iff.1 h

theorem map_zip_fst {α β γ : Type} (f : α → γ) : (l₁ : List α) → (l₂ : List β) → l₁.length ≤ l₂.length →
    (l₁.zip l₂).map (fun x => f x.1) = l₁.map f
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | a :: l₁, _ :: l₂, h => by simp [map_zip_fst f l₁ l₂ (by simpa using h)]

theorem mapM_cons_some {α β : Type} {f : α → Option β} {x : α} {xs : List α} {y : β} {ys : List β} :
    (x :: xs).mapM f = some (y :: ys) ↔ f x = some y ∧ xs.mapM f = some ys := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq,
    List.cons.injEq]
  constructor
  · rintro ⟨a, ha, as, has, rfl, rfl⟩; exact ⟨ha, has⟩
  · rintro ⟨ha, has⟩; exact ⟨y, ha, ys, has, rfl, rfl⟩

theorem mapM_cons_none {α β : Type} {f : α → Option β} {x : α} {xs : List α} :
    (x :: xs).mapM f = none ↔ f x = none ∨ xs.mapM f = none := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
  cases f x <;> cases xs.mapM f <;> simp

/-- A node whose operator has no variant has none. -/
theorem Term.scodeS_none {pars : List SmtSort} {m : NodeF (Σ s, Term s)} (hm : m.Typed)
    (hc : NodeF.scode dts vars lit pars (m.map fun x => (x, x.1)) = none) :
    Term.scodeS dts vars lit pars ⟨m.sort, m.tree hm⟩ = none := by
  rw [Term.scodeS, Option.map_eq_none_iff]
  cases m
  case lit l =>
    cases l <;> simp only [NodeF.map, NodeF.scode] at hc <;> try cases hc
    simp only [NodeF.tree, Lit.term, Term.scode, Option.map_eq_none_iff.1 hc]; rfl
  case ctor d k as =>
    simp only [NodeF.map, NodeF.scode, Array.toList_map, List.map_map] at hc
    split at hc
    · cases hc
    rename_i hf
    simp only [NodeF.tree, Term.scode]
    rcases hs : Term.scodes dts vars lit pars as.toList with _ | ys
    · rfl
    · have hf' : ¬ fieldsOf dts d k = some (ys.map (·.1)) := by
        rw [Term.scodes_fst _ _ hs]; simpa [Function.comp_def] using hf
      simp only [hf', ↓reduceIte, Option.bind_some]; rfl
  case app f as => cases f <;> rfl
  all_goals simp only [NodeF.map, NodeF.scode] at hc
  all_goals (try split at hc) <;> (try cases hc)
  all_goals simp [NodeF.tree, Term.scode, NodeF.sort, *]

/-- A node with a child that has no variant has none. -/
theorem Term.scodeS_kids_none {pars : List SmtSort} {m : NodeF (Σ s, Term s)} (hm : m.Typed)
    (hk : (m.kids.zip (NodeF.kidPars pars (m.map (·.1)))).mapM (fun p => Term.scodeS dts vars lit p.2 p.1) = none) :
    Term.scodeS dts vars lit pars ⟨m.sort, m.tree hm⟩ = none := by
  rw [Term.scodeS, Option.map_eq_none_iff]
  cases m
  case ctor d k as =>
    simp only [NodeF.kidPars, NodeF.map, NodeF.kids, Array.toList_map, List.map_map, Function.comp_def] at hk
    rw [mapM_zip_const (fun p x => Term.scodeS dts vars lit p x), ← Term.scodes_map, Option.map_eq_none_iff] at hk
    simp only [NodeF.tree, Term.scode, hk, Option.bind_none]; rfl
  case call s b as =>
    simp only [NodeF.kidPars, NodeF.map, NodeF.kids, Array.toList_map, List.zip_cons_cons, List.map_map,
      Function.comp_def] at hk
    rw [mapM_cons_none, mapM_zip_const (fun p x => Term.scodeS dts vars lit p x), ← Term.scodes_map,
      Option.map_eq_none_iff] at hk
    simp only [NodeF.tree, Term.scode]
    rcases hk with hk | hk
    · rw [Term.scode_cast_none hk]
      cases Term.scodes dts vars lit pars as.toList <;> rfl
    · rw [hk]; rfl
  case app f as => cases f <;> rfl
  case lit l => cases l <;> simp [NodeF.kids, NodeF.kidPars, NodeF.map] at hk
  all_goals simp only [NodeF.kidPars, NodeF.map, NodeF.kids, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_left, List.mapM_nil] at hk
  all_goals simp only [mapM_cons_none, List.mapM_nil, Option.pure_def, reduceCtorEq, or_false] at hk
  all_goals simp only [NodeF.tree, Term.scode]
  case ite => rcases hk with hk | hk | hk <;> (simp [Term.scode_cast_none hk]; try rfl)
  all_goals first
    | (rw [Term.scode_cast_none hk]; rfl)
    | (rcases hk with hk | hk <;> (simp [Term.scode_cast_none hk]; try rfl))

/-- A node's variant is its operator's variant over its children's: where the operator's variant is `c` and the
children's are the children of `m'`, a node shaped as `c`, the variant is `m'`'s tree. -/
theorem Term.scodeS_tree {pars : List SmtSort} {m m' c : NodeF (Σ s, Term s)} (hm : m.Typed) (hm' : m'.Typed)
    (hc : NodeF.scode dts vars lit pars (m.map fun x => (x, x.1)) = some c)
    (hk : (m.kids.zip (NodeF.kidPars pars (m.map (·.1)))).mapM (fun p => Term.scodeS dts vars lit p.2 p.1) =
      some m'.kids)
    (hs : m'.map (fun _ => ()) = c.map (fun _ => ())) :
    Term.scodeS dts vars lit pars ⟨m.sort, m.tree hm⟩ = some ⟨m'.sort, m'.tree hm'⟩ := by
  cases m
  case lit l =>
    cases l <;> simp only [NodeF.map, NodeF.scode] at hc
    case str x =>
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hc
      cases m' <;> simp [NodeF.map] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp [Term.scodeS, NodeF.tree, Lit.term, Term.scode, hv, NodeF.sort, Lit.sort]
    all_goals
      cases hc
      cases m' <;> simp [NodeF.map] at hs
      subst hs; rfl
  case ctor d k as =>
    simp only [NodeF.map, NodeF.scode, Array.toList_map, List.map_map, Function.comp_def] at hc
    split at hc
    · rename_i hf
      cases hc
      cases m' <;> simp [NodeF.map] at hs
      obtain ⟨rfl, rfl, has⟩ := hs
      rename_i as'
      simp only [NodeF.kidPars, NodeF.map, NodeF.kids, Array.toList_map, List.map_map, Function.comp_def] at hk
      rw [mapM_zip_const (fun p x => Term.scodeS dts vars lit p x), ← Term.scodes_map] at hk
      obtain ⟨ys, hys, e⟩ := Option.map_eq_some_iff.1 hk
      simp only [Term.scodeS, NodeF.tree, Term.scode, hys, Option.bind_some, Term.scodes_fst _ _ hys, hf, ↓reduceIte,
        e]
      rfl
    · cases hc
  case call s b as =>
    simp only [NodeF.map, NodeF.scode, Option.some.injEq] at hc
    subst hc
    cases m' <;> simp [NodeF.map] at hs
    obtain ⟨rfl, -⟩ := hs
    rename_i b' as'
    simp only [NodeF.kidPars, NodeF.map, NodeF.kids, Array.toList_map, List.zip_cons_cons, List.map_map,
      Function.comp_def, mapM_cons_some] at hk
    obtain ⟨hb, hk⟩ := hk
    rw [mapM_zip_const (fun p x => Term.scodeS dts vars lit p x), ← Term.scodes_map] at hk
    obtain ⟨ys, hys, e⟩ := Option.map_eq_some_iff.1 hk
    simp only [Term.scodeS, NodeF.tree, Term.scode]
    rw [Term.scode_cast hb, hys]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, e]
    rfl
  case app f as => cases f <;> simp [NodeF.map, NodeF.scode] at hc
  case len a =>
    simp only [NodeF.map, NodeF.scode, Option.some.injEq] at hc
    subst hc
    cases m' <;> simp [NodeF.map] at hs
    rename_i n f as'
    cases f <;> simp at hs
    simp only [NodeF.kidPars, NodeF.map, NodeF.kids, List.map_cons, List.map_nil, List.zip_cons_cons,
      List.zip_nil_left, NodeF.vector_one, mapM_cons_some, List.mapM_nil, Option.pure_def, and_true] at hk
    simp only [Term.scodeS, NodeF.tree, Term.scode, Term.scode_cast hk, Option.map_some]
    rfl
  case cat a b =>
    simp only [NodeF.map, NodeF.scode, Option.some.injEq] at hc
    subst hc
    cases m' <;> simp [NodeF.map] at hs
    rename_i n f as'
    cases f <;> simp at hs
    simp only [NodeF.kidPars, NodeF.map, NodeF.kids, List.map_cons, List.map_nil, List.zip_cons_cons,
      List.zip_nil_left, NodeF.vector_two, mapM_cons_some, List.mapM_nil, Option.pure_def, and_true] at hk
    simp only [Term.scodeS, NodeF.tree, Term.scode, Term.scode_cast hk.1, Term.scode_cast hk.2, Option.pure_def]
    rfl
  case ite s x a b =>
    simp only [NodeF.map, NodeF.scode, Option.some.injEq] at hc
    subst hc
    cases m' <;> simp [NodeF.map] at hs
    subst hs
    simp only [NodeF.kidPars, NodeF.map, NodeF.kids, List.map_cons, List.map_nil, List.zip_cons_cons,
      List.zip_nil_left, mapM_cons_some, List.mapM_nil, Option.pure_def, and_true] at hk
    simp only [Term.scodeS, NodeF.tree, Term.scode]
    rw [Term.scode_cast hk.1, Term.scode_cast hk.2.1, Term.scode_cast hk.2.2]
    rfl
  case var s n =>
    simp only [NodeF.map, NodeF.scode] at hc
    split at hc
    · rename_i hv
      cases hc
      cases m' <;> simp [NodeF.map] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp [Term.scodeS, NodeF.tree, Term.scode, hv, NodeF.sort]
    · cases hc
  case param s n =>
    simp only [NodeF.map, NodeF.scode] at hc
    split at hc
    · rename_i hv
      cases hc
      cases m' <;> simp [NodeF.map] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp [Term.scodeS, NodeF.tree, Term.scode, hv, NodeF.sort]
    · cases hc
  case sel s d k j a =>
    simp only [NodeF.map, NodeF.scode] at hc
    split at hc
    · rename_i hv
      cases hc
      cases m' <;> simp [NodeF.map] at hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      simp only [NodeF.kidPars, NodeF.map, NodeF.kids, List.map_cons, List.map_nil, List.zip_cons_cons,
        List.zip_nil_left, mapM_cons_some, List.mapM_nil, Option.pure_def, and_true] at hk
      simp only [Term.scodeS, NodeF.tree, Term.scode]
      rw [Term.scode_cast hk]
      simp [hv, NodeF.sort]
    · cases hc
  case is d k a =>
    simp only [NodeF.map, NodeF.scode, Option.some.injEq] at hc
    subst hc
    cases m' <;> simp [NodeF.map] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp only [NodeF.kidPars, NodeF.map, NodeF.kids, List.map_cons, List.map_nil, List.zip_cons_cons,
      List.zip_nil_left, mapM_cons_some, List.mapM_nil, Option.pure_def, and_true] at hk
    simp only [Term.scodeS, NodeF.tree, Term.scode]
    rw [Term.scode_cast hk]
    rfl
  case eq s a b =>
    simp only [NodeF.map, NodeF.scode, Option.some.injEq] at hc
    subst hc
    cases m' <;> simp [NodeF.map] at hs
    subst hs
    simp only [NodeF.kidPars, NodeF.map, NodeF.kids, List.map_cons, List.map_nil, List.zip_cons_cons,
      List.zip_nil_left, mapM_cons_some, List.mapM_nil, Option.pure_def, and_true] at hk
    simp only [Term.scodeS, NodeF.tree, Term.scode]
    rw [Term.scode_cast hk.1, Term.scode_cast hk.2]
    rfl
  case not a =>
    simp only [NodeF.map, NodeF.scode, Option.some.injEq] at hc
    subst hc
    cases m' <;> simp [NodeF.map] at hs
    simp only [NodeF.kidPars, NodeF.map, NodeF.kids, List.map_cons, List.map_nil, List.zip_cons_cons,
      List.zip_nil_left, mapM_cons_some, List.mapM_nil, Option.pure_def, and_true] at hk
    simp only [Term.scodeS, NodeF.tree, Term.scode]
    rw [Term.scode_cast hk]
    rfl
  all_goals simp only [NodeF.map, NodeF.scode, Option.some.injEq] at hc
  all_goals subst hc
  all_goals cases m' <;> simp [NodeF.map] at hs
  all_goals simp only [NodeF.kidPars, NodeF.map, NodeF.kids, List.map_cons, List.map_nil, List.zip_cons_cons,
      List.zip_nil_left, mapM_cons_some, List.mapM_nil, Option.pure_def, and_true] at hk
  all_goals simp only [Term.scodeS, NodeF.tree, Term.scode]
  all_goals rw [Term.scode_cast hk.1, Term.scode_cast hk.2]
  all_goals rfl

end

section
variable (dts : List Datatype) (vars : List SmtSort) (lit : String → Option Nat)

/-- Variants of `E`'s nodes coded in `A` so far, by a node's id and the parameters' sorts it was coded at: the id of
its variant, or none where it has none; its variant's tree in `A` is the variant of its tree in `E`
(`Term.scodeS`). -/
abbrev SCodeMemo (E A : TermTable) :=
  IdMemo (Nat × List SmtSort) (Option Nat) fun k r =>
    k.1 < E.size ∧ (∀ j ∈ r, j < A.size) ∧ Term.scodeS dts vars lit k.2 (E.unfold k.1) = r.map A.unfold

variable {dts vars lit}

/-- The memo in tables that keep `E` and `A`. -/
def SCodeMemo.grow {E E' A A' : TermTable} (m : SCodeMemo dts vars lit E A) (hE : E.Le E') (hA : A.Le A') :
    SCodeMemo dts vars lit E' A' :=
  m.weaken fun k r ⟨hi, hj, he⟩ => ⟨hE.lt hi, fun j hj' => hA.lt (hj j hj'), by
    rw [TermTable.unfold_le hE hi, he]
    cases r with
    | none => rfl
    | some j => simp [TermTable.unfold_le hA (hj j rfl)]⟩

variable (dts vars lit)

/-- The coder's state, over the table `E` it codes from: the table the variants are built in and the memo true of
both. -/
structure SCoding (E : TermTable) where
  tab : TermTable
  memo : SCodeMemo dts vars lit E tab

/-- `st` grown to hold the variant of `E`'s node `i` at the parameters' sorts `pars`, where it has one. -/
abbrev SCoded {E : TermTable} (st : SCoding dts vars lit E) (pars : List SmtSort) (i : Nat) :=
  {r : SCoding dts vars lit E × Option Nat // st.tab.Le r.1.tab ∧ (∀ j ∈ r.2, j < r.1.tab.size) ∧
    Term.scodeS dts vars lit pars (E.unfold i) = r.2.map r.1.tab.unfold}

/-- `st` grown to hold the variant of each of `E`'s nodes `ps`, where all have one. -/
abbrev SCodedAll {E : TermTable} (st : SCoding dts vars lit E) (ps : List (Nat × List SmtSort)) :=
  {r : SCoding dts vars lit E × Option (List Nat) // st.tab.Le r.1.tab ∧ (∀ js ∈ r.2, ∀ j ∈ js, j < r.1.tab.size) ∧
    ps.mapM (fun p => Term.scodeS dts vars lit p.2 (E.unfold p.1)) = r.2.map (·.map r.1.tab.unfold)}

/-- Each of `ps` coded by `f` in turn, up to the first that has no variant. -/
def SCoding.codeAll {E : TermTable} (b : Nat)
    (f : (st : SCoding dts vars lit E) → (p : Nat × List SmtSort) → p.1 < b → SCoded dts vars lit st p.2 p.1) :
    (st : SCoding dts vars lit E) → (ps : List (Nat × List SmtSort)) → (∀ p ∈ ps, p.1 < b) →
      SCodedAll dts vars lit st ps
  | st, [], _ => ⟨(st, some []), TermTable.Le.refl _, by simp, rfl⟩
  | st, p :: ps, h => match f st p (h p List.mem_cons_self) with
    | ⟨(s1, none), h1⟩ => ⟨(s1, none), h1.1, by simp, by simp [List.mapM_cons, h1.2.2]⟩
    | ⟨(s1, some j), h1⟩ => match SCoding.codeAll b f s1 ps (fun q hq => h q (List.mem_cons_of_mem _ hq)) with
      | ⟨(s2, none), h2⟩ => ⟨(s2, none), h1.1.trans h2.1, by simp, by simp [List.mapM_cons, h1.2.2, h2.2.2]⟩
      | ⟨(s2, some js), h2⟩ =>
        have hj : j < s1.tab.size := h1.2.1 j rfl
        ⟨(s2, some (j :: js)), h1.1.trans h2.1, by
          simp only [Option.mem_def, Option.some.injEq, List.mem_cons, forall_eq', forall_eq_or_imp]
          exact ⟨h2.1.lt hj, h2.2.1 js rfl⟩, by
          simp [List.mapM_cons, h1.2.2, h2.2.2, TermTable.unfold_le h2.1 hj]⟩

/-- The variant of `E`'s node `i` at the parameters' sorts `pars`: the memo's, else built from its children's in
`st`'s table and remembered. -/
def SCoding.code {E : TermTable} (st : SCoding dts vars lit E) (pars : List SmtSort) (i : Nat) (hi : i < E.size) :
    SCoded dts vars lit st pars i :=
  match st.memo.find? (i, pars) with
  | some ⟨r, hr⟩ => ⟨(st, r), TermTable.Le.refl _, hr.2.1, hr.2.2⟩
  | none =>
    let n := E.node i hi
    have hT := TermTable.typed_node hi
    have hu := TermTable.unfold_node hi
    have hsv : ((n.map E.unfold).map fun x => (x, x.1)) =
        (n.map fun j => (j, E.sortAt j)).map fun p => (E.unfold p.1, p.2) := by
      simp only [NodeF.map_map, Function.comp_def, TermTable.unfold_fst]
    match hc : NodeF.scode dts vars lit pars (n.map fun j => (j, E.sortAt j)) with
    | none =>
      have he : Term.scodeS dts vars lit pars (E.unfold i) = none := by
        rw [hu]; exact Term.scodeS_none hT (by rw [hsv, NodeF.scode_map E.unfold, hc]; rfl)
      ⟨(⟨st.tab, st.memo.set (i, pars) none ⟨hi, by simp, he⟩⟩, none), TermTable.Le.refl _, by simp, he⟩
    | some c =>
      let kp := NodeF.kidPars pars (n.map E.sortAt)
      let ps := n.kids.zip kp
      have hb : ∀ p ∈ ps, p.1 < i := fun p hp => E.node_below hi (List.of_mem_zip hp).1
      have hkeq : ((n.map E.unfold).kids.zip
          (NodeF.kidPars pars ((n.map E.unfold).map (·.1)))).mapM
            (fun p => Term.scodeS dts vars lit p.2 p.1) =
          ps.mapM (fun p => Term.scodeS dts vars lit p.2 (E.unfold p.1)) := by
        simp only [ps, kp, NodeF.kids_map, NodeF.map_map, Function.comp_def, TermTable.unfold_fst, List.zip_map_left,
          List.mapM_map]
        rfl
      match SCoding.codeAll dts vars lit i (fun st' p hp => st'.code p.2 p.1 (by omega)) st ps hb with
      | ⟨(s1, none), h1⟩ =>
        have he : Term.scodeS dts vars lit pars (E.unfold i) = none := by
          rw [hu]; exact Term.scodeS_kids_none hT (by rw [hkeq, h1.2.2]; rfl)
        ⟨(⟨s1.tab, s1.memo.set (i, pars) none ⟨hi, by simp, he⟩⟩, none), h1.1, by simp, he⟩
      | ⟨(s1, some cs), h1⟩ =>
        have hcs : ∀ j ∈ cs, j < s1.tab.size := h1.2.1 cs rfl
        have hk : ((n.map E.unfold).kids.zip
            (NodeF.kidPars pars ((n.map E.unfold).map (·.1)))).mapM
              (fun p => Term.scodeS dts vars lit p.2 p.1) = some (cs.map s1.tab.unfold) := by
          rw [hkeq, h1.2.2]; rfl
        have hl : cs.length = c.kids.length := by
          have := Term.mapM_scodeS_length hk
          simp only [List.length_map, List.length_zip, NodeF.kids_map, NodeF.kidPars_length] at this
          rw [NodeF.scode_kids hc, NodeF.kids_map, List.length_map, List.length_map, this, Nat.min_self]
        have hsorts : cs.map s1.tab.sortAt = n.kids.map fun j => (E.sortAt j).code := by
          have := Term.mapM_scodeS_fst hk
          rw [map_zip_fst (fun x : Σ s, Term s => x.1.code) _ _ (by simp [NodeF.kidPars_length])] at this
          simpa [List.map_map, Function.comp_def, ← TermTable.sortAt_eq] using this
        have ha : Seg.Fits s1.tab.get? s1.tab.size (c.setKids cs hl) :=
          NodeF.scode_fits (TermTable.get?_node hi) hc hl hcs hsorts
        match s1.tab.mk (c.setKids cs hl) ha with
        | ⟨(tab', j), hle, hget⟩ =>
          have he : Term.scodeS dts vars lit pars (E.unfold i) = some (tab'.unfold j) := by
            rw [hu, TermTable.unfold_get hget]
            refine Term.scodeS_tree hT (TermTable.typed_unfold hget) (c := c.map E.unfold)
              (by rw [hsv, NodeF.scode_map E.unfold, hc]; rfl) ?_ ?_
            · rw [hk, NodeF.kids_map, NodeF.kids_setKids]
              exact congrArg some (List.map_congr_left fun j hj => (TermTable.unfold_le hle (hcs j hj)).symm)
            · rw [NodeF.map_map, NodeF.map_map]
              exact NodeF.setKids_shape c cs hl
          have hj : j < tab'.size := TermTable.get?_lt hget
          ⟨(⟨tab', (s1.memo.grow (TermTable.Le.refl _) hle).set (i, pars) (some j)
            ⟨hi, by simpa using hj, he⟩⟩, some j), h1.1.trans hle, by simpa using hj, he⟩
termination_by i

/-- `E`'s nodes `ids` coded at no parameters, up to the first that has no variant. -/
def SCoding.codeRoots {E : TermTable} (st : SCoding dts vars lit E) (ids : List Nat) (h : ∀ i ∈ ids, i < E.size) :
    SCodedAll dts vars lit st (ids.map (·, [])) :=
  SCoding.codeAll dts vars lit E.size (fun st' p hp => SCoding.code dts vars lit st' p.2 p.1 hp) st (ids.map (·, [])) (by simpa using h)

end

namespace TermTable

/-- The integer variable `n`, in `t`. -/
def intVar (t : TermTable) (n : Nat) : {r : TermTable × Nat // t.Le r.1 ∧ r.2 < r.1.size ∧ r.1.unfold r.2 = ⟨.int, .var n⟩} :=
  match t.mk (.var .int n) (fits_of (by simp [NodeF.wants, NodeF.kids])) with
  | ⟨(t', i), hle, hget⟩ => ⟨(t', i), hle, get?_lt hget, by rw [unfold_get hget]; rfl⟩

/-- `var a < var b`, in `t`. -/
def ltVars (t : TermTable) (a b : Nat) :
    {r : TermTable × Nat // t.Le r.1 ∧ r.2 < r.1.size ∧ r.1.unfold r.2 = ⟨.bool, .lt (.var a) (.var b)⟩} :=
  match t.intVar a with
  | ⟨(t1, ia), h1⟩ => match t1.intVar b with
    | ⟨(t2, ib), h2⟩ =>
      have ua : t2.unfold ia = ⟨.int, .var a⟩ := (unfold_le h2.1 h1.2.1).trans h1.2.2
      have ha : Seg.Fits t2.get? t2.size (.lt ia ib) := fits_of fun p hp => by
        simp only [NodeF.wants, NodeF.kids, NodeF.kidSorts, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
          List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨h2.1.lt h1.2.1, fun s hs => by cases hs; rw [sortAt_eq, ua]⟩
        · exact ⟨h2.2.1, fun s hs => by cases hs; rw [sortAt_eq, h2.2.2]⟩
      match t2.mk (.lt ia ib) ha with
      | ⟨(t3, i), hle, hget⟩ => ⟨(t3, i), h1.1.trans (h2.1.trans hle), get?_lt hget, by
          rw [unfold_get hget]
          exact (sigma_tree (m' := .lt ⟨.int, .var a⟩ ⟨.int, .var b⟩) (by
            simp only [NodeF.map, unfold_le hle (h2.1.lt h1.2.1), unfold_le hle h2.2.1, ua, h2.2.2]) _
            (by intro p hp s hs; simp [NodeF.wants, NodeF.kids, NodeF.kidSorts] at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hs <;> rfl)).trans rfl⟩

/-- The comparisons `litOrder` asserts of the pairs `ps`, in `t`. -/
def orderIds (lits : List String) (base : Nat) (t : TermTable) : (ps : List (String × String)) →
    {r : TermTable × List Nat // t.Le r.1 ∧ (∀ j ∈ r.2, j < r.1.size) ∧ r.2.map r.1.unfold =
      (ps.filterMap fun (a, b) => if a < b then do
        pure (Term.lt (.var (← litVar lits base a)) (.var (← litVar lits base b))) else none).map (⟨.bool, ·⟩)}
  | [] => ⟨(t, []), Le.refl _, by simp, rfl⟩
  | (a, b) :: ps =>
    match hl : (if a < b then (litVar lits base a).bind fun x => (litVar lits base b).map fun y => (x, y) else none) with
    | none =>
      match orderIds lits base t ps with
      | ⟨r, hr⟩ => ⟨r, hr.1, hr.2.1, by
          rw [hr.2.2, List.filterMap_cons]
          split at hl
          · rename_i hab
            simp only [hab, ite_true]
            cases hx : litVar lits base a <;> cases hy : litVar lits base b <;> simp_all
          · rename_i hab; simp [hab]⟩
    | some (x, y) =>
      match t.ltVars x y with
      | ⟨(t1, i), h1⟩ => match orderIds lits base t1 ps with
        | ⟨(t2, is), h2⟩ => ⟨(t2, i :: is), h1.1.trans h2.1, by
            simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨h2.1.lt h1.2.1, h2.2.1⟩, by
            rw [List.map_cons, h2.2.2, unfold_le h2.1 h1.2.1, h1.2.2, List.filterMap_cons]
            split at hl
            · rename_i hab
              simp only [hab, ite_true]
              cases hx : litVar lits base a <;> cases hy : litVar lits base b <;> simp_all
            · cases hl⟩

end TermTable

section
variable (dts : List Datatype) (vars : List SmtSort) (lit : String → Option Nat)

/-- Coding the trees of a script's assertions is coding its assertions. -/
theorem Term.scodeS_trees : (ctx : List (Term .bool)) →
    (ctx.map fun c => (⟨.bool, c⟩ : Σ s, Term s)).mapM (Term.scodeS dts vars lit []) =
      (ctx.mapM (fun c : Term .bool => c.scode dts vars lit [])).map (List.map (⟨.bool, ·⟩))
  | [] => rfl
  | c :: ctx => by
    simp only [List.map_cons, List.mapM_cons, Term.scodeS_trees ctx, Term.scodeS]
    cases c.scode dts vars lit [] <;> cases ctx.mapM (fun c : Term .bool => c.scode dts vars lit []) <;> rfl

/-- Where `E`'s nodes `ids` hold the trees of `ctx` and their variants, coded at no parameters, are `cs`, the trees at
`cs` are those of `ctx`'s variants. -/
theorem Term.scodeRoots_trees {E A : TermTable} {ids cs : List Nat} {ctx : List (Term .bool)}
    (hm : ids.map E.unfold = ctx.map (⟨.bool, ·⟩))
    (e : (ids.map (·, [])).mapM (fun p => Term.scodeS dts vars lit p.2 (E.unfold p.1)) = some (cs.map A.unfold)) :
    ∃ ps, ctx.mapM (fun c : Term .bool => c.scode dts vars lit []) = some ps ∧
      cs.map A.unfold = ps.map (⟨.bool, ·⟩) := by
  rw [List.mapM_map] at e
  simp only [Function.comp_def] at e
  rw [show (fun x : Nat => Term.scodeS dts vars lit [] (E.unfold x)) = Term.scodeS dts vars lit [] ∘ E.unfold from rfl,
    ← List.mapM_map, hm, Term.scodeS_trees] at e
  rcases hp : ctx.mapM (fun c : Term .bool => c.scode dts vars lit []) with _ | ps
  · rw [hp] at e; cases e
  · rw [hp] at e
    exact ⟨ps, rfl, (Option.some.inj e).symm⟩

end

end Tazuna.Smt
