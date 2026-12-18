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
  | .shared h t => t.scode pars |>.map (Term.shared h)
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

mutual
def litsInto {s : SmtSort} : Term s → Std.HashSet UInt64 × Std.HashSet String → Std.HashSet UInt64 × Std.HashSet String
  | .str x, (seen, acc) => (seen, acc.insert x)
  | .shared h t, (seen, acc) => if seen.contains h then (seen, acc) else t.litsInto (seen.insert h, acc)
  | .not a, st | .len a, st | .is _ _ a, st | .sel _ _ _ a, st => a.litsInto st
  | .and a b, st | .or a b, st | .lt a b, st | .le a b, st | .add a b, st | .sub a b, st
  | .mul a b, st | .div a b, st | .mod a b, st | .cat a b, st | .slt a b, st => b.litsInto (a.litsInto st)
  | .eq a b, st => b.litsInto (a.litsInto st)
  | .ite c a b, st => b.litsInto (a.litsInto (c.litsInto st))
  | .ctor _ _ args, st => Term.litsIntos args st
  | .app _ args, st => args.litsIntos st
  | .call b args, st => Term.litsIntos args (b.litsInto st)
  | .var _, st | .int _, st | .bool _, st | .param _, st => st
def litsIntos : List (Σ s, Term s) → Std.HashSet UInt64 × Std.HashSet String → Std.HashSet UInt64 × Std.HashSet String
  | [], st => st
  | ⟨_, t⟩ :: ts, st => Term.litsIntos ts (t.litsInto st)
def _root_.Tazuna.Smt.IntArgs.litsIntos {n : Nat} : IntArgs n → Std.HashSet UInt64 × Std.HashSet String → Std.HashSet UInt64 × Std.HashSet String
  | .nil, st => st
  | .cons t ts, st => ts.litsIntos (t.litsInto st)
end

end Term

/-- Where the literal walk over assertions stands: the `shared` terms it walked, by hash, and the literals it met. -/
abbrev LitWalk := Std.HashSet UInt64 × Std.HashSet String

def LitWalk.add (w : LitWalk) (ts : List (Term .bool)) : LitWalk := ts.foldl (fun st t => t.litsInto st) w

/-- The literals met, sorted. -/
def LitWalk.lits (w : LitWalk) : List String := (w.2.toArray.qsort (· < ·)).toList

def TreeScript.lits (s : TreeScript) : List String := (LitWalk.add ({}, {}) s.asserts).lits

/-- Where the literal walk over a table's nodes stands: the ids it walked and the literals it met. -/
structure IdLitWalk where
  seen : Std.HashSet Nat := {}
  lits : Std.HashSet String := {}

/-- The literals met, sorted. -/
def IdLitWalk.sorted (w : IdLitWalk) : List String := (w.lits.toArray.qsort (· < ·)).toList

/-- The literals at and below `i` added to `w`, each node walked once. -/
def TermTable.litsAt (t : TermTable) (i : Nat) (w : IdLitWalk) : IdLitWalk :=
  if w.seen.contains i then w
  else match h : t.get? i with
    | none => w
    | some n =>
      let w := n.kids.toList.attach.foldl (fun w (j : {j // j ∈ n.kids.toList}) =>
        have : j.1 < i := (t.wf.fits i n h).below j.1 (Array.mem_toList_iff.1 j.2)
        t.litsAt j.1 w) { w with seen := w.seen.insert i }
      match n.op with
      | .str x => { w with lits := w.lits.insert x }
      | _ => w
termination_by i

/-- The walk continued over the assertions `xs`. -/
def TermTable.litsAdd (t : TermTable) (w : IdLitWalk) (xs : List (Tm .bool)) : IdLitWalk :=
  xs.foldl (fun w x => t.litsAt x.id w) w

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

/-- The parameters' sorts each child of a node is coded at, from the children's sorts `ks`: a call's body at its
arguments' sorts, any other child at the node's `pars`. -/
def Op.kidPars (pars : List SmtSort) : Op → List SmtSort → List (List SmtSort)
  | .call, _ :: as => as :: as.map fun _ => pars
  | _, ks => ks.map fun _ => pars

theorem Op.kidPars_length (pars : List SmtSort) (op : Op) (ks : List SmtSort) : (op.kidPars pars ks).length = ks.length := by
  unfold Op.kidPars; split <;> simp

section
variable (dts : List Datatype) (vars : List SmtSort) (lit : String → Option Nat)

/-- A tree's variant (`Term.scode`), at its coded sort. -/
def Term.scodeS (pars : List SmtSort) (x : Σ s, Term s) : Option (Σ s, Term s) :=
  (x.2.scode dts vars lit pars).map (⟨x.1.code, ·⟩)

/-- The operator and sort of the variant of a node of sort `s` whose children's sorts are `ks`; none where the node
has none, whatever its children's are. -/
def Op.scode (pars : List SmtSort) : Op → SmtSort → List SmtSort → Option (Op × SmtSort)
  | .var n, s, _ => if vars[n]? = some s then some (.var n, s.code) else none
  | .param i, s, _ => if pars[i]? = some s then some (.param i, s.code) else none
  | .str x, _, _ => (lit x).map fun i => (.var i, .int)
  | .app _, _, _ => none
  | .len, _, _ => some (.app 1, .int)
  | .cat, _, _ => some (.app 0, .int)
  | .slt, _, _ => some (.lt, .bool)
  | .ctor e k, _, ks => if fieldsOf dts e k = some ks then some (.ctor e k, .dt e) else none
  | .sel e k j, s, _ => if fieldSort? dts e k j = some s then some (.sel e k j, s.code) else none
  | op, s, _ => some (op, s.code)

/-- The variants of a node's children, each at the parameters' sorts `Op.kidPars` gives it. -/
def Term.scodeKids (pars : List SmtSort) (op : Op) (ks : List (Σ s, Term s)) : Option (List (Σ s, Term s)) :=
  (ks.zip (op.kidPars pars (ks.map (·.1)))).mapM fun x => Term.scodeS dts vars lit x.2 x.1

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

/-- A node's variant is its operator's variant over its children's. -/
theorem Term.scodeS_build (pars : List SmtSort) {op : Op} {s : SmtSort} {ks : List (Σ s, Term s)}
    (h : op.fits s (ks.map (·.1)) = true) :
    Term.scodeS dts vars lit pars (op.build s ks) = (Op.scode dts vars lit pars op s (ks.map (·.1))).bind fun r =>
      (Term.scodeKids dts vars lit pars op ks).map (r.1.build r.2) := by
  cases op
  case ctor d k =>
    simp only [Op.fits, beq_iff_eq] at h
    subst h
    have hm := Term.scodes_map dts vars lit (pars := pars) ks
    simp only [Term.scodeKids, Op.kidPars, List.map_map, Function.comp_def, mapM_zip_const]
    rw [← hm]
    simp only [Op.build, Term.scodeS, Term.scode, Op.scode]
    rcases hs : Term.scodes dts vars lit pars ks with _ | ys
    · split <;> simp
    · have := Term.scodes_fst dts vars lit ks ys hs
      simp only [Option.bind_some, Option.map_some, this]
      split <;> simp [Op.build]
  case call =>
    rcases ks with _ | ⟨⟨sb, b⟩, as⟩
    · simp [Op.fits] at h
    simp only [Op.fits, List.map_cons, List.head?_cons, beq_iff_eq, Option.some.injEq] at h
    subst h
    have hm := Term.scodes_map dts vars lit (pars := pars) as
    simp only [Term.scodeKids, Op.kidPars, List.map_cons, List.zip_cons_cons, List.mapM_cons, List.map_map,
      Function.comp_def, mapM_zip_const]
    rw [← hm]
    simp only [Op.build, Op.asSort_self, Term.scodeS, Term.scode, Op.scode, Option.bind_some]
    cases Term.scodes dts vars lit pars as <;> cases b.scode dts vars lit (as.map (·.1)) <;> simp [Op.build]
  all_goals
    rcases ks with _ | ⟨⟨s₁, a⟩, _ | ⟨⟨s₂, b⟩, _ | ⟨⟨s₃, c⟩, ks⟩⟩⟩ <;> simp [Op.fits] at h <;>
      repeat' (first | (obtain ⟨h₁, h⟩ := h; subst h₁) | subst h)
  all_goals (try (rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
  all_goals simp only [Term.scodeS, Op.scode, Term.scodeKids, Op.kidPars, List.map_nil, List.map_cons, List.zip_nil_left,
    List.zip_cons_cons, List.mapM_nil, List.mapM_cons]
  case str.nil x => rcases hl : lit x.1 with _ | v <;> simp [Op.build, Term.scode, hl]
  all_goals first
    | (split <;> simp_all [Op.build, Term.scode]; done)
    | (simp [Op.build, Term.scode]; done)
    | (rcases ha : Term.scode dts vars lit pars a with _ | _ <;> simp [Op.build, Term.scode, ha]; done)
    | (rcases ha : Term.scode dts vars lit pars a with _ | _ <;> simp [Op.build, Term.scode, ha]; split <;> simp [*])
    | (rcases ha : Term.scode dts vars lit pars a with _ | _ <;> rcases hb : Term.scode dts vars lit pars b with _ | _ <;>
        simp [Op.build, Term.scode, ha, hb]; done)
    | (rcases ha : Term.scode dts vars lit pars a with _ | _ <;> rcases hb : Term.scode dts vars lit pars b with _ | _ <;>
        rcases hc : Term.scode dts vars lit pars c with _ | _ <;> simp [Op.build, Term.scode, ha, hb, hc]; done)

theorem Term.scodeS_fst {pars : List SmtSort} {x y : Σ s, Term s} (h : Term.scodeS dts vars lit pars x = some y) :
    y.1 = x.1.code := by
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
  rfl

theorem Term.scodeKids_fst {pars : List SmtSort} {op : Op} {ks cs : List (Σ s, Term s)}
    (h : Term.scodeKids dts vars lit pars op ks = some cs) : cs.map (·.1) = ks.map (·.1.code) := by
  have hz : ∀ (zs : List ((Σ s, Term s) × List SmtSort)) (cs : List (Σ s, Term s)),
      zs.mapM (fun x => Term.scodeS dts vars lit x.2 x.1) = some cs → cs.map (·.1) = zs.map (·.1.1.code) := by
    intro zs
    induction zs with
    | nil => intro cs h; cases h; rfl
    | cons z zs ih =>
      intro cs h
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨y, hy, ys, hys, rfl⟩ := h
      simp [Term.scodeS_fst dts vars lit hy, ih ys hys]
  have := hz _ cs h
  rw [this, show (fun x : (Σ s, Term s) × List SmtSort => x.1.1.code) = (fun x : Σ s, Term s => x.1.code) ∘ Prod.fst
    from rfl, ← List.map_map, List.map_fst_zip (by simp [Op.kidPars_length])]

/-- A node's variant is well typed where the node is. -/
theorem Op.scode_fits {pars : List SmtSort} {op : Op} {s : SmtSort} {ks : List SmtSort} {r : Op × SmtSort}
    (h : op.fits s ks = true) (hs : Op.scode dts vars lit pars op s ks = some r) :
    r.1.fits r.2 (ks.map SmtSort.code) = true ∧ r.2 = s.code := by
  cases op
  all_goals simp only [Op.scode] at hs
  case str => obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hs; simp_all [Op.fits]
  case app => cases hs
  all_goals (try split at hs) <;> (try (simp only [Option.some.injEq] at hs; subst hs))
  all_goals first
    | (cases hs; done)
    | (rcases ks with _ | ⟨a, _ | ⟨b, _ | ⟨c, ks⟩⟩⟩ <;> simp_all [Op.fits])

theorem Term.strips_eq : (ts : List (Σ s, Term s)) → Term.strips ts = ts.map fun x => ⟨x.1, x.2.strip⟩
  | [] => rfl
  | ⟨_, _⟩ :: ts => by simp [Term.strips, Term.strips_eq ts]

mutual
/-- Coding a tree without its `shared` markers codes the tree and drops them. -/
theorem Term.scode_strip (pars : List SmtSort) {s : SmtSort} : (t : Term s) →
    t.strip.scode dts vars lit pars = (t.scode dts vars lit pars).map Term.strip
  | .shared _ t => by
    simp only [Term.strip, Term.scode, Term.scode_strip pars t, Option.map_map]; rfl
  | .var _ | .param _ => by
    simp only [Term.strip, Term.scode]; split <;> simp [Term.strip]
  | .int _ | .bool _ => rfl
  | .str _ => by simp only [Term.strip, Term.scode]; cases lit _ <;> rfl
  | .app .. => rfl
  | .not a | .len a | .is _ _ a => by
    simp only [Term.strip, Term.scode, Term.scode_strip pars a]; cases a.scode dts vars lit pars <;> rfl
  | .sel _ _ _ a => by
    simp only [Term.strip, Term.scode, Term.scode_strip pars a]
    cases a.scode dts vars lit pars with
    | none => rfl
    | some _ => simp only [Option.map_some, Option.bind_some]; split <;> rfl
  | .and a b | .or a b | .lt a b | .le a b | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .cat a b
  | .slt a b | .eq a b => by
    simp only [Term.strip, Term.scode, Term.scode_strip pars a, Term.scode_strip pars b]
    cases a.scode dts vars lit pars <;> cases b.scode dts vars lit pars <;> rfl
  | .ite c a b => by
    simp only [Term.strip, Term.scode, Term.scode_strip pars a, Term.scode_strip pars b, Term.scode_strip pars c]
    cases c.scode dts vars lit pars <;> cases a.scode dts vars lit pars <;> cases b.scode dts vars lit pars <;> rfl
  | .ctor _ _ args => by
    simp only [Term.strip, Term.scode, Term.scodes_strips pars args]
    cases Term.scodes dts vars lit pars args with
    | none => rfl
    | some _ =>
      simp only [Option.map_some, Option.bind_some, List.map_map, Function.comp_def]
      split <;> simp [Term.strip, Term.strips_eq]
  | .call b args => by
    simp only [Term.strip, Term.scode, Term.scodes_strips pars args]
    rw [show (Term.strips args).map (·.1) = args.map (·.1) by simp [Term.strips_eq]]
    rw [Term.scode_strip (args.map (·.1)) b]
    cases Term.scodes dts vars lit pars args <;> cases b.scode dts vars lit (args.map (·.1)) <;>
      simp [Term.strip, Term.strips_eq]
theorem Term.scodes_strips (pars : List SmtSort) : (ts : List (Σ s, Term s)) →
    Term.scodes dts vars lit pars (Term.strips ts) =
      (Term.scodes dts vars lit pars ts).map (List.map fun y => ⟨y.1, y.2.strip⟩)
  | [] => rfl
  | ⟨_, t⟩ :: ts => by
    simp only [Term.strips, Term.scodes, Term.scode_strip pars t, Term.scodes_strips pars ts]
    cases t.scode dts vars lit pars <;> cases Term.scodes dts vars lit pars ts <;> rfl
end

end

/-- Variants coded so far, by a node's id and the parameters' sorts it was coded at: the id of its variant, or none
where it has none. -/
abbrev SCodeMemo := Std.HashMap (Nat × List SmtSort) (Option Nat)

section
variable (dts : List Datatype) (vars : List SmtSort) (lit : String → Option Nat)

/-- The memo is true of `E` and `A`: each node it holds is in `E`, and its variant's tree in `A` is the variant of its
tree in `E` (`Term.scodeS`). -/
def SCodeMemo.Ok (E A : TermTable) (m : SCodeMemo) : Prop :=
  ∀ i pars r, m[(i, pars)]? = some r →
    i < E.size ∧ (∀ j ∈ r, j < A.size) ∧ Term.scodeS dts vars lit pars (E.unfold i) = r.map A.unfold

theorem SCodeMemo.ok_empty (E A : TermTable) : SCodeMemo.Ok dts vars lit E A {} := by
  intro i pars r h; simp at h

variable {dts vars lit}

theorem SCodeMemo.Ok.le {E E' A A' : TermTable} {m : SCodeMemo} (h : SCodeMemo.Ok dts vars lit E A m)
    (hE : E.Le E') (hA : A.Le A') : SCodeMemo.Ok dts vars lit E' A' m := by
  intro i pars r hr
  obtain ⟨hi, hj, he⟩ := h i pars r hr
  refine ⟨hE.lt hi, fun j hj' => hA.lt (hj j hj'), ?_⟩
  rw [TermTable.unfold_le hE hi, he]
  cases r with
  | none => rfl
  | some j => simp [TermTable.unfold_le hA (hj j rfl)]

theorem SCodeMemo.Ok.insert {E A : TermTable} {m : SCodeMemo} (h : SCodeMemo.Ok dts vars lit E A m) {i : Nat}
    {pars : List SmtSort} {r : Option Nat} (hi : i < E.size) (hj : ∀ j ∈ r, j < A.size)
    (he : Term.scodeS dts vars lit pars (E.unfold i) = r.map A.unfold) :
    SCodeMemo.Ok dts vars lit E A (m.insert (i, pars) r) := by
  intro i' pars' r' hr
  rw [Std.HashMap.getElem?_insert] at hr
  split at hr
  · rename_i e
    simp only [beq_iff_eq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    cases hr
    exact ⟨hi, hj, he⟩
  · exact h i' pars' r' hr

variable (dts vars lit)

/-- The coder's state, over the table `E` it codes from: the table the variants are built in and the memo true of
both. -/
structure SCoding (E : TermTable) where
  tab : TermTable
  memo : SCodeMemo
  ok : SCodeMemo.Ok dts vars lit E tab memo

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
  match hm : st.memo[(i, pars)]? with
  | some r => ⟨(st, r), TermTable.Le.refl _, (st.ok i pars r hm).2.1, (st.ok i pars r hm).2.2⟩
  | none =>
    match hn : E.get? i with
    | none => absurd hn (by obtain ⟨n, h⟩ := TermTable.get?_of_lt hi; simp [h])
    | some n =>
      let ks := n.kids.toList.map E.sortAt
      have hks : (n.kids.toList.map E.unfold).map (·.1) = ks := by
        simp [ks, List.map_map, Function.comp_def, TermTable.unfold_fst]
      have hE : Term.scodeS dts vars lit pars (E.unfold i) = (Op.scode dts vars lit pars n.op n.sort ks).bind fun r =>
          ((n.kids.toList.zip (n.op.kidPars pars ks)).mapM fun p => Term.scodeS dts vars lit p.2 (E.unfold p.1)).map
            (r.1.build r.2) := by
        rw [TermTable.unfold_get hn, Term.scodeS_build dts vars lit pars (TermTable.fits_unfold hn), hks,
          Term.scodeKids, hks, List.zip_map_left, List.mapM_map]
        rfl
      match ho : Op.scode dts vars lit pars n.op n.sort ks with
      | none =>
        have he : Term.scodeS dts vars lit pars (E.unfold i) = none := by rw [hE, ho]; rfl
        ⟨(⟨st.tab, st.memo.insert (i, pars) none, st.ok.insert hi (by simp) he⟩, none), TermTable.Le.refl _, by simp, he⟩
      | some r =>
        have hb : ∀ p ∈ n.kids.toList.zip (n.op.kidPars pars ks), p.1 < i := fun p hp =>
          (E.wf.fits i n hn).below p.1 (Array.mem_toList_iff.1 (List.of_mem_zip hp).1)
        match SCoding.codeAll dts vars lit i (fun st' p hp => st'.code p.2 p.1 (by omega)) st
            (n.kids.toList.zip (n.op.kidPars pars ks)) hb with
        | ⟨(s1, none), h1⟩ =>
          have he : Term.scodeS dts vars lit pars (E.unfold i) = none := by rw [hE, ho, h1.2.2]; rfl
          ⟨(⟨s1.tab, s1.memo.insert (i, pars) none, s1.ok.insert hi (by simp) he⟩, none), h1.1, by simp, he⟩
        | ⟨(s1, some cs), h1⟩ =>
          have hcs : ∀ j ∈ cs, j < s1.tab.size := h1.2.1 cs rfl
          have hk : Term.scodeKids dts vars lit pars n.op (n.kids.toList.map E.unfold) = some (cs.map s1.tab.unfold) := by
            rw [Term.scodeKids, hks, List.zip_map_left, List.mapM_map]
            exact h1.2.2
          have hfit := Op.scode_fits dts vars lit (by rw [← hks]; exact TermTable.fits_unfold hn) ho
          have ha : s1.tab.accepts r.1 r.2 cs.toArray = true := by
            simp only [TermTable.accepts, Bool.and_eq_true, List.all_toArray, List.all_eq_true, decide_eq_true_eq]
            refine ⟨hcs, ?_⟩
            have e : cs.map s1.tab.sortAt = ks.map SmtSort.code := by
              have := Term.scodeKids_fst dts vars lit hk
              simp only [List.map_map, Function.comp_def, ← TermTable.sortAt_eq] at this
              rw [this]
              simp [ks, List.map_map, Function.comp_def]
            rw [e]; exact hfit.1
          match hmk : s1.tab.mk r.1 r.2 cs.toArray ha with
          | ⟨(tab', j), hle, hget⟩ =>
            have hu : tab'.unfold j = r.1.build r.2 (cs.map s1.tab.unfold) := by
              have e := s1.tab.unfold_mk r.1 r.2 cs.toArray ha
              rw [hmk] at e
              simpa using e
            have he : Term.scodeS dts vars lit pars (E.unfold i) = some (tab'.unfold j) := by
              rw [hE, ho, h1.2.2, hu]; rfl
            have hj : j < tab'.size := TermTable.get?_lt hget
            ⟨(⟨tab', s1.memo.insert (i, pars) (some j), (s1.ok.le (TermTable.Le.refl _) hle).insert hi
              (by simpa using hj) he⟩, some j), h1.1.trans hle, by simpa using hj, he⟩
termination_by i

/-- `E`'s nodes `ids` coded at no parameters, up to the first that has no variant. -/
def SCoding.codeRoots {E : TermTable} (st : SCoding dts vars lit E) (ids : List Nat) (h : ∀ i ∈ ids, i < E.size) :
    SCodedAll dts vars lit st (ids.map (·, [])) :=
  SCoding.codeAll dts vars lit E.size (fun st' p hp => SCoding.code dts vars lit st' p.2 p.1 hp) st (ids.map (·, [])) (by simpa using h)

end

namespace TermTable

/-- The integer variable `n`, in `t`. -/
def intVar (t : TermTable) (n : Nat) : {r : TermTable × Nat // t.Le r.1 ∧ r.2 < r.1.size ∧ r.1.unfold r.2 = ⟨.int, .var n⟩} :=
  have ha : t.accepts (.var n) .int #[] = true := by simp [accepts, Op.fits]
  match h : t.mk (.var n) .int #[] ha with
  | ⟨(t', i), hle, hget⟩ => ⟨(t', i), hle, get?_lt hget, by
      have e := t.unfold_mk (.var n) .int #[] ha
      rw [h] at e
      simpa [Op.build] using e⟩

/-- `var a < var b`, in `t`. -/
def ltVars (t : TermTable) (a b : Nat) :
    {r : TermTable × Nat // t.Le r.1 ∧ r.2 < r.1.size ∧ r.1.unfold r.2 = ⟨.bool, .lt (.var a) (.var b)⟩} :=
  match t.intVar a with
  | ⟨(t1, ia), h1⟩ => match t1.intVar b with
    | ⟨(t2, ib), h2⟩ =>
      have ua : t2.unfold ia = ⟨.int, .var a⟩ := (unfold_le h2.1 h1.2.1).trans h1.2.2
      have ha : t2.accepts .lt .bool #[ia, ib] = true := by
        simp [accepts, Op.fits, h2.1.lt h1.2.1, h2.2.1, sortAt_eq, ua, h2.2.2]
      match h : t2.mk .lt .bool #[ia, ib] ha with
      | ⟨(t3, i), hle, hget⟩ => ⟨(t3, i), h1.1.trans (h2.1.trans hle), get?_lt hget, by
          have e := t2.unfold_mk .lt .bool #[ia, ib] ha
          rw [h] at e
          simpa [Op.build, ua, h2.2.2] using e⟩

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

/-- Coding the trees of a script's assertions, which hold no `shared` markers, is coding its assertions. -/
theorem Term.scodeS_strips : (ctx : List (Term .bool)) →
    (ctx.map fun c => (⟨.bool, c.strip⟩ : Σ s, Term s)).mapM (Term.scodeS dts vars lit []) =
      (ctx.mapM (fun c : Term .bool => c.scode dts vars lit [])).map (List.map fun y => ⟨.bool, y.strip⟩)
  | [] => rfl
  | c :: ctx => by
    simp only [List.map_cons, List.mapM_cons, Term.scodeS_strips ctx, Term.scodeS, Term.scode_strip]
    cases c.scode dts vars lit [] <;> cases ctx.mapM (fun c : Term .bool => c.scode dts vars lit []) <;> rfl

/-- Where `E`'s nodes `ids` hold the trees of `ctx` and their variants, coded at no parameters, are `cs`, the trees at
`cs` are those of `ctx`'s variants. -/
theorem Term.scodeRoots_trees {E A : TermTable} {ids cs : List Nat} {ctx : List (Term .bool)}
    (hm : ids.map E.unfold = ctx.map fun c => ⟨.bool, c.strip⟩)
    (e : (ids.map (·, [])).mapM (fun p => Term.scodeS dts vars lit p.2 (E.unfold p.1)) = some (cs.map A.unfold)) :
    ∃ ps, ctx.mapM (fun c : Term .bool => c.scode dts vars lit []) = some ps ∧
      cs.map A.unfold = ps.map fun y => ⟨.bool, y.strip⟩ := by
  rw [List.mapM_map] at e
  simp only [Function.comp_def] at e
  rw [show (fun x : Nat => Term.scodeS dts vars lit [] (E.unfold x)) = Term.scodeS dts vars lit [] ∘ E.unfold from rfl,
    ← List.mapM_map, hm, Term.scodeS_strips] at e
  rcases hp : ctx.mapM (fun c : Term .bool => c.scode dts vars lit []) with _ | ps
  · rw [hp] at e; cases e
  · rw [hp] at e
    exact ⟨ps, rfl, (Option.some.inj e).symm⟩

end

theorem litOrder_strip (lits : List String) (base : Nat) : (litOrder lits base).map Term.strip = litOrder lits base := by
  unfold litOrder
  rw [List.map_filterMap]
  congr 1
  funext p
  obtain ⟨a, b⟩ := p
  dsimp only
  split
  · cases litVar lits base a <;> cases litVar lits base b <;> rfl
  · rfl

end Tazuna.Smt
