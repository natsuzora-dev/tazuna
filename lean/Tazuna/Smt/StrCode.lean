import Tazuna.Smt.Script

/-! Strings as codes. z3's string theory is slow on most scripts of a realistic spec, though most strings there are
only compared, or put together for an output nobody constrains. So the solver first reads an abstract variant of each
script (`Script.absWith`): every string is an Int, each literal a variable, the order `str.<` is `<`, and `str.++` and
`str.len` are uninterpreted functions (`u0`, `u1`). Literal variables keep the literals' order, so a script that only
compares strings loses nothing.

The variant over-approximates: `abs_model` proves it has a model wherever the script has one, coding the finitely many
strings a model compares by their rank, so an unsat answer to it says the script is unsat (`Unsat`). A sat answer may
come from a model no strings realize, so it is never read as the script's: the engine first asks the exact script
again with the variant's model fixed (over-approximate, confirm, fall back; no refinement loop, so not CEGAR).

The coding of values follows the sorts the script declares (`scodeV`), so it is injective at each sort for every
value, a string and an Int alike: the variant reads as the script does in any model (`scode_denote`), with no proof
that each subterm's value has its sort. -/

namespace Tazuna.Smt

/-- A sort with strings as codes. -/
@[reducible] def SmtSort.code : SmtSort → SmtSort
  | .str => .int
  | s => s

/-- A datatype with strings as codes. -/
def Datatype.code (d : Datatype) : Datatype := ⟨d.ctors.map (·.map SmtSort.code)⟩

/-- The field sorts of constructor `k` of datatype `d`. -/
def fieldsOf (dts : List Datatype) (d k : Nat) : Option (List SmtSort) := dts[d]?.bind (·.ctors[k]?)

/-! Coding with sharing: each shared term once, so equal shared terms come out as one object. The coding runs on
typed terms and gives typed terms, a term of sort `s` one of `s.code`; `Term.scode` is its meaning
(`Term.scodeC_ok`). -/

/-- Shared terms already coded, each code with the sort before coding. -/
abbrev SCodeCache := SharedMap (Option (Σ s : SmtSort, Term s.code))

namespace Term

section
variable (dts : List Datatype) (vars : List SmtSort) (lit : String → Option Nat)

mutual
/-- The term with strings as codes: a literal `s` is the variable `lit s`, `str.<` is `<`, `str.++` is `u0` and
`str.len` is `u1`. None where a variable is used at a sort other than its declaration's, a constructor's arguments or a
selector's result have sorts other than the datatype's declaration, a literal has no variable, or a function occurs. -/
def scode {s : SmtSort} : Term s → Option (Term s.code)
  | .shared h t => t.scode.map (Term.shared h)
  | .var n => if vars[n]? = some s then some (.var n) else none
  | .int n => some (.int n)
  | .bool b => some (.bool b)
  | .str x => (lit x).map fun i => .var i
  | .app .. => none
  | .not a => a.scode.map .not
  | .len a => a.scode.map fun x => .app .len (.cons x .nil)
  | .and a b => do pure (.and (← a.scode) (← b.scode))
  | .or a b => do pure (.or (← a.scode) (← b.scode))
  | .lt a b => do pure (.lt (← a.scode) (← b.scode))
  | .le a b => do pure (.le (← a.scode) (← b.scode))
  | .add a b => do pure (.add (← a.scode) (← b.scode))
  | .sub a b => do pure (.sub (← a.scode) (← b.scode))
  | .mul a b => do pure (.mul (← a.scode) (← b.scode))
  | .div a b => do pure (.div (← a.scode) (← b.scode))
  | .mod a b => do pure (.mod (← a.scode) (← b.scode))
  | .cat a b => do pure (.app .cat (.cons (← a.scode) (.cons (← b.scode) .nil)))
  | .slt a b => do pure (.lt (← a.scode) (← b.scode))
  | .eq a b => do pure (.eq (← a.scode) (← b.scode))
  | .ite x a b => do pure (.ite (← x.scode) (← a.scode) (← b.scode))
  | .ctor e k args => (scodes args).bind fun ys =>
    if fieldsOf dts e k = some (ys.map (·.1)) then some (.ctor e k (ys.map fun y => ⟨y.1.code, y.2⟩)) else none
  | .is e k a => a.scode.map (.is e k)
  | @Term.sel s e k j a => a.scode.bind fun x => if fieldSort? dts e k j = some s then some (.sel e k j x) else none
/-- The terms with strings as codes, each code with the sort before coding. -/
def scodes : List (Σ s, Term s) → Option (List (Σ s : SmtSort, Term s.code))
  | [] => some []
  | ⟨s, t⟩ :: ts => do pure (⟨s, ← t.scode⟩ :: (← scodes ts))
end

mutual
/-- The term with strings as codes, each shared term coded once (`Term.scode`). -/
def scodeC {s : SmtSort} : Term s → SCodeCache → Option (Term s.code) × SCodeCache
  | @Term.shared s h t, c => match c.find? h (Term.shared h t) with
    | some r => (r.bind fun x => if e : x.1 = s then some (e ▸ x.2) else none, c)
    | none =>
      let r := t.scodeC c
      let y := r.1.map (Term.shared h)
      (y, r.2.add h (Term.shared h t) (y.map fun x => ⟨s, x⟩))
  | .var n, c => (if vars[n]? = some s then some (.var n) else none, c)
  | .int n, c => (some (.int n), c)
  | .bool b, c => (some (.bool b), c)
  | .str x, c => ((lit x).map fun i => .var i, c)
  | .app .., c => (none, c)
  | .not a, c => let r := a.scodeC c; (r.1.map .not, r.2)
  | .len a, c => let r := a.scodeC c; (r.1.map fun x => .app .len (.cons x .nil), r.2)
  | .and a b, c => let r := a.scodeC c; let q := b.scodeC r.2; (do pure (.and (← r.1) (← q.1)), q.2)
  | .or a b, c => let r := a.scodeC c; let q := b.scodeC r.2; (do pure (.or (← r.1) (← q.1)), q.2)
  | .lt a b, c => let r := a.scodeC c; let q := b.scodeC r.2; (do pure (.lt (← r.1) (← q.1)), q.2)
  | .le a b, c => let r := a.scodeC c; let q := b.scodeC r.2; (do pure (.le (← r.1) (← q.1)), q.2)
  | .add a b, c => let r := a.scodeC c; let q := b.scodeC r.2; (do pure (.add (← r.1) (← q.1)), q.2)
  | .sub a b, c => let r := a.scodeC c; let q := b.scodeC r.2; (do pure (.sub (← r.1) (← q.1)), q.2)
  | .mul a b, c => let r := a.scodeC c; let q := b.scodeC r.2; (do pure (.mul (← r.1) (← q.1)), q.2)
  | .div a b, c => let r := a.scodeC c; let q := b.scodeC r.2; (do pure (.div (← r.1) (← q.1)), q.2)
  | .mod a b, c => let r := a.scodeC c; let q := b.scodeC r.2; (do pure (.mod (← r.1) (← q.1)), q.2)
  | .cat a b, c => let r := a.scodeC c; let q := b.scodeC r.2
    (do pure (.app .cat (.cons (← r.1) (.cons (← q.1) .nil))), q.2)
  | .slt a b, c => let r := a.scodeC c; let q := b.scodeC r.2; (do pure (.lt (← r.1) (← q.1)), q.2)
  | .eq a b, c => let r := a.scodeC c; let q := b.scodeC r.2; (do pure (.eq (← r.1) (← q.1)), q.2)
  | .ite x a b, c =>
    let r := x.scodeC c
    let q := a.scodeC r.2
    let u := b.scodeC q.2
    (do pure (.ite (← r.1) (← q.1) (← u.1)), u.2)
  | .ctor e k args, c => let r := Term.scodesC args c
    (r.1.bind fun ys => if fieldsOf dts e k = some (ys.map (·.1)) then some (.ctor e k (ys.map fun y => ⟨y.1.code, y.2⟩))
      else none, r.2)
  | .is e k a, c => let r := a.scodeC c; (r.1.map (.is e k), r.2)
  | @Term.sel s e k j a, c => let r := a.scodeC c
    (r.1.bind fun x => if fieldSort? dts e k j = some s then some (.sel e k j x) else none, r.2)
/-- The terms with strings as codes, each code with the sort before coding. -/
def scodesC : List (Σ s, Term s) → SCodeCache → Option (List (Σ s : SmtSort, Term s.code)) × SCodeCache
  | [], c => (some [], c)
  | ⟨s, t⟩ :: ts, c =>
    let r := t.scodeC c
    let q := Term.scodesC ts r.2
    (do pure (⟨s, ← r.1⟩ :: (← q.1)), q.2)
end

/-- The assertions with strings as codes, each shared term coded once over all of them. -/
def scodeAsserts : List (Term .bool) → SCodeCache → Option (List (Term .bool)) × SCodeCache
  | [], c => (some [], c)
  | t :: ts, c =>
    let r := t.scodeC dts vars lit c
    let q := scodeAsserts ts r.2
    (do pure ((← r.1) :: (← q.1)), q.2)

end

/-! The string literals of a script, found once per shared term. A literal missing here has no variable, so the
script then has no abstract variant; nothing else rests on the search. -/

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
  | .var _, st | .int _, st | .bool _, st => st
def litsIntos : List (Σ s, Term s) → Std.HashSet UInt64 × Std.HashSet String → Std.HashSet UInt64 × Std.HashSet String
  | [], st => st
  | ⟨_, t⟩ :: ts, st => Term.litsIntos ts (t.litsInto st)
def _root_.Tazuna.Smt.IntArgs.litsIntos {n : Nat} : IntArgs n → Std.HashSet UInt64 × Std.HashSet String → Std.HashSet UInt64 × Std.HashSet String
  | .nil, st => st
  | .cons t ts, st => ts.litsIntos (t.litsInto st)
end

end Term

/-- The script's string literals in their order, each once. -/
def Script.lits (s : Script) : List String :=
  ((s.asserts.foldl (fun st (t : Term .bool) => t.litsInto st) ({}, {})).2.toArray.qsort (· < ·)).toList

/-- Whether the script holds strings: a string sort, or a literal. -/
def Script.hasStrings (s : Script) (lits : List String) : Bool :=
  !lits.isEmpty || s.vars.contains .str || s.datatypes.any (·.ctors.any (·.contains .str))

/-- The variable of literal `x` among `lits`, the variables after the script's own `base` of them. -/
def litVar (lits : List String) (base : Nat) (x : String) : Option Nat := (lits.idxOf? x).map (base + ·)

/-- Each literal's variable below the next literal's, so the codes keep the literals' order. -/
def litOrder (lits : List String) (base : Nat) : List (Term .bool) :=
  (lits.zip (lits.drop 1)).filterMap fun (a, b) =>
    if a < b then do pure (.lt (.var (← litVar lits base a)) (.var (← litVar lits base b))) else none

/-- The declarations of the abstract variant of `s` with the literals `lits`: the script's own, with strings as
codes, then a variable for each literal. -/
def Script.absBase (s : Script) (lits : List String) : Script :=
  ⟨s.datatypes.map Datatype.code, s.vars.map SmtSort.code ++ lits.map (fun _ => SmtSort.int), true, [],
    List.range (s.vars.length + lits.length)⟩

/-- The script's assertions with strings as codes (`Term.scode`), and the cache they were coded with; none where the
script holds no strings, is an abstract variant already, or an assertion has no variant (a literal not among `lits` has none). -/
def Script.absParts (lits : List String) (s : Script) : Option (List (Term .bool) × SCodeCache) := do
  guard !s.abstract
  guard (s.hasStrings lits)
  let (ps, cache) := Term.scodeAsserts s.datatypes s.vars (litVar lits s.vars.length) s.asserts {}
  pure (← ps, cache)

/-- The script with strings as codes, declaring `u0` (`str.++`) and `u1` (`str.len`) and a variable for each of the
literals `lits` after its own, all of which a sat answer shows; none where `Script.absParts` has none.
The literals are data: prove passes the script's own (`Script.lits`), search a depth's, which every cube's goal at
that depth reads from. -/
def Script.absWith (lits : List String) (s : Script) : Option Script := do
  let (ps, _) ← s.absParts lits
  pure { s.absBase lits with asserts := ps ++ litOrder lits s.vars.length }

theorem Script.absParts_some {lits : List String} {s : Script} {ps : List (Term .bool)} {cache : SCodeCache}
    (h : s.absParts lits = some (ps, cache)) : s.abstract = false ∧ s.hasStrings lits = true ∧
      Term.scodeAsserts s.datatypes s.vars (litVar lits s.vars.length) s.asserts {} = (some ps, cache) := by
  unfold Script.absParts at h
  by_cases h1 : s.abstract = false
  case neg => simp [h1, guard, show (failure : Option Unit) = none from rfl] at h
  by_cases h2 : s.hasStrings lits = true
  case neg => simp [h1, h2, guard, show (failure : Option Unit) = none from rfl] at h
  rcases hp : Term.scodeAsserts s.datatypes s.vars (litVar lits s.vars.length) s.asserts {} with ⟨_ | ps', cache'⟩
  · simp [h1, h2, guard, hp] at h
  simp only [h1, h2, guard, hp, Bool.not_false, ite_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨h1, h2, rfl⟩

end Tazuna.Smt
