import Tazuna.Smt.Script

/-! z3's string theory is slow on most scripts of a realistic spec, though most strings there are only compared, or
put together for an output nobody constrains. -/

namespace Tazuna.Smt

@[reducible] def SmtSort.code : SmtSort → SmtSort
  | .str => .int
  | s => s

def Datatype.code (d : Datatype) : Datatype := ⟨d.ctors.map (·.map SmtSort.code)⟩

def fieldsOf (dts : List Datatype) (d k : Nat) : Option (List SmtSort) := dts[d]?.bind (·.ctors[k]?)

/-- Each shared term's code, with the parameters' sorts it was coded at. -/
abbrev SCodeCache := SharedMap (List SmtSort × Option (Σ s : SmtSort, Term s.code))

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

mutual
def scodeC (pars : List SmtSort) {s : SmtSort} : Term s → SCodeCache → Option (Term s.code) × SCodeCache
  | @Term.shared s h t, c =>
    match (c.find? h (Term.shared h t)).bind fun (ps, r) => if ps == pars then some r else none with
    | some r => (r.bind fun x => if e : x.1 = s then some (e ▸ x.2) else none, c)
    | none =>
      let r := t.scodeC pars c
      let y := r.1.map (Term.shared h)
      (y, r.2.add h (Term.shared h t) (pars, y.map fun x => ⟨s, x⟩))
  | .var n, c => (if vars[n]? = some s then some (.var n) else none, c)
  | .int n, c => (some (.int n), c)
  | .bool b, c => (some (.bool b), c)
  | .str x, c => ((lit x).map fun i => .var i, c)
  | .app .., c => (none, c)
  | .not a, c => let r := a.scodeC pars c; (r.1.map .not, r.2)
  | .len a, c => let r := a.scodeC pars c; (r.1.map fun x => .app .len (.cons x .nil), r.2)
  | .and a b, c => let r := a.scodeC pars c; let q := b.scodeC pars r.2; (do pure (.and (← r.1) (← q.1)), q.2)
  | .or a b, c => let r := a.scodeC pars c; let q := b.scodeC pars r.2; (do pure (.or (← r.1) (← q.1)), q.2)
  | .lt a b, c => let r := a.scodeC pars c; let q := b.scodeC pars r.2; (do pure (.lt (← r.1) (← q.1)), q.2)
  | .le a b, c => let r := a.scodeC pars c; let q := b.scodeC pars r.2; (do pure (.le (← r.1) (← q.1)), q.2)
  | .add a b, c => let r := a.scodeC pars c; let q := b.scodeC pars r.2; (do pure (.add (← r.1) (← q.1)), q.2)
  | .sub a b, c => let r := a.scodeC pars c; let q := b.scodeC pars r.2; (do pure (.sub (← r.1) (← q.1)), q.2)
  | .mul a b, c => let r := a.scodeC pars c; let q := b.scodeC pars r.2; (do pure (.mul (← r.1) (← q.1)), q.2)
  | .div a b, c => let r := a.scodeC pars c; let q := b.scodeC pars r.2; (do pure (.div (← r.1) (← q.1)), q.2)
  | .mod a b, c => let r := a.scodeC pars c; let q := b.scodeC pars r.2; (do pure (.mod (← r.1) (← q.1)), q.2)
  | .cat a b, c => let r := a.scodeC pars c; let q := b.scodeC pars r.2
    (do pure (.app .cat (.cons (← r.1) (.cons (← q.1) .nil))), q.2)
  | .slt a b, c => let r := a.scodeC pars c; let q := b.scodeC pars r.2; (do pure (.lt (← r.1) (← q.1)), q.2)
  | .eq a b, c => let r := a.scodeC pars c; let q := b.scodeC pars r.2; (do pure (.eq (← r.1) (← q.1)), q.2)
  | .ite x a b, c =>
    let r := x.scodeC pars c
    let q := a.scodeC pars r.2
    let u := b.scodeC pars q.2
    (do pure (.ite (← r.1) (← q.1) (← u.1)), u.2)
  | .ctor e k args, c => let r := Term.scodesC pars args c
    (r.1.bind fun ys => if fieldsOf dts e k = some (ys.map (·.1)) then some (.ctor e k (ys.map fun y => ⟨y.1.code, y.2⟩))
      else none, r.2)
  | .is e k a, c => let r := a.scodeC pars c; (r.1.map (.is e k), r.2)
  | @Term.sel s e k j a, c => let r := a.scodeC pars c
    (r.1.bind fun x => if fieldSort? dts e k j = some s then some (.sel e k j x) else none, r.2)
  | .param i, c => (if pars[i]? = some s then some (.param i) else none, c)
  | .call b args, c =>
    let r := Term.scodesC pars args c
    let q := b.scodeC (args.map (·.1)) r.2
    (do pure (.call (← q.1) ((← r.1).map fun y => ⟨y.1.code, y.2⟩)), q.2)
def scodesC (pars : List SmtSort) : List (Σ s, Term s) → SCodeCache → Option (List (Σ s : SmtSort, Term s.code)) × SCodeCache
  | [], c => (some [], c)
  | ⟨s, t⟩ :: ts, c =>
    let r := t.scodeC pars c
    let q := Term.scodesC pars ts r.2
    (do pure (⟨s, ← r.1⟩ :: (← q.1)), q.2)
end

def scodeAsserts : List (Term .bool) → SCodeCache → Option (List (Term .bool)) × SCodeCache
  | [], c => (some [], c)
  | t :: ts, c =>
    let r := t.scodeC dts vars lit [] c
    let q := scodeAsserts ts r.2
    (do pure ((← r.1) :: (← q.1)), q.2)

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

/-- Whether the script reads a string: a literal, a variable, or a datatype a variable's sort reaches. A datatype
nothing reaches, such as the type of an unused local, leaves the script as it is. -/
def TreeScript.hasStrings (s : TreeScript) (lits : List String) : Bool :=
  !lits.isEmpty || s.vars.contains .str ||
    (DatatypeNames.of s.datatypes s.vars).back.toList.any fun g => (s.datatypes[g]?).any (·.ctors.any (·.contains .str))

def litVar (lits : List String) (base : Nat) (x : String) : Option Nat := (lits.idxOf? x).map (base + ·)

def litOrder (lits : List String) (base : Nat) : List (Term .bool) :=
  (lits.zip (lits.drop 1)).filterMap fun (a, b) =>
    if a < b then do pure (.lt (.var (← litVar lits base a)) (.var (← litVar lits base b))) else none

def TreeScript.absBase (s : TreeScript) (lits : List String) : TreeScript :=
  ⟨s.datatypes.map Datatype.code, s.vars.map SmtSort.code ++ lits.map (fun _ => SmtSort.int), true, [],
    List.range (s.vars.length + lits.length)⟩

/-- The script's assertions with strings as codes (`Term.scode`), and the cache they were coded with; none where the
script holds no strings, is an abstract variant already, or an assertion has no variant (a literal not among `lits` has none). -/
def TreeScript.absParts (lits : List String) (s : TreeScript) : Option (List (Term .bool) × SCodeCache) := do
  guard !s.abstract
  guard (s.hasStrings lits)
  let (ps, cache) := Term.scodeAsserts s.datatypes s.vars (litVar lits s.vars.length) s.asserts {}
  pure (← ps, cache)

/-- The script with strings as codes, declaring `u0` (`str.++`) and `u1` (`str.len`) and a variable for each of the
literals `lits` after its own, all of which a sat answer shows; none where `TreeScript.absParts` has none.
The literals are an argument: prove passes the script's own (`TreeScript.lits`), search a depth's, which every cube's goal at
that depth reads from. -/
def TreeScript.absWith (lits : List String) (s : TreeScript) : Option TreeScript := do
  let (ps, _) ← s.absParts lits
  pure { s.absBase lits with asserts := ps ++ litOrder lits s.vars.length }

theorem TreeScript.absParts_some {lits : List String} {s : TreeScript} {ps : List (Term .bool)} {cache : SCodeCache}
    (h : s.absParts lits = some (ps, cache)) : s.abstract = false ∧ s.hasStrings lits = true ∧
      Term.scodeAsserts s.datatypes s.vars (litVar lits s.vars.length) s.asserts {} = (some ps, cache) := by
  unfold TreeScript.absParts at h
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
