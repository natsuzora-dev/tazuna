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

section
variable (dts : List Datatype)

/-- A coded argument as one of sort `sa` under `f`, of sort `sr`. -/
def scode1 (f : Term → Term) (sa sr : SmtSort) : Option (Term × SmtSort) → Option (Term × SmtSort)
  | some (a, s) => if s = sa then some (f a, sr) else none
  | none => none

/-- Two coded arguments of sorts `sa` and `sb` as one under `f`, of sort `sr`. -/
def scode2 (f : Term → Term → Term) (sa sb sr : SmtSort) : Option (Term × SmtSort) → Option (Term × SmtSort) → Option (Term × SmtSort)
  | some (a, s), some (b, s') => if s = sa ∧ s' = sb then some (f a b, sr) else none
  | _, _ => none

def scodeEq : Option (Term × SmtSort) → Option (Term × SmtSort) → Option (Term × SmtSort)
  | some (a, s), some (b, s') => if s = s' then some (.eq a b, .bool) else none
  | _, _ => none

def scodeIte : Option (Term × SmtSort) → Option (Term × SmtSort) → Option (Term × SmtSort) → Option (Term × SmtSort)
  | some (c, sc), some (a, s), some (b, s') => if sc = .bool ∧ s = s' then some (.ite c a b, s) else none
  | _, _, _ => none

def scodeCtor (e k : Nat) : Option (List (Term × SmtSort)) → Option (Term × SmtSort)
  | some ps => if fieldsOf dts e k = some (ps.map (·.2)) then some (.ctor e k (ps.map (·.1)), .dt e) else none
  | none => none

def scodeIs (e k : Nat) : Option (Term × SmtSort) → Option (Term × SmtSort)
  | some (a, s) => if s = .dt e then some (.is e k a, .bool) else none
  | none => none

def scodeSel (e k j : Nat) : Option (Term × SmtSort) → Option (Term × SmtSort)
  | some (a, s) => if s = .dt e then (fieldSort? dts e k j).map fun f => (.sel e k j a, f) else none
  | none => none

def scodeCons : Option (Term × SmtSort) → Option (List (Term × SmtSort)) → Option (List (Term × SmtSort))
  | some p, some ps => some (p :: ps)
  | _, _ => none

end

mutual
/-- The term with strings as codes, with its sort before coding: a literal `s` is the variable `lit s`, `str.<` is `<`,
`str.++` is `u0` and `str.len` is `u1`. None where the term is not well sorted in `dts` and `vars`, a literal has no
variable, or a reference or a function occurs. -/
def Term.scode (dts : List Datatype) (vars : List SmtSort) (lit : String → Option Nat) : Term → Option (Term × SmtSort)
  | .var n => vars[n]?.map fun s => (.var n, s)
  | .int n => some (.int n, .int)
  | .bool b => some (.bool b, .bool)
  | .str s => (lit s).map fun i => (.var i, .str)
  | .app .. => none
  | .not a => scode1 .not .bool .bool (a.scode dts vars lit)
  | .len a => scode1 (fun a => .app UFn.len.num [a]) .str .int (a.scode dts vars lit)
  | .and a b => scode2 .and .bool .bool .bool (a.scode dts vars lit) (b.scode dts vars lit)
  | .or a b => scode2 .or .bool .bool .bool (a.scode dts vars lit) (b.scode dts vars lit)
  | .lt a b => scode2 .lt .int .int .bool (a.scode dts vars lit) (b.scode dts vars lit)
  | .le a b => scode2 .le .int .int .bool (a.scode dts vars lit) (b.scode dts vars lit)
  | .add a b => scode2 .add .int .int .int (a.scode dts vars lit) (b.scode dts vars lit)
  | .sub a b => scode2 .sub .int .int .int (a.scode dts vars lit) (b.scode dts vars lit)
  | .mul a b => scode2 .mul .int .int .int (a.scode dts vars lit) (b.scode dts vars lit)
  | .div a b => scode2 .div .int .int .int (a.scode dts vars lit) (b.scode dts vars lit)
  | .mod a b => scode2 .mod .int .int .int (a.scode dts vars lit) (b.scode dts vars lit)
  | .cat a b => scode2 (fun a b => .app UFn.cat.num [a, b]) .str .str .str (a.scode dts vars lit) (b.scode dts vars lit)
  | .slt a b => scode2 .lt .str .str .bool (a.scode dts vars lit) (b.scode dts vars lit)
  | .eq a b => scodeEq (a.scode dts vars lit) (b.scode dts vars lit)
  | .ite c a b => scodeIte (c.scode dts vars lit) (a.scode dts vars lit) (b.scode dts vars lit)
  | .ctor e k args => scodeCtor dts e k (Term.scodes dts vars lit args)
  | .is e k a => scodeIs e k (a.scode dts vars lit)
  | .sel e k j a => scodeSel dts e k j (a.scode dts vars lit)
  | .shared _ h t => (t.scode dts vars lit).map fun (t, s) => (.shared s.code h t, s)
def Term.scodes (dts : List Datatype) (vars : List SmtSort) (lit : String → Option Nat) :
    List Term → Option (List (Term × SmtSort))
  | [] => some []
  | t :: ts => scodeCons (t.scode dts vars lit) (Term.scodes dts vars lit ts)
end

/-! Coding with sharing: each shared term once, so equal shared terms come out as one object. The coding runs on
typed terms and gives typed terms, a term of sort `s` one of `s.code`; `Term.scode` of the erasure is its meaning
(`TTerm.scodeC_ok`). -/

/-- Shared terms already coded, each code with the sort before coding. -/
abbrev SCodeCache := SharedMap (Option (Σ s : SmtSort, TTerm s.code))

/-- Every entry of the cache is a shared term with its code. -/
abbrev SCodeCache.Ok (dts : List Datatype) (vars : List SmtSort) (lit : String → Option Nat) (c : SCodeCache) : Prop :=
  SharedMap.Ok (fun t r => ∀ x, r = some x → t.2.raw.scode dts vars lit = some (x.2.raw, x.1)) c

namespace TTerm

section
variable (dts : List Datatype) (vars : List SmtSort) (lit : String → Option Nat)

mutual
/-- The term with strings as codes, each shared term coded once (`Term.scode`): none where a variable is used at a
sort other than its declaration's, a constructor's arguments or a selector's result have sorts other than the
datatype's declaration, a literal has no variable, or a function occurs. -/
def scodeC {s : SmtSort} : TTerm s → SCodeCache → Option (TTerm s.code) × SCodeCache
  | @TTerm.shared s h t, c => match c.find? h (TTerm.shared h t) with
    | some r => (r.bind fun x => if e : x.1 = s then some (e ▸ x.2) else none, c)
    | none =>
      let r := t.scodeC c
      let y := r.1.map (TTerm.shared h)
      (y, r.2.add h (TTerm.shared h t) (y.map fun x => ⟨s, x⟩))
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
  | .ctor e k args, c => let r := TTerm.scodesC args c
    (r.1.bind fun ys => if fieldsOf dts e k = some (ys.map (·.1)) then some (.ctor e k (ys.map fun y => ⟨y.1.code, y.2⟩))
      else none, r.2)
  | .is e k a, c => let r := a.scodeC c; (r.1.map (.is e k), r.2)
  | @TTerm.sel s e k j a, c => let r := a.scodeC c
    (r.1.bind fun x => if fieldSort? dts e k j = some s then some (.sel e k j x) else none, r.2)
/-- The terms with strings as codes, each code with the sort before coding. -/
def scodesC : List (Σ s, TTerm s) → SCodeCache → Option (List (Σ s : SmtSort, TTerm s.code)) × SCodeCache
  | [], c => (some [], c)
  | ⟨s, t⟩ :: ts, c =>
    let r := t.scodeC c
    let q := TTerm.scodesC ts r.2
    (do pure (⟨s, ← r.1⟩ :: (← q.1)), q.2)
end

/-- The assertions with strings as codes, each shared term coded once over all of them. -/
def scodeAsserts : List (TTerm .bool) → SCodeCache → Option (List (TTerm .bool)) × SCodeCache
  | [], c => (some [], c)
  | t :: ts, c =>
    let r := t.scodeC dts vars lit c
    let q := scodeAsserts ts r.2
    (do pure ((← r.1) :: (← q.1)), q.2)

end

/-! The string literals of a script, found once per shared term. A literal missing here has no variable, so the
script then has no abstract variant; nothing else rests on the search. -/

mutual
def litsInto {s : SmtSort} : TTerm s → Std.HashSet UInt64 × Std.HashSet String → Std.HashSet UInt64 × Std.HashSet String
  | .str x, (seen, acc) => (seen, acc.insert x)
  | .shared h t, (seen, acc) => if seen.contains h then (seen, acc) else t.litsInto (seen.insert h, acc)
  | .not a, st | .len a, st | .is _ _ a, st | .sel _ _ _ a, st => a.litsInto st
  | .and a b, st | .or a b, st | .lt a b, st | .le a b, st | .add a b, st | .sub a b, st
  | .mul a b, st | .div a b, st | .mod a b, st | .cat a b, st | .slt a b, st => b.litsInto (a.litsInto st)
  | .eq a b, st => b.litsInto (a.litsInto st)
  | .ite c a b, st => b.litsInto (a.litsInto (c.litsInto st))
  | .ctor _ _ args, st => TTerm.litsIntos args st
  | .app _ args, st => args.litsIntos st
  | .var _, st | .int _, st | .bool _, st => st
def litsIntos : List (Σ s, TTerm s) → Std.HashSet UInt64 × Std.HashSet String → Std.HashSet UInt64 × Std.HashSet String
  | [], st => st
  | ⟨_, t⟩ :: ts, st => TTerm.litsIntos ts (t.litsInto st)
def _root_.Tazuna.Smt.IntArgs.litsIntos {n : Nat} : IntArgs n → Std.HashSet UInt64 × Std.HashSet String → Std.HashSet UInt64 × Std.HashSet String
  | .nil, st => st
  | .cons t ts, st => ts.litsIntos (t.litsInto st)
end

end TTerm

/-- The script's string literals in their order, each once. -/
def Script.lits (s : Script) : List String :=
  ((s.asserts.foldl (fun st (t : TTerm .bool) => t.litsInto st) ({}, {})).2.toArray.qsort (· < ·)).toList

/-- Whether the script holds strings: a string sort, or a literal. -/
def Script.hasStrings (s : Script) (lits : List String) : Bool :=
  !lits.isEmpty || s.vars.contains .str || s.datatypes.any (·.ctors.any (·.contains .str))

/-- The variable of literal `x` among `lits`, the variables after the script's own `base` of them. -/
def litVar (lits : List String) (base : Nat) (x : String) : Option Nat := (lits.idxOf? x).map (base + ·)

/-- Each literal's variable below the next literal's, so the codes keep the literals' order. -/
def litOrder (lits : List String) (base : Nat) : List (TTerm .bool) :=
  (lits.zip (lits.drop 1)).filterMap fun (a, b) =>
    if a < b then do pure (.lt (.var (← litVar lits base a)) (.var (← litVar lits base b))) else none

/-- The script with strings as codes (`Term.scode`), declaring `u0` (`str.++`) and `u1` (`str.len`) and a variable
for each of the literals `lits` after its own, all of which a sat answer shows; none where the script holds no
strings, declares functions, or an assertion has no variant (a literal not among `lits` has none).
The literals are data: prove passes the script's own (`Script.lits`), search a depth's, which every cube's goal at
that depth reads from. -/
def Script.absWith (lits : List String) (s : Script) : Option Script := do
  guard s.funs.isEmpty
  guard (s.hasStrings lits)
  let base := s.vars.length
  let ps ← (TTerm.scodeAsserts s.datatypes s.vars (litVar lits base) s.asserts {}).1
  let vars := s.vars.map SmtSort.code ++ lits.map fun _ => SmtSort.int
  let asserts := ps ++ litOrder lits base
  pure ⟨s.datatypes.map Datatype.code, vars, UFn.arities, asserts, List.range (base + lits.length)⟩

end Tazuna.Smt
