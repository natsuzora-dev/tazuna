import Tazuna.Smt.Sent

namespace Tazuna.Smt

/-- `k` strings in increasing order strictly between `lo` and `hi` (none: no bound); none where fewer exist. Between
`s` and `s ++ "\u{0}"` there is none, so the order of strings is not dense; `fuel` bounds the recursion, which drops a
character of `hi` each time. With no `hi` one step is enough, so the strings after every literal never depend on it. -/
def between : Nat → Option (List Char) → Option (List Char) → Nat → Option (List (List Char))
  | _, _, _, 0 => some []
  | _, some lo, none, k => some ((List.range k).map fun j => lo ++ List.replicate (j + 1) 'z')
  | 0, _, _, _ => none
  | fuel + 1, none, hi, k + 1 =>
    if hi == some [] then none else (between fuel (some []) hi k).map ([] :: ·)
  | fuel + 1, some lo, some hi, k =>
    if lo.isPrefixOf hi then
      match hi.drop lo.length with
      | [] => none
      | r :: rs =>
        if 0 < r.toNat then some ((List.range k).map fun j => lo ++ Char.ofNat (r.toNat - 1) :: List.replicate j 'z')
        else if rs.isEmpty then none
        else (between fuel (some []) (some rs) k).map (·.map fun x => lo ++ '\x00' :: x)
    else if lo < hi then some ((List.range k).map fun j => lo ++ List.replicate (j + 1) 'z')
    else none

#guard between 1 none none 3 = some [[], ['z'], ['z', 'z']]

/-- A string for each code, in the codes' order, each literal's code its literal: the codes between two literals'
codes get strings between the literals where there are enough, the others strings after every string given. -/
def strictStrings (litCodes : List (Int × String)) (codes : List Int) : List (Int × String) := Id.run do
  let lits := litCodes.map fun (n, s) => (n, s.toList)
  let all := ((codes ++ lits.map (·.1)).toArray.qsort (· < ·)).toList.eraseDups
  let mut out : List (Int × List Char) := lits
  let mut left : List Int := []
  let mut lo : Option (List Char) := none
  let mut run : List Int := []
  for n in all do
    match lits.lookup n with
    | some s =>
      match between (s.length + 1) lo (some s) run.length with
      | some ss => out := out ++ run.zip ss
      | none => left := left ++ run
      lo := some s
      run := []
    | none => run := run ++ [n]
  match between 1 lo none run.length with
  | some ss => out := out ++ run.zip ss
  | none => left := left ++ run
  let top := out.foldl (fun m (_, s) => if m < s then s else m) []
  out := out ++ left.zipIdx.map fun (n, j) => (n, top ++ List.replicate (j + 1) 'z')
  return out.map fun (n, s) => (n, String.ofList s)

/-- A builder of one constant, from any table. -/
abbrev ConstB (s : SmtSort) := (t : TermTable) → Grown t (TmIn · s)

section
variable (dts : List Datatype)

mutual
/-- The constant at sort `s` whose value is `w`, the string of code `n` being `str n`; none where `w` is not of
sort `s`. -/
def fixTerm (str : Int → Option Str) : (s : SmtSort) → Val → Option (ConstB s)
  | .str, .int n => (str n).map fun x _ => G.str x
  | .int, .int n => some fun _ => G.int n
  | .bool, .bool b => some fun _ => G.lit b
  | .dt d, .ctor e k ws => do
    let fs ← fieldsOf dts e k
    guard (fs.length = ws.length)
    if e = d then
      let args ← fixTerms str fs ws
      pure fun t => (args t).bind fun _ as => G.ctor d k as
    else none
  | _, _ => none
/-- The constants at sorts `fs` whose values are `ws`, as `fixTerm` gives each. -/
def fixTerms (str : Int → Option Str) : List SmtSort → List Val → Option ((t : TermTable) → Grown t ArgsIn)
  | f :: fs, w :: ws => do
    let a ← fixTerm str f w
    let as ← fixTerms str fs ws
    pure fun t => (a t).bind fun _ x => (as _).bind fun hl xs =>
      .pure ⟨⟨f, (x.lift hl).tm⟩ :: xs.args, fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact (x.lift hl).valid
        · exact xs.valid y hy⟩
  | _, _ => some fun _ => .pure ⟨[], fun _ h => nomatch h⟩
end

mutual
/-- Assertions that fix `x`, of sort `s`, to the value `w` where it is not a string, field by field. -/
def looseFix {t : TermTable} : (s : SmtSort) → TmIn t s → Val → Grown t GoalsIn
  | .int, x, .int n => (G.int n).bind fun hl i => (G.eq (x.lift hl) i).bind fun _ e => .pure ⟨[e.tm], fun _ h =>
      List.mem_singleton.1 h ▸ e.valid⟩
  | .bool, x, .bool b => (G.lit b).bind fun hl i => (G.eq (x.lift hl) i).bind fun _ e => .pure ⟨[e.tm], fun _ h =>
      List.mem_singleton.1 h ▸ e.valid⟩
  | .dt d, x, .ctor e k ws => if e = d then match fieldsOf dts d k with
      | some fs => (G.is d k x).bind fun hl i => (looseFixes d k (x.lift hl) 0 fs ws).bind fun hl' xs =>
        .pure (⟨[(i.lift hl').tm], fun _ h => List.mem_singleton.1 h ▸ (i.lift hl').valid⟩ ++ xs)
      | none => .pure ⟨[], fun _ h => nomatch h⟩
    else .pure ⟨[], fun _ h => nomatch h⟩
  | _, _, _ => .pure ⟨[], fun _ h => nomatch h⟩
def looseFixes {t : TermTable} (d k : Nat) (x : TmIn t (.dt d)) : Nat → List SmtSort → List Val → Grown t GoalsIn
  | j, f :: fs, w :: ws => (G.sel (s := f) d k j x).bind fun hl y => (looseFix f y w).bind fun hl' as =>
    (looseFixes d k (x.lift (hl.trans hl')) (j + 1) fs ws).bind fun hl'' bs => .pure (as.lift hl'' ++ bs)
  | _, _, _ => .pure ⟨[], fun _ h => nomatch h⟩
end

/-- The loose fixings of the inputs `ins`, each read as its variable, in order. -/
def looseAll {t : TermTable} : List (Nat × SmtSort × Val) → Grown t GoalsIn
  | [] => .pure ⟨[], fun _ h => nomatch h⟩
  | (n, s, w) :: ins => (G.var s n).bind fun _ x => (looseFix dts s x w).bind fun _ as =>
    (looseAll ins).bind fun hl bs => .pure (as.lift hl ++ bs)

def strCodes : SmtSort → Val → List Int
  | .str, .int n => [n]
  | .dt _, .ctor e k ws => match fieldsOf dts e k with
    | some fs => (fs.zip ws).attach.flatMap fun ⟨(f, w), _⟩ => strCodes f w
    | none => []
  | _, _ => []
decreasing_by
  have := List.of_mem_zip ‹_›
  have := List.sizeOf_lt_of_mem this.2
  simp_wf; omega

/-- The fixings to confirm the variant's model `vs` by, in the order to try: strict, where every value fits, then
loose. `vars` are the exact script's variables and `lits` its literals, whose variables the variant adds after
them. -/
def confirmations (vars : List SmtSort) (lits : List String) (vs : List (Nat × Val)) : List Fixing :=
  let base := vars.length
  let inputs := vars.zipIdx.filterMap fun (s, n) => (vs.lookup n).map (n, s, ·)
  let litCodes := lits.zipIdx.filterMap fun (x, i) => match vs.lookup (base + i) with
    | some (.int n) => some (n, x)
    | _ => none
  let codes := inputs.flatMap fun (_, s, w) => strCodes dts s w
  let named := strictStrings litCodes codes
  let strict := inputs.mapM fun (n, s, w) =>
    (fixTerm dts (fun c => (named.lookup c).bind Str.of?) s w).map fun b => (⟨s, n, b⟩ : Σ s, Nat × ConstB s)
  let loose : Fixing := ⟨fun _ => looseAll dts inputs⟩
  let strictFix (xs : List (Σ s, Nat × ConstB s)) : Fixing :=
    ⟨fun _ => G.mapT TmIn.plain Tm.Valid.le xs fun _ p _ => (G.var p.1 p.2.1).bind fun _ x => (p.2.2 _).bind fun hl y => G.eq (x.lift hl) y⟩
  (if inputs.length = vars.length && litCodes.length = lits.length then (strict.map strictFix).toList else []) ++ [loose]

end

end Tazuna.Smt
