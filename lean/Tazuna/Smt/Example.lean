import Tazuna.Smt.Cut

/-! A question's variables, as z3's model of its places says them. -/

namespace Tazuna.Smt

mutual
/-- The value of sort `s` that `w` codes, the string of code `n` being `str n`; none where `w` codes none. -/
def uncode (dts : List Datatype) (str : Int → Option Str) : (s : SmtSort) → Val → Option Val
  | .str, .int n => (str n).map .str
  | .int, .int n => some (.int n)
  | .bool, .bool b => some (.bool b)
  | .dt _, .ctor d k ws => do return .ctor d k (← uncodes dts str (← fieldsOf dts d k) ws)
  | _, _ => none
def uncodes (dts : List Datatype) (str : Int → Option Str) : List SmtSort → List Val → Option (List Val)
  | [], [] => some []
  | s :: ss, w :: ws => do return (← uncode dts str s w) :: (← uncodes dts str ss ws)
  | _, _ => none
end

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

/-- The codes of the strings in a value of a sort. -/
def strCodes (dts : List Datatype) : SmtSort → Val → List Int
  | .str, .int n => [n]
  | .dt _, .ctor e k ws => match fieldsOf dts e k with
    | some fs => (fs.zip ws).attach.flatMap fun ⟨(f, w), _⟩ => strCodes dts f w
    | none => []
  | _, _ => []
decreasing_by
  have := List.of_mem_zip ‹_›
  have := List.sizeOf_lt_of_mem this.2
  simp_wf; omega

/-- `w` with `v` at the end of `path`: the constructor and the field of each selector. -/
def Val.put (v : Val) : (path : List Nat) → (w : Val) → Val
  | _ :: j :: path, .ctor d k ws => .ctor d k (ws.modify j (v.put path))
  | _, _ => v

/-- The values of a question's variables that z3's values `vs` of the terms of `K` give: each place its own, each code a string in
the order of the codes, and some value of its sort for what no place says. -/
def Cut.values {F : TermTable} (K : Cut F) (σ : Sorts) (vs : List (Nat × Val)) : Option (List (Nat × Val)) := do
  let dts := σ.dts.toList
  let blank ← σ.vars.mapM fun s => (Val.some? dts (dts.length + 1) s).map (·.1)
  let said := K.named.toList.zip (vs.map (·.2))
  let texts := said.filterMap fun
    | ((.text, i), .int n) => match F.litAt? i with
      | some (.str x) => some (n, x.val)
      | _ => none
    | _ => none
  let strs := Std.HashMap.ofList (strictStrings texts (said.flatMap fun
    | ((.place _, i), w) => strCodes dts (F.sortAt i) w
    | _ => []))
  let all ← said.foldlM (fun (all : Array Val) x => match x with
    | ((.place (n :: path), i), w) => do
      let v ← uncode dts (fun n => strs[n]? >>= Str.of?) (F.sortAt i) w
      return all.modify n (v.put path)
    | _ => some all) blank
  return (all.toList.drop σ.others.size).zipIdx.map fun x => (x.2, x.1)

end Tazuna.Smt
