import Tazuna.Smt.Example
import Tazuna.Smt.Sent

/-! A model's values as constants to ask a question at, each string code given a string in the codes' order. -/

namespace Tazuna.Smt

/-- A builder of one constant, from any table. -/
abbrev ConstB (s : SmtSort) := (t : TermTable) → Build t (TmIn · s)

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
def fixTerms (str : Int → Option Str) : List SmtSort → List Val → Option ((t : TermTable) → Build t ArgsIn)
  | f :: fs, w :: ws => do
    let a ← fixTerm str f w
    let as ← fixTerms str fs ws
    pure fun t => (a t).bind fun _ x => (as _).bind fun hl xs =>
      .pure (.cons (x.lift hl) xs)
  | _, _ => some fun _ => .pure .nil
end

mutual
/-- Assertions that fix `x`, of sort `s`, to the value `w` where it is not a string, field by field. -/
def looseFix {t : TermTable} : (s : SmtSort) → TmIn t s → Val → Build t GoalsIn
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
def looseFixes {t : TermTable} (d k : Nat) (x : TmIn t (.dt d)) : Nat → List SmtSort → List Val → Build t GoalsIn
  | j, f :: fs, w :: ws => (G.sel (s := f) d k j x).bind fun hl y => (looseFix f y w).bind fun hl' as =>
    (looseFixes d k (x.lift (by le_chain)) (j + 1) fs ws).bind fun hl'' bs => .pure (as.lift hl'' ++ bs)
  | _, _, _ => .pure ⟨[], fun _ h => nomatch h⟩
end

/-- The loose fixings of the inputs `ins`, each read as its variable, in order. -/
def looseAll {t : TermTable} : List (Nat × SmtSort × Val) → Build t GoalsIn
  | [] => .pure ⟨[], fun _ h => nomatch h⟩
  | (n, s, w) :: ins => (G.var s n).bind fun _ x => (looseFix dts s x w).bind fun _ as =>
    (looseAll ins).bind fun hl bs => .pure (as.lift hl ++ bs)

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
    ⟨fun _ => G.mapT TmIn.plain xs fun _ p _ =>
      (G.var p.1 p.2.1).bind fun _ x => (p.2.2 _).bind fun hl y => G.eq (x.lift hl) y⟩
  (if inputs.length = vars.length && litCodes.length = lits.length then (strict.map strictFix).toList else []) ++ [loose]

end

end Tazuna.Smt
