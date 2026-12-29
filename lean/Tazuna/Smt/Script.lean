import Tazuna.Smt.Printer
import Tazuna.Smt.Walk
import Tazuna.Smt.Syntax
import Tazuna.Sha256

namespace Tazuna.Smt

def SmtSort.text : SmtSort → String
  | .int => "Int"
  | .bool => "Bool"
  | .str => "String"
  | .dt i => s!"D{i}"

def SmtSort.sexp (s : SmtSort) : SExp := .sym s.text

def Datatype.sexp (i : Nat) (d : Datatype) : SExp :=
  .list [.sym "declare-datatypes", .list [.list [(SmtSort.dt i).sexp, .num 0]],
    .list [.list (d.ctors.zipIdx.map fun (fs, k) =>
      .list (.sym (Name.ctor i k).text :: fs.zipIdx.map fun (f, j) => .list [.sym (Name.sel i k j).text, f.sexp]))]]

def Datatype.text (i : Nat) (d : Datatype) : String := (d.sexp i).print

structure DatatypeNames where
  back : Array Nat
  num : Array (Option Nat)
  /-- How deep a walk goes: one more than the number of datatypes, kept so no walk counts them again. -/
  fuel : Nat

def DatatypeNames.visit (dts : List Datatype) : Nat → DatatypeNames → SmtSort → DatatypeNames
  | fuel + 1, nm, .dt g =>
    match nm.num[g]?.join with
    | some _ => nm
    | none => match dts[g]? with
      | some d =>
        let nm := d.ctors.flatten.foldl (DatatypeNames.visit dts fuel) nm
        if (nm.num[g]?.join).isSome then nm else { nm with back := nm.back.push g, num := nm.num.set! g (some nm.back.size) }
      | none => nm
  | _, nm, _ => nm

def DatatypeNames.reachSort (dts : List Datatype) (nm : DatatypeNames) (s : SmtSort) : DatatypeNames := nm.visit dts nm.fuel s

def DatatypeNames.reach (dts : List Datatype) : DatatypeNames → STerm → DatatypeNames
  | nm, .not a | nm, .len a => nm.reach dts a
  | nm, .and a b | nm, .or a b | nm, .eq a b | nm, .lt a b | nm, .le a b | nm, .add a b | nm, .sub a b
  | nm, .mul a b | nm, .div a b | nm, .mod a b | nm, .cat a b | nm, .slt a b => (nm.reach dts a).reach dts b
  | nm, .ite c a b => ((nm.reach dts c).reach dts a).reach dts b
  | nm, .ctor d _ args => args.attach.foldl (fun nm ⟨a, _⟩ => nm.reach dts a) (nm.reachSort dts (.dt d))
  | nm, .is d _ a | nm, .sel d _ _ a => (nm.reachSort dts (.dt d)).reach dts a
  | nm, .app _ args | nm, .call _ args => args.attach.foldl (fun nm ⟨a, _⟩ => nm.reach dts a) nm
  | nm, _ => nm

def DatatypeNames.of (dts : List Datatype) (vars : List SmtSort) : DatatypeNames :=
  vars.foldl (DatatypeNames.reachSort dts) ⟨#[], Array.replicate dts.length none, dts.length + 1⟩

-- A datatype the text does not declare gets a number past the declared ones, so the solver rejects the script
-- (`Answer.failed`) instead of reading another datatype.
set_option linter.tazuna.silentDefault false in
/-- The number of datatype `g` in the text: the walk numbers every datatype the text reads. -/
def DatatypeNames.name (nm : DatatypeNames) (g : Nat) : Nat := (nm.num[g]?.join).getD (nm.back.size + g)

def SmtSort.rename (f : Nat → Nat) : SmtSort → SmtSort
  | .dt i => .dt (f i)
  | s => s

mutual
def STerm.rename (f : Nat → Nat) : STerm → STerm
  | .not a => .not (a.rename f)
  | .and a b => .and (a.rename f) (b.rename f)
  | .or a b => .or (a.rename f) (b.rename f)
  | .ite c a b => .ite (c.rename f) (a.rename f) (b.rename f)
  | .eq a b => .eq (a.rename f) (b.rename f)
  | .lt a b => .lt (a.rename f) (b.rename f)
  | .le a b => .le (a.rename f) (b.rename f)
  | .add a b => .add (a.rename f) (b.rename f)
  | .sub a b => .sub (a.rename f) (b.rename f)
  | .mul a b => .mul (a.rename f) (b.rename f)
  | .div a b => .div (a.rename f) (b.rename f)
  | .mod a b => .mod (a.rename f) (b.rename f)
  | .len a => .len (a.rename f)
  | .cat a b => .cat (a.rename f) (b.rename f)
  | .slt a b => .slt (a.rename f) (b.rename f)
  | .ctor d k args => .ctor (f d) k (STerm.renames f args)
  | .is d k a => .is (f d) k (a.rename f)
  | .sel d k j a => .sel (f d) k j (a.rename f)
  | .app g args => .app g (STerm.renames f args)
  | .call k args => .call k (STerm.renames f args)
  | t => t
def STerm.renames (f : Nat → Nat) : List STerm → List STerm
  | [] => []
  | t :: ts => t.rename f :: STerm.renames f ts
end

mutual
def Val.named (back : Array Nat) : Val → Option Val
  | .ctor d k args => do pure (.ctor (← back[d]?) k (← Val.nameds back args))
  | v => some v
def Val.nameds (back : Array Nat) : List Val → Option (List Val)
  | [] => some []
  | v :: vs => do pure ((← v.named back) :: (← Val.nameds back vs))
end

def DatatypeNames.linesFrom (nm : DatatypeNames) (dts : List Datatype) (k : Nat) : List String :=
  (List.range' k (nm.back.size - k)).filterMap fun l => nm.back[l]?.bind fun g =>
    dts[g]?.map fun d => (Datatype.mk (d.ctors.map (·.map (SmtSort.rename nm.name)))).text l

/-- What a script means: its declarations and the trees it asserts (`Script.tree`). -/
structure TreeScript where
  datatypes : List Datatype := []
  vars : List SmtSort := []
  abstract : Bool := false
  asserts : List (Term .bool) := []
  shows : List Nat := []

/-- A script over the table `t`: its datatypes and variables, whether it holds each string as an integer and so has
`str.++` and `str.len` as functions (`UFn`), the variables a sat answer shows, and its assertions, nodes of `t`. -/
structure Script (t : TermTable) where
  datatypes : List Datatype := []
  vars : List SmtSort := []
  abstract : Bool := false
  shows : List Nat := []
  asserts : List (Tm .bool) := []
  valid : ∀ x ∈ asserts, x.Valid t

/-- What the script means: its declarations and the trees at its assertions. -/
noncomputable def Script.tree {t : TermTable} (s : Script t) : TreeScript :=
  { datatypes := s.datatypes, vars := s.vars, abstract := s.abstract, asserts := s.asserts.map t.tree,
    shows := s.shows }

/-- The ids of nodes of `t`, each in `t`. -/
theorem Tm.ids_lt {s : SmtSort} {t : TermTable} {xs : List (Tm s)} (h : ∀ x ∈ xs, x.Valid t) :
    ∀ i ∈ xs.map (·.id), i < t.size := fun _ hi => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi; exact (h x hx).1

/-- A script that has a model wherever `P` holds: where it has none, `P` holds nowhere. -/
structure Implied (P : SolverModel → Prop) where
  tab : TermTable
  script : Script tab
  model : ∀ M, P M → ∃ M', WellSorted script.datatypes script.vars M' ∧ ∀ x ∈ script.asserts, tab.Holds M' x

def Implied.of {P P' : SolverModel → Prop} (h : ∀ M, P' M → ∃ N, P N) (w : Implied P) : Implied P' :=
  ⟨w.tab, w.script, fun M hM => (h M hM).elim w.model⟩

def defineLines (dts : List Datatype) : DatatypeNames → Nat → List (SmtSort × STerm) → List String × DatatypeNames
  | nm, _, [] => ([], nm)
  | nm, i, (srt, b) :: ds =>
    let nm' := (nm.reachSort dts srt).reach dts b
    let line := (SExp.list [.sym "define-fun", .sym (Name.def_ i).text, .list [], (srt.rename nm'.name).sexp,
      (b.rename nm'.name).toSExp]).print
    let (rest, nm'') := defineLines dts nm' (i + 1) ds
    (nm'.linesFrom dts nm.back.size ++ line :: rest, nm'')

/-- The datatypes the function's text reads: its parameters', its result's, and those its `let`s and text reach. -/
def FunText.reach (dts : List Datatype) (nm : DatatypeNames) (f : FunText) : DatatypeNames :=
  let nm := (f.params.foldl (DatatypeNames.reachSort dts) nm).reachSort dts f.sort
  (f.lets.foldl (fun nm b => nm.reach dts b) nm).reach dts f.text

/-- `(define-fun f<k> ((p0 S0) ...) R (let ((l0 b0)) (let ((l1 b1)) ... text)))`: the function's `let`s bound in
order, each reading only those before it. -/
def FunText.sexp (nm : DatatypeNames) (k : Nat) (f : FunText) : SExp :=
  let body := f.lets.toList.zipIdx.foldr (fun (b, i) acc =>
    .list [.sym "let", .list [.list [.sym (Name.local_ i).text, (b.rename nm.name).toSExp]], acc])
    (f.text.rename nm.name).toSExp
  .list [.sym "define-fun", .sym (Name.fun_ k).text,
    .list (f.params.zipIdx.map fun (srt, i) => .list [.sym (Name.param i).text, (srt.rename nm.name).sexp]),
    (f.sort.rename nm.name).sexp, body]

def funLines (dts : List Datatype) : DatatypeNames → Nat → List FunText → List String × DatatypeNames
  | nm, _, [] => ([], nm)
  | nm, k, f :: fs =>
    let nm' := f.reach dts nm
    let (rest, nm'') := funLines dts nm' (k + 1) fs
    (nm'.linesFrom dts nm.back.size ++ (f.sexp nm' k).print :: rest, nm'')

def linesText (ls : List String) : String := String.join (ls.map (· ++ "\n"))

/-- A script's text up to its last assertion so far: what the assertions read, then the assertions. -/
structure Lines (t : TermTable) where
  names : DatatypeNames
  printed : Printed t
  head : String
  asserts : String

def Script.start {t : TermTable} (s : Script t) (header : List String) : Lines t :=
  let nm := DatatypeNames.of s.datatypes s.vars
  ⟨nm, .empty t, linesText (header ++ ["(set-option :produce-models true)", "(set-logic ALL)"] ++
    nm.linesFrom s.datatypes 0 ++
    (if s.abstract then UFn.all else []).map (fun ⟨n, f⟩ => (SExp.list [.sym "declare-fun",
      .sym (Name.fn f.num).text, .list (List.replicate n SmtSort.int.sexp), SmtSort.int.sexp]).print) ++
    s.vars.zipIdx.map (fun (srt, n) => (SExp.list [.sym "declare-const", .sym (Name.var n).text,
      (srt.rename nm.name).sexp]).print)), ""⟩

/-- The lines with an assertion added: the definitions and functions its text adds, then the assertion. -/
def Lines.add {t : TermTable} (dts : List Datatype) : Lines t → { g : Tm .bool // g.Valid t } → Lines t
  | ⟨names, printed, head, asserts⟩, ⟨goal, hg⟩ =>
    let nf := printed.funs.texts.size
    let nd := printed.scope.defs.size
    let (g, P) := printed.addRoot goal.id hg.1
    let (flines, nm) := funLines dts names nf (P.funs.texts.extract nf P.funs.texts.size).toList
    let (lines, nm) := defineLines dts nm nd (P.scope.defs.extract nd P.scope.defs.size).toList
    let nm' := nm.reach dts g
    let defs := linesText (flines ++ lines ++ nm'.linesFrom dts nm.back.size)
    ⟨nm', P, head ++ defs, asserts ++ s!"(assert {(g.rename nm'.name).print})\n"⟩

def Script.written {t : TermTable} (s : Script t) (header : List String) : Lines t :=
  (s.asserts.attachWith _ s.valid).foldl (.add s.datatypes) (s.start header)

/-- The script's last lines: its question, and the values it asks for. -/
def Script.ask {t : TermTable} (s : Script t) : String :=
  linesText (["(check-sat)", "(get-info :reason-unknown)"] ++ (if s.shows.isEmpty then [] else
    [s!"(get-value ({" ".intercalate (s.shows.map fun n => (Name.var n).text)}))"]))

/-- A script as it is sent, with the key its answer is cached under. -/
structure Keyed where
  private mk ::
  key : String
  text : Unit → String
  names : DatatypeNames
  shows : List Nat

def Script.keyed {t : TermTable} (s : Script t) (header : List String) : Keyed :=
  let lines := s.written header
  let text := lines.head ++ lines.asserts ++ s.ask
  ⟨Sha256.hex text.toUTF8, fun _ => text, lines.names, s.shows⟩

def Script.text {t : TermTable} (s : Script t) (header : List String) : String := (s.keyed header).text ()

/-- The texts of the script's assertions and the printer's state after them. -/
def Script.roots {t : TermTable} (s : Script t) : List STerm × Printed t :=
  (Printed.empty t).addRoots (s.asserts.map (·.id)) (Tm.ids_lt s.valid)

/-- What the script's text defines. -/
def Script.plan {t : TermTable} (s : Script t) : Plan := s.roots.2.plan

theorem Lines.foldl_plan {t : TermTable} (dts : List Datatype) : (l : Lines t) → (gs : List (Tm .bool)) →
    (h : ∀ g ∈ gs, g.Valid t) → ((gs.attachWith _ h).foldl (.add dts) l).printed.plan =
      (l.printed.addRoots (gs.map (·.id)) (Tm.ids_lt h)).2.plan
  | _, [], _ => rfl
  | l, g :: gs, h => Lines.foldl_plan dts (l.add dts ⟨g, h g List.mem_cons_self⟩) gs fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- The definitions the script's text gives are its plan's. -/
theorem Script.written_plan {t : TermTable} (s : Script t) (header : List String) : (s.written header).printed.plan = s.plan :=
  Lines.foldl_plan s.datatypes (s.start header) s.asserts s.valid

/-- Wherever a model satisfies the script's plan, each assertion's text reads as its node. -/
theorem Script.plan_agrees {t : TermTable} (s : Script t) (M : SolverModel) (hs : s.plan.Sat M) :
    s.roots.1.map (·.denote M) = s.asserts.map (t.den M ·.id) := by
  have := Printed.addRoots_den (Printed.empty t) (s.asserts.map (Tm.id)) _ M hs
  simpa [Script.roots, Function.comp_def] using this

/-- Every model extends, in its definitions, functions and `let`s alone, to one that satisfies the script's plan. -/
theorem Script.plan_conservative {t : TermTable} (s : Script t) (M : SolverModel) :
    ∃ f g l, s.plan.Sat { M with defs := f, calls := g, lets := l } :=
  s.roots.2.conservative M

/-- Why the solver said unknown, read from its `:reason-unknown` text, whose wording differs between z3 builds: the
script's resource limit ran out (`resourceLimit`, z3's `max. resource limit exceeded` or its general `canceled`, as
the script sets no other limit and a run past the wall-clock safety net is cut off with no answer), its theories could
not decide the question (`incomplete`, a text that says `incomplete`), or any other text (`other`), such as z3's
`memout`, which may depend on the machine. -/
inductive Unknown where
  | resourceLimit
  | incomplete
  | other
deriving Repr, DecidableEq

namespace Unknown

def name : Unknown → String
  | resourceLimit => "resourceLimit"
  | incomplete => "incomplete"
  | other => "other"

def ofText (text : String) : Unknown :=
  if text == "canceled" || (text.splitOn "resource limit").length > 1 then .resourceLimit
  else if (text.splitOn "incomplete").length > 1 then .incomplete
  else .other

#guard ofText "canceled" == .resourceLimit && ofText "max. resource limit exceeded" == .resourceLimit &&
  ofText "smt tactic failed to show goal to be sat/unsat (incomplete quantifiers)" == .incomplete &&
  ofText "(incomplete (theory arithmetic))" == .incomplete && ofText "unknown" == .other

end Unknown

inductive Answer where
  | sat (values : List (Nat × Val))
  /-- Satisfiable, but a value is a string holding a code point that is no Unicode scalar value (a surrogate):
  SMT-LIB's strings hold one and no Lean string does, so the model has no Lean value to read. -/
  | satNoLeanValue
  | unsat
  | solverUnknown (reason : Unknown)
  | failed (output : String)

def Answer.named (back : Array Nat) : Answer → Answer
  | .sat vs => match vs.mapM fun (n, v) => (v.named back).map (n, ·) with
    | some vs => .sat vs
    | none => .failed "the solver named a datatype the script does not declare"
  | a => a

def Answer.cacheable : Answer → Bool
  | .sat _ | .satNoLeanValue | .unsat | .solverUnknown .resourceLimit | .solverUnknown .incomplete => true
  | .solverUnknown .other | .failed _ => false

def reasonOf (line : String) : Option String := do
  let t := line.trimAscii.toString
  guard (t.startsWith "(:reason-unknown " && t.endsWith ")")
  match lex ((t.drop "(:reason-unknown ".length).dropEnd 1).toString with
  | some [.str r] => some r
  | _ => none

def satOf (values : String) (shows : List Nat) : Option Answer := do
  let ts ← lex values
  let pair : SExp → Option (Nat × Val)
    | .list [.sym x, v] => match Name.read x.toList, Val.ofSExp v with
      | some (.var n), some val => some (n, val)
      | _, _ => none
    | _ => none
  let vs ← match ts.map fun t => if t = .nonScalar then .str "" else t with
    | [] => some []
    | ts => match SExp.take ts with
      | some (.list pairs, []) => pairs.mapM pair
      | _ => none
  guard (vs.map (·.1) == shows)
  pure (if ts.contains .nonScalar then .satNoLeanValue else .sat vs)

def Answer.parse (text : String) (shows : List Nat) : Answer :=
  match text.splitOn "\n" with
  | verdict :: info :: rest =>
    match verdict.trimAscii.toString, reasonOf info with
    | "unsat", some _ => .unsat
    | "unknown", some r => .solverUnknown (.ofText r)
    | "sat", some _ => match satOf ("\n".intercalate rest) shows with
      | some a => a
      | none => .failed text
    | _, _ => .failed text
  | _ => .failed text

#guard match Answer.parse "unknown\n(:reason-unknown \"canceled\")\n(error \"model is not available\")\n" [0] with
  | .solverUnknown .resourceLimit => true
  | _ => false
#guard match Answer.parse "sat\n(:reason-unknown \"\")\n((v0 1)\n (v1 true))\n" [0, 1] with
  | .sat [(0, _), (1, _)] => true
  | _ => false
#guard match Answer.parse "sat\n(:reason-unknown \"\")\n((v0 1))\n" [0, 1] with
  | .failed _ => true
  | _ => false
#guard match Answer.parse "sat\n(:reason-unknown \"\")\n((v0 1)\n (v1 true))\n" [0] with
  | .failed _ => true
  | _ => false
#guard match Answer.parse "sat\n(:reason-unknown \"\")\n((v0 \"a\\u{d800}\")\n (v1 2))\n" [0, 1] with
  | .satNoLeanValue => true
  | _ => false
#guard match Answer.parse "sat\n(:reason-unknown \"\")\n((v0 \"\\u{d800}\"))\n" [0, 1] with
  | .failed _ => true
  | _ => false
#guard match Answer.parse "unsat\n(:reason-unknown \"\")\n" [] with
  | .unsat => true
  | _ => false
#guard match Answer.parse "unknown\n" [] with
  | .failed _ => true
  | _ => false
#guard !(Answer.failed "Segmentation fault").cacheable && (Answer.solverUnknown .resourceLimit).cacheable &&
  !(Answer.parse "unknown\n(:reason-unknown \"memout\")\n" []).cacheable

end Tazuna.Smt
