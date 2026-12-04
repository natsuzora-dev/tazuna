import Tazuna.Smt.Share
import Tazuna.Smt.Syntax
import Tazuna.Sha256

/-! A script is one question to the solver in standard SMT-LIB 2.6: declarations, definitions of its shared terms,
assertions, a plain `(check-sat)`, the solver's reason where it answers unknown, and, for a sat answer, the values of
the variables it asks for. The answer names each value by its variable, so a caller reads values by name, never by
position. A script declares only the datatypes it reads, numbered by first use in its text (`DtNames`), so its text
does not change when the spec adds, drops or reorders a type the script does not read; the answer's values are read
back to the encoder's numbers (`Answer.named` with `DtNames.back`). -/

namespace Tazuna.Smt

def SmtSort.text : SmtSort → String
  | .int => "Int"
  | .bool => "Bool"
  | .str => "String"
  | .dt i => s!"D{i}"

def Datatype.text (i : Nat) (d : Datatype) : String :=
  let ctor (k : Nat) (fs : List SmtSort) : String :=
    let fields := fs.zipIdx.map fun (f, j) => s!" ({(Name.sel i k j).text} {f.text})"
    s!"({(Name.ctor i k).text}{String.join fields})"
  s!"(declare-datatypes ((D{i} 0)) (({" ".intercalate (d.ctors.zipIdx.map fun (fs, k) => ctor k fs)})))"

/-- The datatypes a script declares and the number each has in its text: those its text reads, through fields too,
numbered in the order a depth-first walk of the text finishes them (the variables' sorts, then each definition and
assertion in turn), so a datatype comes after the datatypes of its fields and is declared before its first use, and
the numbers depend on what the script reads, never on where the encoder's list put a datatype. -/
structure DtNames where
  /-- `D<l>` in the text is datatype `back[l]` of the encoder's list. -/
  back : Array Nat
  /-- The number in the text of each datatype of the encoder's list the script reaches. -/
  num : Array (Option Nat)

/-- The names after the walk reaches the sort, `fuel` bounding its depth (datatypes refer only to earlier ones). -/
def DtNames.visit (dts : List Datatype) : Nat → DtNames → SmtSort → DtNames
  | fuel + 1, nm, .dt g =>
    match nm.num[g]?.join, dts[g]? with
    | none, some d =>
      let nm := d.ctors.flatten.foldl (DtNames.visit dts fuel) nm
      if (nm.num[g]?.join).isSome then nm else ⟨nm.back.push g, nm.num.set! g (some nm.back.size)⟩
    | _, _ => nm
  | _, nm, _ => nm

/-- The names after the walk reaches the sort. -/
def DtNames.reachSrt (dts : List Datatype) (nm : DtNames) (s : SmtSort) : DtNames := nm.visit dts (dts.length + 1) s

/-- The names after the walk reaches the term's datatypes, in the order the term is printed. -/
def DtNames.reach (dts : List Datatype) : DtNames → STerm → DtNames
  | nm, .not a | nm, .len a => nm.reach dts a
  | nm, .and a b | nm, .or a b | nm, .eq a b | nm, .lt a b | nm, .le a b | nm, .add a b | nm, .sub a b
  | nm, .mul a b | nm, .div a b | nm, .mod a b | nm, .cat a b | nm, .slt a b => (nm.reach dts a).reach dts b
  | nm, .ite c a b => ((nm.reach dts c).reach dts a).reach dts b
  | nm, .ctor d _ args => args.attach.foldl (fun nm ⟨a, _⟩ => nm.reach dts a) (nm.reachSrt dts (.dt d))
  | nm, .is d _ a | nm, .sel d _ _ a => (nm.reachSrt dts (.dt d)).reach dts a
  | nm, .app _ args => args.attach.foldl (fun nm ⟨a, _⟩ => nm.reach dts a) nm
  | nm, _ => nm

/-- The names of a script's variables' sorts. -/
def DtNames.of (dts : List Datatype) (vars : List SmtSort) : DtNames :=
  vars.foldl (DtNames.reachSrt dts) ⟨#[], Array.replicate dts.length none⟩

set_option linter.tazuna.silentDefault false in
/-- The number of datatype `g` in the text. The walk names every datatype of the encoder's list the text reads, so
the default, a number the script does not declare, is read only for an index the list does not have; the solver then
rejects the script (`Answer.failed`, an engine fault) rather than answer for another datatype. -/
def DtNames.name (nm : DtNames) (g : Nat) : Nat := (nm.num[g]?.join).getD (nm.back.size + g)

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
  | t => t
def STerm.renames (f : Nat → Nat) : List STerm → List STerm
  | [] => []
  | t :: ts => t.rename f :: STerm.renames f ts
end

mutual
def Val.rename (f : Nat → Nat) : Val → Val
  | .ctor d k args => .ctor (f d) k (Val.renames f args)
  | v => v
def Val.renames (f : Nat → Nat) : List Val → List Val
  | [] => []
  | v :: vs => v.rename f :: Val.renames f vs
end

/-- The declaration lines of the datatypes the names number from `k` on, in their numbers' order. -/
def DtNames.linesFrom (nm : DtNames) (dts : List Datatype) (k : Nat) : List String :=
  (nm.back.toList.zipIdx.drop k).filterMap fun (g, l) =>
    dts[g]?.map fun d => (Datatype.mk (d.ctors.map (·.map (SmtSort.rename nm.name)))).text l

/-- The sort of a script term, given the sorts of the datatypes' fields, of the variables and of the definitions. -/
def STerm.srt? (dts : List Datatype) (vars : List SmtSort) (defs : Array SmtSort) : STerm → Option SmtSort
  | .var n => vars[n]?
  | .ref i => defs[i]?
  | .int _ | .add .. | .sub .. | .mul .. | .div .. | .mod .. | .len _ => some .int
  | .str _ | .cat .. => some .str
  | .bool _ | .not _ | .and .. | .or .. | .eq .. | .lt .. | .le .. | .slt .. | .is .. => some .bool
  | .ite _ a _ => a.srt? dts vars defs
  | .ctor d _ _ => some (.dt d)
  | .app .. => some .int
  | .sel d k j _ => do (← (← (← dts[d]?).ctors[k]?)[j]?)

structure Script where
  /-- Datatype `i` may refer only to datatypes before it. -/
  datatypes : List Datatype := []
  /-- The sort of each variable `v<n>`, by `n`. -/
  vars : List SmtSort := []
  /-- The number of arguments of each function `u<f>`, by `f`; each takes Ints and gives an Int. -/
  funs : List Nat := []
  asserts : List (TTerm .bool) := []
  /-- The variables whose values a sat answer reports. -/
  shows : List Nat := []

/-- The lines defining `s<i>`, `s<i+1>`, ... as the bodies `ds` of their sorts, each after the declarations of the
datatypes it reads first, with the names after them. -/
def defineLines (dts : List Datatype) : DtNames → Nat → List ((Term × STerm) × SmtSort) → List String × DtNames
  | nm, _, [] => ([], nm)
  | nm, i, ((_, b), srt) :: ds =>
    let nm' := (nm.reachSrt dts srt).reach dts b
    let line := s!"(define-fun {(Name.def_ i).text} () {(srt.rename nm'.name).text} {(b.rename nm'.name).print})"
    let (rest, nm'') := defineLines dts nm' (i + 1) ds
    (nm'.linesFrom dts nm.back.size ++ line :: rest, nm'')

/-- A script's text in three parts, each a run of whole lines: the header, declarations and definitions; the
assertions; the check and the values asked for. -/
structure TextParts where
  head : String
  body : String
  tail : String

def TextParts.text (p : TextParts) : String := p.head ++ p.body ++ p.tail

/-- Lines as text, each ended by a line break. -/
def linesText (ls : List String) : String := String.join (ls.map (· ++ "\n"))

/-- Strings joined so the parts can be read back: each prefixed by its length. -/
def frame (parts : List String) : String := String.join (parts.map fun p => s!"{p.length}:{p}")

/-- A script's text written so far, for scripts that add assertions to it: the script, the definitions of its shared
terms with their sorts, its text in parts, and the SHA-256 of the framed text, the answer cache's key. A script is
written from its declarations (`Script.start`) by adding its assertions (`ScriptPrefix.extend`), and scripts that
share their first assertions share the prefix that writes them, so there is one way to write a script's text
(`extend_append`). The assertions are to be merged into one object per equal subterm first (`shareCommon'`, the
identity on values), with whatever builds the goals added later, so finding a goal's shared terms among them stops at
equal objects. -/
structure ScriptPrefix where
  script : Script
  names : DtNames
  defs : Defs
  sorts : Array SmtSort
  parts : TextParts
  digest : String

/-- The script's declarations and the solver's header lines, before any assertion. -/
def Script.start (s : Script) (header : List String) : ScriptPrefix :=
  let nm := DtNames.of s.datatypes s.vars
  let parts : TextParts :=
    { head := linesText (header ++ ["(set-option :produce-models true)", "(set-logic ALL)"] ++
        nm.linesFrom s.datatypes 0 ++
        s.funs.zipIdx.map (fun (n, f) => s!"(declare-fun {(Name.fn f).text} ({" ".intercalate (List.replicate n "Int")}) Int)") ++
        s.vars.zipIdx.map (fun (srt, n) => s!"(declare-const {(Name.var n).text} {(srt.rename nm.name).text})"))
      body := ""
      tail := linesText (["(check-sat)", "(get-info :reason-unknown)"] ++ (if s.shows.isEmpty then [] else
        [s!"(get-value ({" ".intercalate (s.shows.map fun n => (Name.var n).text)}))"])) }
  ⟨{ s with asserts := [] }, nm, {}, #[], parts, Sha256.hex (frame [parts.head, parts.body, parts.tail]).toUTF8⟩

/-- The sorts of the definitions before `e` with the sort of its body. -/
def pushSort (dts : List Datatype) (vars : List SmtSort) (acc : Array SmtSort) (e : Term × STerm) : Option (Array SmtSort) := do
  pure (acc.push (← e.2.srt? dts vars acc))

/-- The prefix with `goal` as its next assertion: its shared terms not yet defined, defined after the prefix's
definitions, each after the declarations of the datatypes it reads first, and the goal asserted after the prefix's
assertions, with shared terms as references (`Term.extract`), after the declarations of the datatypes it reads first.
The digest covers the prefix's digest and the two new pieces, so it names the whole text without hashing the prefix's
again. `none` when a definition has no sort, which the encoder never builds. -/
def ScriptPrefix.add (p : ScriptPrefix) (goal : TTerm .bool) : Option ScriptPrefix := do
  let (g, D) := goal.raw.extract p.defs
  let fresh := D.entries.toList.drop p.defs.entries.size
  let dts := p.script.datatypes
  let sorts ← fresh.foldlM (pushSort dts p.script.vars) p.sorts
  let (lines, nm) := defineLines dts p.names p.defs.entries.size (fresh.zip (sorts.toList.drop p.sorts.size))
  let nm' := nm.reach dts g
  let defs := linesText (lines ++ nm'.linesFrom dts nm.back.size)
  let asserts := s!"(assert {(g.rename nm'.name).print})\n"
  pure ⟨{ p.script with asserts := p.script.asserts ++ [goal] }, nm', D, sorts,
    ⟨p.parts.head ++ defs, p.parts.body ++ asserts, p.parts.tail⟩, Sha256.hex (frame [p.digest, defs, asserts]).toUTF8⟩

/-- The prefix with `goals` as its next assertions, added one at a time, so writing a prefix and then goals after it
writes the whole script (`extend_append`). -/
def ScriptPrefix.extend (p : ScriptPrefix) (goals : List (TTerm .bool)) : Option ScriptPrefix := goals.foldlM ScriptPrefix.add p

/-- The script written in full: its declarations extended by its assertions, merged into one object per equal subterm
first (`shareCommon'`, hash-consing; it is the identity on values), so two equal shared terms are one object and
`Term.same` answers at once, wherever and however often the encoder built them; none as `ScriptPrefix.extend`. -/
def Script.written (s : Script) (header : List String) : Option ScriptPrefix :=
  (s.start header).extend (ShareCommon.shareCommon' s.asserts)

/-- The script's text after the solver's header lines; none as `ScriptPrefix.extend`. -/
def Script.text (s : Script) (header : List String) : Option String := (s.written header).map (·.parts.text)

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

/-- What the solver printed for a script. -/
inductive Answer where
  /-- Satisfiable, with the value of each variable asked for. -/
  | sat (values : List (Nat × Val))
  /-- Satisfiable, but a value is a string holding a code point that is no Unicode scalar value (a surrogate):
  SMT-LIB's strings hold one and no Lean string does, so the model has no Lean value to read. -/
  | satNoLeanValue
  | unsat
  /-- No verdict: the solver said unknown, for the reason its `:reason-unknown` text names. The limit and the seeds,
  set in the script's header, decide it the same way on every machine. -/
  | solverUnknown (reason : Unknown)
  /-- Output that does not read as an answer, such as a crash's, which depends on the machine: an engine fault, never
  a spec's undecided line. -/
  | failed (output : String)
deriving Repr

-- The solver names only the datatypes the script declares, so the default is never read.
set_option linter.tazuna.silentDefault false in
/-- The answer with each datatype's number in the script's text read as the encoder's (`DtNames`). -/
def Answer.named (back : Array Nat) : Answer → Answer
  | .sat vs => .sat (vs.map fun (n, v) => (n, v.rename fun l => back[l]?.getD l))
  | a => a

/-- Whether the answer is a function of the script's text and the z3 build alone, so the cache keeps it. -/
def Answer.decided : Answer → Bool
  | .sat _ | .satNoLeanValue | .unsat | .solverUnknown .resourceLimit | .solverUnknown .incomplete => true
  | .solverUnknown .other | .failed _ => false

/-- The reason in the solver's reply to `(get-info :reason-unknown)`. -/
def reasonOf (line : String) : Option String := do
  let t := line.trimAscii.toString
  guard (t.startsWith "(:reason-unknown " && t.endsWith ")")
  match lex ((t.drop "(:reason-unknown ".length).dropEnd 1).toString with
  | some [.str r] => some r
  | _ => none

/-- The answer a sat reply's values give: they must name exactly the variables `shows` asked for, in order, or the reply
does not read. A string with a non-scalar escape reads as the empty string here only to check the reply's form. -/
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

/-- Reads the solver's output for a script that asks for the values of `shows`: the answer on the first line, the
reason line, then the values a sat answer gives. -/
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

-- z3's replies: an unknown with its reason and the error its get-value gets, a sat with values, a sat whose string
-- holds a surrogate, and a crash. A sat reply that leaves out a value asked for, or adds one, does not read.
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
#guard !(Answer.failed "Segmentation fault").decided && (Answer.solverUnknown .resourceLimit).decided &&
  !(Answer.parse "unknown\n(:reason-unknown \"memout\")\n" []).decided

end Tazuna.Smt
