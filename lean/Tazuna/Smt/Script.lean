import Tazuna.Smt.Share
import Tazuna.Smt.Syntax
import Tazuna.Smt.Sha256

/-! A script is one question to the solver in standard SMT-LIB 2.6: declarations, definitions of its shared terms,
assertions, a plain `(check-sat)`, the solver's reason where it answers unknown, and, for a sat answer, the values of
the variables it asks for. The answer names each value by its variable, so a caller reads values by name, never by
position. -/

namespace Tazuna.Smt

def Srt.text : Srt → String
  | .int => "Int"
  | .bool => "Bool"
  | .str => "String"
  | .dt i => s!"D{i}"

def Datatype.text (i : Nat) (d : Datatype) : String :=
  let ctor (k : Nat) (fs : List Srt) : String :=
    let fields := fs.zipIdx.map fun (f, j) => s!" ({(Name.sel i k j).text} {f.text})"
    s!"({(Name.ctor i k).text}{String.join fields})"
  s!"(declare-datatypes ((D{i} 0)) (({" ".intercalate (d.ctors.zipIdx.map fun (fs, k) => ctor k fs)})))"

/-- The sort of a term, given the sorts of the datatypes' fields, of the variables and of the definitions. -/
def Term.srt? (dts : List Datatype) (vars : List Srt) (defs : Array Srt) : Term → Option Srt
  | .var n => vars[n]?
  | .ref i => defs[i]?
  | .int _ | .add .. | .sub .. | .mul .. | .div .. | .mod .. | .len _ => some .int
  | .str _ | .cat .. => some .str
  | .bool _ | .not _ | .and .. | .or .. | .eq .. | .lt .. | .le .. | .slt .. | .is .. => some .bool
  | .ite _ a _ | .shared _ a => a.srt? dts vars defs
  | .ctor d _ _ => some (.dt d)
  | .app .. => some .int
  | .sel d k j _ => do (← (← (← dts[d]?).ctors[k]?)[j]?)

structure Script where
  /-- Datatype `i` may refer only to datatypes before it. -/
  datatypes : List Datatype := []
  /-- The sort of each variable `v<n>`, by `n`. -/
  vars : List Srt := []
  /-- The number of arguments of each function `u<f>`, by `f`; each takes Ints and gives an Int. -/
  funs : List Nat := []
  asserts : List Term := []
  /-- The variables whose values a sat answer reports. -/
  shows : List Nat := []

/-- The line defining `s<i>` as the body `b` of the sort `srt`. -/
def defineLine (i : Nat) (b : Term) (srt : Srt) : String := s!"(define-fun {(Name.def_ i).text} () {srt.text} {b.print})"

/-- The lines defining `s<i>`, `s<i+1>`, ... as the bodies `ds` of their sorts. -/
def defineLines : Nat → List ((Term × Term) × Srt) → List String
  | _, [] => []
  | i, ((_, b), srt) :: ds => defineLine i b srt :: defineLines (i + 1) ds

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
  defs : Defs
  sorts : Array Srt
  parts : TextParts
  digest : String

/-- The script's declarations and the solver's header lines, before any assertion. -/
def Script.start (s : Script) (header : List String) : ScriptPrefix :=
  let parts : TextParts :=
    { head := linesText (header ++ ["(set-option :produce-models true)", "(set-logic ALL)"] ++
        s.datatypes.zipIdx.map (fun (d, i) => d.text i) ++
        s.funs.zipIdx.map (fun (n, f) => s!"(declare-fun {(Name.fn f).text} ({" ".intercalate (List.replicate n "Int")}) Int)") ++
        s.vars.zipIdx.map (fun (srt, n) => s!"(declare-const {(Name.var n).text} {srt.text})"))
      body := ""
      tail := linesText (["(check-sat)", "(get-info :reason-unknown)"] ++ (if s.shows.isEmpty then [] else
        [s!"(get-value ({" ".intercalate (s.shows.map fun n => (Name.var n).text)}))"])) }
  ⟨{ s with asserts := [] }, {}, #[], parts, Sha256.hex (frame [parts.head, parts.body, parts.tail]).toUTF8⟩

/-- The sorts of the definitions before `e` with the sort of its body. -/
def pushSort (dts : List Datatype) (vars : List Srt) (acc : Array Srt) (e : Term × Term) : Option (Array Srt) := do
  pure (acc.push (← e.2.srt? dts vars acc))

/-- The prefix with `goals` as its next assertions: their shared terms not yet defined, defined after the prefix's
definitions, and the goals asserted after its assertions, with shared terms as references (`Term.extracts`). The
digest covers the prefix's digest and the two new pieces, so it names the whole text without hashing the prefix's
again. `none` when a goal holds a reference itself or a definition has no sort, which the encoder never builds: such a
script is never sent, as `NoModel` records (`refFree`). -/
def ScriptPrefix.extend (p : ScriptPrefix) (goals : List Term) : Option ScriptPrefix := do
  guard (Term.refFrees goals)
  let (gs, D) := Term.extracts goals p.defs
  let fresh := D.entries.toList.drop p.defs.entries.size
  let sorts ← fresh.foldlM (pushSort p.script.datatypes p.script.vars) p.sorts
  let defs := linesText (defineLines p.defs.entries.size (fresh.zip (sorts.toList.drop p.sorts.size)))
  let asserts := linesText (gs.map fun g => s!"(assert {g.print})")
  pure ⟨{ p.script with asserts := p.script.asserts ++ goals }, D, sorts,
    ⟨p.parts.head ++ defs, p.parts.body ++ asserts, p.parts.tail⟩, Sha256.hex (frame [p.digest, defs, asserts]).toUTF8⟩

/-- The script written in full: its declarations extended by its assertions, merged into one object per equal subterm
first (`shareCommon'`, hash-consing; it is the identity on values), so two equal shared terms are one object and
`Term.same` answers at once, wherever and however often the encoder built them; none as `ScriptPrefix.extend`. -/
def Script.written (s : Script) (header : List String) : Option ScriptPrefix :=
  (s.start header).extend (ShareCommon.shareCommon' s.asserts)

/-- The script's text after the solver's header lines; none as `ScriptPrefix.extend`. -/
def Script.text (s : Script) (header : List String) : Option String := (s.written header).map (·.parts.text)

/-- What the solver printed for a script. -/
inductive Answer where
  /-- Satisfiable, with the value of each variable asked for. -/
  | sat (values : List (Nat × Val))
  | unsat
  /-- No verdict: the solver said unknown, with the reason it gives (`:reason-unknown`), `canceled` where its resource
  limit stopped it. The limit and the seeds, set in the script's header, decide it the same way on every machine. -/
  | solverUnknown (reason : String)
  /-- Output that does not read as an answer, such as a crash's, which depends on the machine: an engine fault, never
  a spec's undecided line. -/
  | failed (output : String)
deriving Repr

/-- Whether the answer is a function of the script's text and the z3 build alone, so the cache keeps it. -/
def Answer.decided : Answer → Bool
  | .sat _ | .unsat | .solverUnknown _ => true
  | .failed _ => false

/-- The reason in the solver's reply to `(get-info :reason-unknown)`. -/
def reasonOf (line : String) : Option String := do
  let t := line.trimAscii.toString
  guard (t.startsWith "(:reason-unknown " && t.endsWith ")")
  match lex ((t.drop "(:reason-unknown ".length).dropEnd 1).toString with
  | some [.str r] => some r
  | _ => none

/-- Reads the solver's output: the answer on the first line, the reason line, then the values a sat answer gives. -/
def Answer.parse (text : String) : Answer :=
  match text.splitOn "\n" with
  | verdict :: info :: rest =>
    match verdict.trimAscii.toString, reasonOf info with
    | "unsat", some _ => .unsat
    | "unknown", some r => .solverUnknown r
    | "sat", some _ =>
      let pair : SExp → Option (Nat × Val)
        | .list [.sym x, v] => match Name.read x.toList, Val.ofSExp v with
          | some (.var n), some val => some (n, val)
          | _, _ => none
        | _ => none
      match lex ("\n".intercalate rest) with
      | some [] => .sat []
      | some ts => match SExp.take ts with
        | some (.list pairs, []) => match pairs.mapM pair with
          | some vs => .sat vs
          | none => .failed text
        | _ => .failed text
      | none => .failed text
    | _, _ => .failed text
  | _ => .failed text

-- z3's replies: an unknown with its reason and the error its get-value gets, a sat with values, and a crash.
#guard match Answer.parse "unknown\n(:reason-unknown \"canceled\")\n(error \"model is not available\")\n" with
  | .solverUnknown "canceled" => true
  | _ => false
#guard match Answer.parse "sat\n(:reason-unknown \"\")\n((v0 1)\n (v1 true))\n" with
  | .sat [(0, _), (1, _)] => true
  | _ => false
#guard match Answer.parse "unsat\n(:reason-unknown \"\")\n" with
  | .unsat => true
  | _ => false
#guard match Answer.parse "unknown\n" with
  | .failed _ => true
  | _ => false
#guard !(Answer.failed "Segmentation fault").decided && (Answer.solverUnknown "canceled").decided

end Tazuna.Smt
