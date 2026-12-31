import Next.Ask.Question
import Next.Prove.Search

/-! A state in words, written much as the values of the spec are. -/

namespace Tazuna.Prove

open Tazuna.Core Tazuna.Ask

def showIdent : Ident → String
  | .made step label => s!"{label.1}#{step}"
  | .outside n => s!"id{n}"

mutual

def showVal : Ty → Val → String
  | .atom .id, .id i => showIdent i
  | .atom .bool, .b x => if x then "True" else "False"
  | .atom .str, .s s => s!"\"{s.1}\""
  | .atom _, .n n => toString n
  | .data _ cs, .con k xs => showCtor cs k xs
  | .list a, .lst xs => s!"[{", ".intercalate (xs.map (showVal a))}]"
  | .bag a, .bag xs => s!"bag[{", ".intercalate (xs.map (showVal a))}]"
  | .table k v, .tbl es =>
      s!"\{{", ".intercalate (es.map fun e => s!"{showVal k e.1}: {showVal v e.2}")}}"
  | _, _ => "?"

def showCtor : Ctors → Nat → List Val → String
  | .nil, _, _ => "?"
  | .cons n .nil _, 0, _ => n
  | .cons n fs _, 0, xs => s!"{n}({", ".intercalate (showFields fs xs)})"
  | .cons _ _ r, k + 1, xs => showCtor r k xs

def showFields : Fields → List Val → List String
  | .cons label t r, x :: xs => ((label.elim "" (· ++ ": ")) ++ showVal t x) :: showFields r xs
  | _, _ => []

end

/-- Each unknown and its value. -/
def showState : (us : Unknowns) → Env Run us.tys → List String
  | [], _ => []
  | (n, t) :: us, e => s!"{n} = {showVal t e.1}" :: showState us e.2

/-- What is said of a deadline of a company outside that stays open. It does not say that there is no such message. -/
def noMessage (party : String) : String := s!"tazuna found no message with which `{party}` could keep this deadline"

def Why.text : Why → String
  | .rounds most => s!"no proof and no state after {most} rounds, the most that tazuna tries"
  | .things most => s!"no proof and no state with {most} things said, the most that tazuna says"
  | .items most => s!"a state here has a list or a bag of more than {most} items, the most that tazuna writes"
  | .noAnswer work => s!"z3 gives no answer within its limit of {work}"
  | .unconfirmed => "z3 has a state, and run it is none"

end Tazuna.Prove
