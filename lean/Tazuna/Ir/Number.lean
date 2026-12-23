import Tazuna.Ir.Place
import Tazuna.Ir.Surface

/-! Numbers a program's constructs, and keeps where each is written apart from the numbered program. What reads the
numbered program cannot see a position, so a position reaches no typed value, key or script. -/

namespace Tazuna.Ir.Surface

/-- The places of the constructs numbered so far. It fails at a construct written before the one numbered ahead of it:
a number says where a construct stands in the text. -/
abbrev NumberM := StateT (Array At) (Except At)

def number (pos : At) : NumberM NodeId := fun places =>
  if places.back?.any pos.lt then .error pos else .ok (⟨places.size⟩, places.push pos)

mutual
def Pat.number : Pat At → NumberM (Pat NodeId)
  | .mk pos node => return .mk (← Surface.number pos) (← node.number)
def PatNode.number : PatNode At → NumberM (PatNode NodeId)
  | .discard name => return .discard name
  | .var name => return .var name
  | .int text => return .int text
  | .str text => return .str text
  | .tuple items => return .tuple (← Pat.numberAll items)
  | .ctor type variant args spread => return .ctor type variant (← PatArg.numberAll args) spread
  | .as pattern name => return .as (← pattern.number) name
def Pat.numberAll : List (Pat At) → NumberM (List (Pat NodeId))
  | [] => return []
  | p :: ps => return (← p.number) :: (← Pat.numberAll ps)
def PatArg.numberAll : List (PatArg At) → NumberM (List (PatArg NodeId))
  | [] => return []
  | .pattern label p :: as => return .pattern label (← p.number) :: (← PatArg.numberAll as)
  | .shorthand pos label :: as => return .shorthand (← Surface.number pos) label :: (← PatArg.numberAll as)
end

mutual
def Expr.number : Expr At → NumberM (Expr NodeId)
  | .mk pos node => return .mk (← Surface.number pos) (← node.number)
def Node.number : Node At → NumberM (Node NodeId)
  | .int text => return .int text
  | .str text => return .str text
  | .var name => return .var name
  | .ref name => return .ref name
  | .ctor type variant args => return .ctor type variant (← Arg.numberAll args)
  | .field record label => return .field (← record.number) label
  | .index tuple k => return .index (← tuple.number) k
  | .update type variant record fields =>
    return .update type variant (← record.number) (← FieldUpdate.numberAll fields)
  | .call fn args => return .call (← fn.number) (← Arg.numberAll args)
  | .capture label fn before after =>
    return .capture label (← fn.number) (← Arg.numberAll before) (← Arg.numberAll after)
  | .pipe left right => return .pipe (← left.number) (← right.number)
  | .lam params ret body => return .lam params ret (← body.number)
  | .block stmts => return .block (← Stmt.numberAll stmts)
  | .case subjects clauses => return .case (← Expr.numberAll subjects) (← Clause.numberAll clauses)
  | .list items => return .list (← Expr.numberAll items)
  | .tuple items => return .tuple (← Expr.numberAll items)
  | .bin op left right => return .bin op (← left.number) (← right.number)
  | .un op arg => return .un op (← arg.number)
def Expr.numberAll : List (Expr At) → NumberM (List (Expr NodeId))
  | [] => return []
  | e :: es => return (← e.number) :: (← Expr.numberAll es)
def Arg.numberAll : List (Arg At) → NumberM (List (Arg NodeId))
  | [] => return []
  | .value label v :: as => return .value label (← v.number) :: (← Arg.numberAll as)
  | .shorthand pos label :: as => return .shorthand (← Surface.number pos) label :: (← Arg.numberAll as)
def FieldUpdate.numberAll : List (FieldUpdate At) → NumberM (List (FieldUpdate NodeId))
  | [] => return []
  | .mk label none :: fs => return .mk label none :: (← FieldUpdate.numberAll fs)
  | .mk label (some v) :: fs => return .mk label (some (← v.number)) :: (← FieldUpdate.numberAll fs)
def Stmt.numberAll : List (Stmt At) → NumberM (List (Stmt NodeId))
  | [] => return []
  | .let_ pos p annotation v :: ss =>
    return .let_ (← Surface.number pos) (← p.number) annotation (← v.number) :: (← Stmt.numberAll ss)
  | .use pos ps call :: ss => do
    let pos ← Surface.number pos
    let ps ← ps.mapM fun (p, annotation) => return (← p.number, annotation)
    return .use pos ps (← call.number) :: (← Stmt.numberAll ss)
  | .expr v :: ss => return .expr (← v.number) :: (← Stmt.numberAll ss)
def Clause.numberAll : List (Clause At) → NumberM (List (Clause NodeId))
  | [] => return []
  | .mk alternatives none body :: cs =>
    return .mk (← alternatives.mapM Pat.numberAll) none (← body.number) :: (← Clause.numberAll cs)
  | .mk alternatives (some guard) body :: cs =>
    return .mk (← alternatives.mapM Pat.numberAll) (some (← guard.number)) (← body.number) :: (← Clause.numberAll cs)
end

def TypeDef.number (t : TypeDef At) : NumberM (TypeDef NodeId) :=
  return { t with pos := ← Surface.number t.pos }

def FunDef.number (f : FunDef At) : NumberM (FunDef NodeId) :=
  return { f with pos := ← Surface.number f.pos, body := ← f.body.number }

def ConstDef.number (c : ConstDef At) : NumberM (ConstDef NodeId) :=
  return { c with pos := ← Surface.number c.pos, value := ← c.value.number }

end Tazuna.Ir.Surface

namespace Tazuna.Ir

/-- Where one definition's constructs are written, each at the index its number is. -/
structure DefinitionPlaces where
  file : String
  constructs : Array Surface.At

/-- Where each definition of the IR and its constructs are written. Only a line for the spec's author looks a place
up. -/
abbrev SourceMap := List (DefinitionName × DefinitionPlaces)

def SourceMap.place (places : SourceMap) (ref : NodeRef) : Option SpecPlace := do
  let d ← places.lookup ref.definition
  let pos ← d.constructs[ref.node.index]?
  return ⟨d.file, pos.line, pos.col⟩

/-- `message` about a construct no definition of the IR holds, a bug of the engine. -/
def unplaced (ref : NodeRef) (message : String) : String :=
  s!"{message} (at construct {ref.node.index} of {ref.definition.text}, which the IR does not write)"

end Tazuna.Ir
