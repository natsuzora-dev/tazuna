import Tazuna.Semantics.Uses
import Tazuna.Explore.Leaves

/-! The values a service's code writes: those of every expression without variables, whatever the code does with them. -/

namespace Tazuna.Ir

variable {T : Signatures} {k : Nat}

/-- Where each variable of `Γ` stands in `Γ'`; none for one that is not there. -/
abbrev Moved (Γ Γ' : List Ty) := {t : Ty} → Var Γ t → Option (Var Γ' t)

def Moved.under {Γ Γ' : List Ty} (to : Moved Γ Γ') : (Δ : List Ty) → Moved (Δ ++ Γ) (Δ ++ Γ')
  | [], _, x => to x
  | _ :: _, _, .here => some .here
  | _ :: Δ, _, .there x => (under to Δ x).map .there

mutual
/-- The expression with its variables moved; none where it uses one that is not there. -/
def ExprAt.moved {Γ Γ' : List Ty} {t : Ty} (to : Moved Γ Γ') : Expr T k Γ t → Option (Expr T k Γ' t)
  | .int n => some (.int n)
  | .str s => some (.str s)
  | .bool b => some (.bool b)
  | .var x => (to x).map .var
  | .global g => some (.global g)
  | .ctor j es ref => return .ctor j (← ExprsAt.moved to es) ref
  | .field label j hj e ref => return .field label j hj (← ExprAt.moved to e) ref
  | .index e j ref => return .index (← ExprAt.moved to e) j ref
  | .update hfs e p ref => return .update hfs (← ExprAt.moved to e) (← PatchAt.moved to p) ref
  | .call f args => return .call (← ExprAt.moved to f) (← ExprsAt.moved to args)
  | .lam (ps := ps) body => return .lam (← ExprAt.moved (to.under ps) body)
  | .let_ (t := t) e body => return .let_ (← ExprAt.moved to e) (← ExprAt.moved (to.under [t]) body)
  | .case e cs hc ref => return .case (← ExprAt.moved to e) (← ClausesAt.moved to cs) hc ref
  | .list items ref => return .list (← ItemsAt.moved to items) ref
  | .tuple es ref => return .tuple (← ExprsAt.moved to es) ref
  | .bin op l r ref => return .bin op (← ExprAt.moved to l) (← ExprAt.moved to r) ref
  | .not e => return .not (← ExprAt.moved to e)
  | .neg e => return .neg (← ExprAt.moved to e)
  | .prim p args h ref => some (.prim p args h ref)
  | .close site env ht => return .close site (← ExprsAt.moved to env) ht
  | .closeRequest site env hps hr => return .closeRequest site (← ExprsAt.moved to env) hps hr
def ExprsAt.moved {Γ Γ' ts : List Ty} (to : Moved Γ Γ') : Exprs T k Γ ts → Option (Exprs T k Γ' ts)
  | .nil => some .nil
  | .cons e es => return .cons (← ExprAt.moved to e) (← ExprsAt.moved to es)
def ItemsAt.moved {Γ Γ' : List Ty} {t : Ty} (to : Moved Γ Γ') : Items T k Γ t → Option (Items T k Γ' t)
  | .nil => some .nil
  | .cons e es => return .cons (← ExprAt.moved to e) (← ItemsAt.moved to es)
def PatchAt.moved {Γ Γ' ts : List Ty} (to : Moved Γ Γ') : Patch T k Γ ts → Option (Patch T k Γ' ts)
  | .nil => some .nil
  | .keep rest => return .keep (← PatchAt.moved to rest)
  | .set e rest => return .set (← ExprAt.moved to e) (← PatchAt.moved to rest)
def ClausesAt.moved {Γ Γ' : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (to : Moved Γ Γ') :
    Clauses T k Γ t r sh ne → Option (Clauses T k Γ' t r sh ne)
  | .nil => some .nil
  | .cons (Δ := Δ) p body rest => return .cons p (← ExprAt.moved (to.under Δ) body) (← ClausesAt.moved to rest)
  | .guarded (Δ := Δ) p guard body rest =>
    return .guarded p (← ExprAt.moved (to.under Δ) guard) (← ExprAt.moved (to.under Δ) body) (← ClausesAt.moved to rest)
end

/-- The expression, where it uses no variable. -/
def ExprAt.closed? {Γ : List Ty} {t : Ty} (e : Expr T k Γ t) : Option (Expr T k [] t) := e.moved fun _ => none

inductive CodeValue where
  | int (n : Int)
  | text (s : Str)
  | date (day : Int)
  | duration (ms : Int)
  | id (x : IdV)
deriving DecidableEq

mutual
def Pat.literals {t : Ty} {Δ : List Ty} : Pat T t Δ → List CodeValue
  | .int n => [.int n]
  | .str s => [.text s]
  | .wild | .bind | .bool _ => []
  | .tuple ps | .ctor _ ps => Pats.literals ps
  | .as p => Pat.literals p
def Pats.literals {ts Δ : List Ty} : Pats T ts Δ → List CodeValue
  | .nil => []
  | .cons p ps => Pat.literals p ++ Pats.literals ps
end

def ClausesAt.literals {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses T k Γ t r sh ne → List CodeValue
  | .nil => []
  | .cons p _ rest | .guarded p _ _ rest => p.literals ++ rest.literals

variable {T : Program}

/-- The values in one, but for instants: no code writes one. -/
def codeValuesIn : (t : Ty) → t.den0 T → List CodeValue := Explore.readIn fun
  | .int, n => [.int n]
  | .str, s => [.text s]
  | .point .day, d => [.date d]
  | .span, ms => [.duration ms]
  | .id, x => [.id x]
  | .bool, _ | .list _, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _ | .bag _, _ | .table .., _
  | .point .ms, _ | .dsl .., _ => []

def codeValuesV : Visit T k CodeValue where
  own {_ t} e :=
    (match e.closed? with
      | some e => if h : t.isStructureFree T = true then codeValuesIn t (Ty.down t h (e.eval T.look ())) else []
      | none => []) ++
    match e with
      | .case _ cs _ _ => cs.literals
      | _ => []

/-- The definitions that the service's functions reach. -/
def ServiceV.reached (v : ServiceV T) : Vector Bool T.size :=
  T.reachedFrom ((rootFuns v).map fun f => ⟨f.2.site.found.place, f.2.site.found.place_lt⟩)

/-- Whether tazuna's own library in Gleam defines it, `tazuna/calendar`. Its numbers are the calendar's and say nothing
about a service. -/
def DefName.isLibrary : DefName → Bool
  | .global n | .site ⟨n, _⟩ => n.name.startsWith "tazuna/"

/-- What the service's code writes: in its functions, what those took from the function that made them, and what the
service says outside them. -/
def ServiceV.codeValues (v : ServiceV T) : List CodeValue :=
  let reached := v.reached
  let callers := v.commands.flatMap (·.callers.1) ++ v.queries.flatMap (·.callers.1)
  ((List.finRange T.size).flatMap fun (k : Fin T.size) =>
      if reached[k] && !(T.signatures[k.1]'k.2).name.isLibrary then (T.code.body k k.2).collect codeValuesV else []) ++
    (rootFuns v).flatMap (fun f => codeValuesIn (.tuple f.2.Γ) f.2.env) ++
    callers.flatMap (codeValuesIn v.caller) ++
    v.deadlines.map (.duration ·.within) ++ v.machines.filterMap (·.bound.map .duration) ++
    codeValuesIn v.data v.initial ++ v.machines.flatMap fun m => codeValuesIn m.state m.initial

/-- Whether the service's code uses one of the built-ins. -/
def ServiceV.usesPrim (v : ServiceV T) (ps : List Prim) : Bool :=
  let reached := v.reached
  !(T.primUses ps.contains (reached[·])).isEmpty

end Tazuna.Ir
