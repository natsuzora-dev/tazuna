import Tazuna.Trace.Run
import Tazuna.Trace.Candidates

namespace Tazuna.Trace

open Tazuna.Ir Tazuna.Ir.Step

def freshKeys (xs : List IdV) : List Key := xs.filterMap fun
  | .fresh a b => some (.id (.fresh a b))
  | .named _ => none

def litTree {α : Type} : Wire → Option (Tree α)
  | .bool b => some (.atom (.atom (if b then "true" else "false")))
  | .null => some (.atom (.atom "nil"))
  | _ => none

section
variable (T : List TypeDecl)

-- A type index past the table has no variants, so no tag matches. Index 0 is Bool's declaration, whose values are
-- `Ty.bool`'s: no `adt` names it.
set_option linter.tazuna.silentDefault false in
mutual
def valTree : (t : Ty) → t.den0 → Option (Tree Key)
  | .int, n | .span, n => some (.atom (.int n))
  | .str, s => some (.atom (.bin s.1))
  | .bool, b => litTree (.bool b)
  | .list t, xs => (xs.mapM (valTree t)).map .seq
  | .bag t, xs => (xs.mapM (valTree t)).map .bag
  | .tuple ts, x => (valTrees ts x).map .seq
  | .adt i _ vs, x =>
    if i = 0 then none else if i = 1 then (encNil vs x).bind litTree
    else valAlts (variantsAt T i) 0 vs x
  | .table k v, x => (x.1.mapM fun (a, b) => do pure (Tree.seq [← valTree k a, ← valTree v b])).map .bag
  | .point _, n => some (.atom (.int n))
  | .id, .fresh a b => some (.leaf (.id (.fresh a b)))
  | .id, .named s => some (.atom (.bin s.1))
  | .fn .., _ | .param _, _ | .dsl .., _ => none
def valTrees : (ts : List Ty) → (Ty.semsWith Dsl.base ts).1 → Option (List (Tree Key))
  | [], () => some []
  | t :: ts, (x, xs) => do pure ((← valTree t x) :: (← valTrees ts xs))
def valAlts (decl : List Variant) (k : Nat) : (vs : List (Alt Ty)) → (Ty.semAltsWith Dsl.base vs).1 → Option (Tree Key)
  | [], x => nomatch x
  | ⟨_, fs, _⟩ :: _, .inl x => do
    let (tag, keys) ← variantKeys? decl k
    let ts ← valTrees fs x
    if keys.length == ts.length then pure (.seq (.atom (.bin tag) :: ts)) else none
  | _ :: vs, .inr y => valAlts decl (k + 1) vs y
end

-- A type index past the table has no variants, so no tag matches. Index 0 is Bool's declaration, whose values are
-- `Ty.bool`'s: no `adt` names it.
set_option linter.tazuna.silentDefault false in
mutual
def wireTree : (t : Ty) → Wire → Option (Tree Name)
  | .int, .num n | .span, .num n => some (.atom (.int n))
  | .str, .str s => some (.atom (.bin s))
  | .bool, .bool b => litTree (.bool b)
  | .list t, .arr ws => (ws.mapM (wireTree t)).map .seq
  | .bag t, .arr ws => (ws.mapM (wireTree t)).map .bag
  | .tuple ts, .arr ws => (wireTrees ts ws).map .seq
  | .adt i _ vs, w =>
    if i = 0 then none
    else if i = 1 then (if (decNil vs w).isSome then litTree w else none)
    else match w with
      | .obj kvs => do
        let decl := variantsAt T i
        let .str tag ← kvs.lookup "tag" | none
        let k ← decl.findIdx? (·.name == tag)
        wireAlts decl kvs k 0 vs
      | _ => none
  | .table k v, .arr ws => (ws.mapM fun (w : Wire) => match w with
      | .arr [a, b] => do pure (Tree.seq [← wireTree k a, ← wireTree v b])
      | _ => none).map .bag
  | .point _, .num n => some (.atom (.int n))
  | .id, .str s => some (.atom (.bin s))
  | .id, .obj kvs => (freshName? kvs).map fun s => .leaf (.id s)
  | _, _ => none
def wireTrees : (ts : List Ty) → List Wire → Option (List (Tree Name))
  | [], [] => some []
  | t :: ts, w :: ws => do pure ((← wireTree t w) :: (← wireTrees ts ws))
  | _, _ => none
def wireFields (kvs : List (String × Wire)) : (fs : List Ty) → List String → Option (List (Tree Name))
  | [], [] => some []
  | f :: fs, key :: keys => do pure ((← wireTree f (← kvs.lookup key)) :: (← wireFields kvs fs keys))
  | _, _ => none
def wireAlts (decl : List Variant) (kvs : List (String × Wire)) (k : Nat) (j : Nat) :
    (vs : List (Alt Ty)) → Option (Tree Name)
  | [] => none
  | ⟨_, fs, _⟩ :: vs =>
    if k = j then do
      let (tag, keys) ← variantKeys? decl j
      if kvs.length = keys.length + 1 then pure (.seq (.atom (.bin tag) :: (← wireFields kvs fs keys))) else none
    else wireAlts decl kvs k (j + 1) vs
end

variable (v : ServiceV)

inductive Expect where
  | answered (to : String) (outcome : Outcome)
  | applied (event : v.event.den0)
  | sent (id : Nat) (external name : String) (input : WireVal)

-- No answer target means no answered line.
set_option linter.tazuna.silentDefault false in
def expects (x : Input v) (answerTo : Option String) (r : Result v) : List (Expect v) :=
  (answerTo.map fun to => [Expect.answered to r.outcome]).getD [] ++ (x.shownEvents r.events).map .applied ++
    r.out.map fun o => .sent o.id o.external o.name o.input

def Expect.toLine (now : Int) (idName : IdV → String) (wireName : Nat → String) : Expect v → Option Line
  | .answered to o => match o with
    | .accepted => some (.answered now to .accepted)
    | .halted (.answered ⟨t, x⟩) => (enc T (some ∘ idName) t x).map fun w => .answered now to (.answered w)
    | .halted (.rejected ⟨t, x⟩) => (enc T (some ∘ idName) t x).map fun w => .answered now to (.rejected w)
    | .halted (.invalid w) => some (.answered now to w.answer)
    | .halted (.refused _) | .halted (.fault _) => none
  | .applied ev => (enc T (some ∘ idName) v.event ev).map (.applied now)
  | .sent id x n ⟨t, i⟩ => (enc T (some ∘ idName) t i).map (.sent now (wireName id) x n)

-- An outcome no out line shows holds no id.
set_option linter.tazuna.silentDefault false in
def Expect.held : Expect v → List Key
  | .answered _ (.halted (.answered ⟨t, x⟩)) | .answered _ (.halted (.rejected ⟨t, x⟩)) => freshKeys (idsOf T t x)
  | .answered _ _ => []
  | .applied ev => freshKeys (idsOf T v.event ev)
  | .sent id _ _ ⟨t, i⟩ => .wire id :: freshKeys (idsOf T t i)

def Inadmissible.trees {κ : Type} : Inadmissible → List (Tree κ)
  | .callers => [.atom (.atom "callers")]
  | .rules rs => [.atom (.atom "rules"), .bag (rs.map (.atom ∘ .bin))]

def outcomeTag : Outcome → String
  | .accepted => "accepted"
  | .halted (.answered _) => "answered"
  | .halted (.rejected _) => "rejected"
  | .halted (.invalid _) => "invalid"
  | .halted (.refused _) => "refused"
  | .halted (.fault _) => "fault"

def answerTag : Answer → String
  | .accepted => "accepted"
  | .answered _ => "answered"
  | .rejected _ => "rejected"
  | .invalidCaller | .invalid _ => "invalid"

def Expect.head (now : Int) : Expect v → List ErlangTerm
  | .answered to o => [.atom "answer", .int now, .bin to, .atom (outcomeTag o)]
  | .applied _ => [.atom "event", .int now]
  | .sent _ x n _ => [.atom "request", .int now, .bin x, .bin n]

def Expect.ty : Expect v → Option Ty
  | .answered _ (.halted (.answered ⟨t, _⟩)) | .answered _ (.halted (.rejected ⟨t, _⟩)) => some t
  | .answered _ _ => none
  | .applied _ => some v.event
  | .sent _ _ _ ⟨t, _⟩ => some t

def Expect.body : Expect v → Option (List (Tree Key))
  | .answered _ .accepted => some []
  | .answered _ (.halted (.answered ⟨t, x⟩)) | .answered _ (.halted (.rejected ⟨t, x⟩)) => (valTree T t x).map ([·])
  | .answered _ (.halted (.invalid w)) => some (Inadmissible.trees w)
  | .answered _ (.halted (.refused _)) | .answered _ (.halted (.fault _)) => none
  | .applied ev => (valTree T v.event ev).map ([·])
  | .sent id _ _ ⟨t, i⟩ => (valTree T t i).map fun tr => [.leaf (.wire id), tr]

def Expect.tree (now : Int) (e : Expect v) : Option (Tree Key) :=
  (e.body T v).map fun b => .seq [.seq ((e.head v now).map .atom), .seq b]

end

def Line.head : Line → Option (List ErlangTerm)
  | .answered t to a => some [.atom "answer", .int t, .bin to, .atom (answerTag a)]
  | .applied t _ => some [.atom "event", .int t]
  | .sent t _ x n _ => some [.atom "request", .int t, .bin x, .bin n]
  | _ => none

section
variable (T : List TypeDecl)

def Line.body (ty : Option Ty) : Line → Option (List (Tree Name))
  | .answered _ _ .accepted => some []
  | .answered _ _ (.answered w) | .answered _ _ (.rejected w) | .applied _ w =>
    ty.bind fun t => (wireTree T t w).map ([·])
  | .answered _ _ .invalidCaller => some (Inadmissible.trees .callers)
  | .answered _ _ (.invalid rs) => some (Inadmissible.trees (.rules rs))
  | .sent _ id _ _ w => ty.bind fun t => (wireTree T t w).map fun tr => [.leaf (.wire id), tr]
  | _ => none

def lineTree (ty : Option Ty) (l : Line) : Option (Tree Name) := do
  pure (.seq [.seq ((← l.head).map .atom), .seq (← l.body T ty)])

variable (v : ServiceV)

def TreeW (β : Key → Name) (now : Int) (e : Expect v) (l : Line) : Prop :=
  ∃ te tl, e.tree T v now = some te ∧ lineTree T (Expect.ty v e) l = some tl ∧ Tree.Same (te.map β) tl

end

end Tazuna.Trace
