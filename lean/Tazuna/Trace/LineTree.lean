import Tazuna.Trace.Run
import Tazuna.Trace.Candidates

namespace Tazuna.Trace

variable {T : List Ir.TypeDecl}

open Tazuna.Ir Tazuna.Ir.Step

def freshKeys (xs : List IdV) : List Key := xs.filterMap fun
  | .fresh a b => some (.id (.fresh a b))
  | .named _ => none

def litTree {α : Type} : Wire → Option (Tree α)
  | .bool b => some (.atom (.atom (if b then "true" else "false")))
  | .null => some (.atom (.atom "nil"))
  | _ => none

section

/-- The tree of a value of variants: the variant's name followed by its fields' trees by `f`. -/
def valAlts (vs : List (Alt Ty)) (x : (Ty.semAltsWith Dsl.base T vs).1)
    (f : (v : Fin vs.length) → (Ty.semsWith Dsl.base T (vs.get v).tys).1 → Option (List (Tree Key))) :
    Option (Tree Key) := do
  let _ ← (vs.get (Alts.view x).1).keys?
  let ts ← f (Alts.view x).1 (Alts.view x).2
  pure (.seq (.atom (.bin (vs.get (Alts.view x).1).name) :: ts))

def valTree : (t : Ty) → t.den0 T → Option (Tree Key)
  | .int, n | .span, n => some (.atom (.int n))
  | .str, s => some (.atom (.bin s.1))
  | .bool, b => litTree (.bool b)
  | .list t, xs => (xs.mapM (valTree t)).map .seq
  | .bag t, xs => (xs.mapM (valTree t)).map .bag
  | .tuple ts, x => (encsBy ts x fun t _ y => valTree t y).map .seq
  | .adt i args, x =>
    if i = PreludeTy.nil.index then (encNil _ (Adt.toAlts x)).bind litTree
    else if ((TypeDecl.altsAt T i args).map (·.name)).Nodup then
      valAlts _ (Adt.toAlts x) fun _ y => encsBy _ y fun t _ z => valTree t z
    else none
  | .table k v, x => (x.1.mapM fun (a, b) => do pure (Tree.seq [← valTree k a, ← valTree v b])).map .bag
  | .point _, n => some (.atom (.int n))
  | .id, .fresh a b => some (.leaf (.id (.fresh a b)))
  | .id, .named s => some (.atom (.bin s.1))
  | .fn .., _ | .param _, _ | .dsl .., _ => none
termination_by t => t.size T

/-- A tuple's trees. -/
abbrev valTrees (ts : List Ty) (x : (Ty.semsWith Dsl.base T ts).1) : Option (List (Tree Key)) :=
  encsBy ts x fun t _ y => valTree t y

theorem valTree_tuple (ts : List Ty) (x : (Ty.tuple ts).den0 T) : valTree (.tuple ts) x = (valTrees ts x).map .seq := by
  rw [valTree]

theorem valTree_nil (a : List Ty) (x : (Ty.adt PreludeTy.nil.index a).den0 T) :
    valTree (.adt PreludeTy.nil.index a) x = (encNil _ (Adt.toAlts x)).bind litTree := by
  rw [valTree, ite_eq_left rfl]

theorem valTree_adt {i : Nat} (hi : i ≠ PreludeTy.nil.index) (a : List Ty) (x : (Ty.adt i a).den0 T) :
    valTree (.adt i a) x = if ((TypeDecl.altsAt T i a).map (·.name)).Nodup then
      valAlts _ (Adt.toAlts x) (fun _ y => valTrees _ y) else none := by
  rw [valTree, ite_eq_right hi]

/-- The trees of wire values read as the types `ts` in turn, each by `f`. -/
def wireTreesBy : (ts : List Ty) → List Wire → ((t : Ty) → t ∈ ts → Wire → Option (Tree Name)) →
    Option (List (Tree Name))
  | [], [], _ => some []
  | t :: ts, w :: ws, f => do
    pure ((← f t List.mem_cons_self w) :: (← wireTreesBy ts ws fun t' h => f t' (List.mem_cons_of_mem _ h)))
  | _, _, _ => none

/-- The trees of the values at `keys` in the object `kvs`, read as the types `ts` in turn, each by `f`. -/
def wireFieldsBy (kvs : List (String × Wire)) : (ts : List Ty) → List String →
    ((t : Ty) → t ∈ ts → Wire → Option (Tree Name)) → Option (List (Tree Name))
  | [], [], _ => some []
  | t :: ts, key :: keys, f => do
    pure ((← f t List.mem_cons_self (← kvs.lookup key)) ::
      (← wireFieldsBy kvs ts keys fun t' h => f t' (List.mem_cons_of_mem _ h)))
  | _, _, _ => none

/-- The tree of the first variant named `tag`: its name followed by its fields' trees by `f` at its keys. -/
def wireAlts (kvs : List (String × Wire)) (tag : String) : (vs : List (Alt Ty)) →
    ((v : Fin vs.length) → List String → Option (List (Tree Name))) → Option (Tree Name)
  | [], _ => none
  | ⟨n, fs⟩ :: vs, f =>
    if n = tag then do
      let keys ← Alt.keys? ⟨n, fs⟩
      if kvs.length = keys.length then pure (.seq (.atom (.bin n) :: (← f ⟨0, by simp⟩ keys))) else none
    else wireAlts kvs tag vs fun v => f v.succ

def wireTree : (t : Ty) → Wire → Option (Tree Name)
  | .int, w | .span, w => match w with
    | .num n => some (.atom (.int n))
    | _ => none
  | .str, w => match w with
    | .str s => some (.atom (.bin s))
    | _ => none
  | .bool, w => match w with
    | .bool b => litTree (.bool b)
    | _ => none
  | .list t, w => match w with
    | .arr ws => (ws.mapM (wireTree t)).map .seq
    | _ => none
  | .bag t, w => match w with
    | .arr ws => (ws.mapM (wireTree t)).map .bag
    | _ => none
  | .tuple ts, w => match w with
    | .arr ws => (wireTreesBy ts ws fun t _ w => wireTree t w).map .seq
    | _ => none
  | .adt i args, w =>
    if i = PreludeTy.nil.index then
      (if (decNil (T := T) (TypeDecl.altsAt T i args) w).isSome then litTree w else none)
    else if ((TypeDecl.altsAt T i args).map (·.name)).Nodup then
      (variantOf? w).bind fun (tag, kvs) => wireAlts kvs tag (TypeDecl.altsAt T i args) fun v keys =>
        wireFieldsBy kvs ((TypeDecl.altsAt T i args).get v).tys keys fun t _ w => wireTree t w
    else none
  | .table k v, w => match w with
    | .arr ws => (ws.mapM fun w => (pairOf (wireTree k) (wireTree v) w).map fun (a, b) => Tree.seq [a, b]).map .bag
    | _ => none
  | .point _, w => match w with
    | .num n => some (.atom (.int n))
    | _ => none
  | .id, w => match w with
    | .str s => some (.atom (.bin s))
    | .obj kvs => (freshName? kvs).map fun s => .leaf (.id s)
    | _ => none
  | .fn .., _ | .param _, _ | .dsl .., _ => none
termination_by t => t.size T

/-- The trees of wire values read as the types `ts`. -/
abbrev wireTrees (ts : List Ty) (ws : List Wire) : Option (List (Tree Name)) :=
  wireTreesBy ts ws fun t _ w => wireTree (T := T) t w

/-- The trees of the values at `keys` in `kvs`, read as the types `ts`. -/
abbrev wireFields (kvs : List (String × Wire)) (ts : List Ty) (keys : List String) : Option (List (Tree Name)) :=
  wireFieldsBy kvs ts keys fun t _ w => wireTree (T := T) t w

theorem wireTree_tuple (ts : List Ty) (ws : List Wire) :
    wireTree (T := T) (.tuple ts) (.arr ws) = (wireTrees (T := T) ts ws).map .seq := by
  rw [wireTree.eq_def]

theorem wireTree_nil (a : List Ty) (w : Wire) :
    wireTree (T := T) (.adt PreludeTy.nil.index a) w =
      if (decNil (T := T) (TypeDecl.altsAt T PreludeTy.nil.index a) w).isSome then litTree w else none := by
  rw [wireTree.eq_def]
  exact ite_eq_left rfl

theorem wireTree_adt {i : Nat} (hi : i ≠ PreludeTy.nil.index) (a : List Ty) (w : Wire) :
    wireTree (T := T) (.adt i a) w =
      if ((TypeDecl.altsAt T i a).map (·.name)).Nodup then
        (variantOf? w).bind fun (tag, kvs) => wireAlts kvs tag (TypeDecl.altsAt T i a) fun v keys =>
          wireFields (T := T) kvs ((TypeDecl.altsAt T i a).get v).tys keys
      else none := by
  rw [wireTree.eq_def]
  exact ite_eq_right hi

variable (v : ServiceV T)

inductive Expect where
  | responded (to : String) (outcome : Outcome T)
  | applied (event : v.event.den0 T)
  | sent (id : Nat) (external name : String) (payload : WireVal T)

def expects (x : Input v) (responseTo : Option String) (r : Stepped v) : List (Expect v) :=
  responseTo.toList.map (Expect.responded · r.outcome) ++ (x.shownEvents r.events).map .applied ++
    r.out.map fun o => .sent o.id o.external o.name o.payload

def Expect.toLine (idName : IdV → String) (wireName : Nat → String) : Expect v → Option Line
  | .responded to o => match o with
    | .accepted => some (.responded to .accepted)
    | .halted (.resolved ⟨t, x⟩) => (enc (some ∘ idName) t x).map fun w => .responded to (.resolved w)
    | .halted (.rejected ⟨t, x⟩) => (enc (some ∘ idName) t x).map fun w => .responded to (.rejected w)
    | .halted (.invalid w) => some (.responded to w.response)
    | .halted (.notEnabled _) | .halted (.fault _) => none
  | .applied ev => (enc (some ∘ idName) v.event ev).map .applied
  | .sent id x n ⟨t, i⟩ => (enc (some ∘ idName) t i).map (.sent (wireName id) x n)

def Expect.held : Expect v → List Key
  | .responded _ (.halted (.resolved ⟨t, x⟩)) | .responded _ (.halted (.rejected ⟨t, x⟩)) => freshKeys (idsOf t x)
  | .responded _ _ => []
  | .applied ev => freshKeys (idsOf v.event ev)
  | .sent id _ _ ⟨t, i⟩ => .wire id :: freshKeys (idsOf t i)

def Inadmissible.trees {κ : Type} : Inadmissible → List (Tree κ)
  | .callers => [.atom (.atom "callers")]
  | .rules rs => [.atom (.atom "rules"), .bag (rs.map (.atom ∘ .bin))]

def outcomeTag : Outcome T → String
  | .accepted => "accepted"
  | .halted (.resolved _) => "resolved"
  | .halted (.rejected _) => "rejected"
  | .halted (.invalid _) => "invalid"
  | .halted (.notEnabled _) => "notEnabled"
  | .halted (.fault _) => "fault"

def responseTag : Response → String
  | .accepted => "accepted"
  | .resolved _ => "resolved"
  | .rejected _ => "rejected"
  | .invalidCaller | .invalid _ => "invalid"

def Expect.head : Expect v → List ErlangTerm
  | .responded to o => [.atom "response", .bin to, .atom (outcomeTag o)]
  | .applied _ => [.atom "event"]
  | .sent _ x n _ => [.atom "request", .bin x, .bin n]

def Expect.ty : Expect v → Option Ty
  | .responded _ (.halted (.resolved ⟨t, _⟩)) | .responded _ (.halted (.rejected ⟨t, _⟩)) => some t
  | .responded _ _ => none
  | .applied _ => some v.event
  | .sent _ _ _ ⟨t, _⟩ => some t

def Expect.body : Expect v → Option (List (Tree Key))
  | .responded _ .accepted => some []
  | .responded _ (.halted (.resolved ⟨t, x⟩)) | .responded _ (.halted (.rejected ⟨t, x⟩)) => (valTree t x).map ([·])
  | .responded _ (.halted (.invalid w)) => some (Inadmissible.trees w)
  | .responded _ (.halted (.notEnabled _)) | .responded _ (.halted (.fault _)) => none
  | .applied ev => (valTree v.event ev).map ([·])
  | .sent id _ _ ⟨t, i⟩ => (valTree t i).map fun tr => [.leaf (.wire id), tr]

def Expect.tree (e : Expect v) : Option (Tree Key) :=
  (e.body v).map fun b => .seq [.seq ((e.head v).map .atom), .seq b]

end

def Line.head : Line → Option (List ErlangTerm)
  | .responded to a => some [.atom "response", .bin to, .atom (responseTag a)]
  | .applied _ => some [.atom "event"]
  | .sent _ x n _ => some [.atom "request", .bin x, .bin n]
  | _ => none

section

def Line.body (T : List TypeDecl) (ty : Option Ty) : Line → Option (List (Tree Name))
  | .responded _ .accepted => some []
  | .responded _ (.resolved w) | .responded _ (.rejected w) | .applied w =>
    ty.bind fun t => (wireTree (T := T) t w).map ([·])
  | .responded _ .invalidCaller => some (Inadmissible.trees .callers)
  | .responded _ (.invalid rs) => some (Inadmissible.trees (.rules rs))
  | .sent id _ _ w => ty.bind fun t => (wireTree (T := T) t w).map fun tr => [.leaf (.wire id), tr]
  | _ => none

def lineTree (T : List TypeDecl) (ty : Option Ty) (l : Line) : Option (Tree Name) := do
  pure (.seq [.seq ((← l.head).map .atom), .seq (← l.body T ty)])

variable (v : ServiceV T)

def TreeW (β : Key → Name) (e : Expect v) (l : Line) : Prop :=
  ∃ te tl, e.tree v = some te ∧ lineTree T (Expect.ty v e) l = some tl ∧ Tree.Same (te.map β) tl

end

end Tazuna.Trace
