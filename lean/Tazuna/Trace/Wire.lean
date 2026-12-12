import Tazuna.Semantics.Rules
import Tazuna.Wire

namespace Tazuna.Trace

open Tazuna.Ir

def encNil : (vs : List (Alt Ty)) → (Ty.semAltsWith Dsl.base vs).1 → Option Wire
  | ⟨_, []⟩ :: _, .inl _ => some .null
  | _, _ => none

def decNil : (vs : List (Alt Ty)) → Wire → Option (Ty.semAltsWith Dsl.base vs).1
  | ⟨_, []⟩ :: _, .null => some (.inl ())
  | _, _ => none

def freshWire (s : String) : Wire := .obj [("fresh", .str s)]

/-- A custom type's value on the wire: an object whose one key names the variant and holds the object of its fields. -/
def variantOf? : Wire → Option (String × List (String × Wire))
  | .obj [(tag, .obj kvs)] => some (tag, kvs)
  | _ => none

theorem variantOf?_eq {w : Wire} {tag : String} {kvs : List (String × Wire)} (h : variantOf? w = some (tag, kvs)) :
    w = .obj [(tag, .obj kvs)] := by
  unfold variantOf? at h
  split at h
  · cases h; rfl
  · cases h

def freshName? : List (String × Wire) → Option String
  | [("fresh", .str s)] => some s
  | _ => none

theorem freshName?_eq {kvs : List (String × Wire)} {s : String} : freshName? kvs = some s ↔ kvs = [("fresh", .str s)] := by
  constructor
  · intro h
    unfold freshName? at h
    split at h
    · cases h; rfl
    · cases h
  · rintro rfl; rfl

def freshOf : Option IdV → Option IdV
  | some (.fresh a b) => some (.fresh a b)
  | _ => none

section
variable (name : IdV → Option String)

mutual
def enc : (t : Ty) → t.den0 → Option Wire
  | .int, n | .span, n => some (.num n)
  | .bool, b => some (.bool b)
  | .str, s => some (.str s.1)
  | .list t, xs => (xs.mapM (enc t)).map .arr
  | .bag t, xs => ((Ty.sortBy t xs).mapM (enc t)).map .arr
  | .tuple ts, x => (encs ts x).map .arr
  | .adt i _ vs, x =>
    if i = PreludeTy.nil.index then encNil vs x
    else if (vs.map (·.name)).Nodup then encAlts vs x else none
  | .table k v, x => ((Ty.sortKeys k v x.1).mapM fun (a, b) => do pure (Wire.arr [← enc k a, ← enc v b])).map .arr
  | .point _, n => some (.num n)
  | .id, .fresh a b => (name (.fresh a b)).map freshWire
  | .id, .named s => some (.str s.1)
  | .fn .., _ | .param _, _ | .dsl .., _ => none
def encs : (ts : List Ty) → (Ty.semsWith Dsl.base ts).1 → Option (List Wire)
  | [], () => some []
  | t :: ts, (x, xs) => do pure ((← enc t x) :: (← encs ts xs))
def encAlts : (vs : List (Alt Ty)) → (Ty.semAltsWith Dsl.base vs).1 → Option Wire
  | [], x => nomatch x
  | ⟨n, fs⟩ :: _, .inl x => do
    let keys ← Alt.keys? ⟨n, fs⟩
    let ws ← encFields fs x
    pure (.obj [(n, .obj (sortKeys (keys.zip ws)))])
  | _ :: vs, .inr y => encAlts vs y
def encFields : (ts : List (Field Ty)) → (Ty.semFieldsWith Dsl.base ts).1 → Option (List Wire)
  | [], () => some []
  | ⟨_, t⟩ :: ts, (x, xs) => do pure ((← enc t x) :: (← encFields ts xs))
end

theorem enc_adt {i : Nat} (hi : i ≠ PreludeTy.nil.index) (a : List Ty) (vs : List (Alt Ty)) (x : (Ty.adt i a vs).den0) :
    enc name (.adt i a vs) x = if (vs.map (·.name)).Nodup then encAlts name vs x else none := ite_eq_right hi

end

end Tazuna.Trace

namespace Tazuna.Trace

open Tazuna.Ir

section
variable (lookup : String → Option IdV)

mutual
def dec : (t : Ty) → Wire → Option t.den0
  | .int, .num n | .span, .num n => some n
  | .str, .str s => Str.of? s
  | .bool, .bool b => some b
  | .list t, .arr ws => ws.mapM (dec t)
  | .bag t, .arr ws => ws.mapM (dec t)
  | .tuple ts, .arr ws => decs ts ws
  | .adt i _ vs, w =>
    if i = PreludeTy.nil.index then decNil vs w
    else if (vs.map (·.name)).Nodup then (variantOf? w).bind fun (tag, kvs) => decAlts kvs tag vs
    else none
  | .table k v, .arr ws => do
    let pairs ← ws.mapM fun
      | .arr [a, b] => do pure (← dec k a, ← dec v b)
      | _ => none
    if h : KeysUnique (Ty.semWith Dsl.base k).2 pairs then some ⟨pairs, h⟩ else none
  | .point _, .num n => some n
  | .id, .str s => (Str.of? s).map .named
  | .id, .obj kvs => (freshName? kvs).bind fun s => freshOf (lookup s)
  | _, _ => none
def decs : (ts : List Ty) → List Wire → Option (Ty.semsWith Dsl.base ts).1
  | [], [] => some ()
  | t :: ts, w :: ws => do pure (← dec t w, ← decs ts ws)
  | _, _ => none
def decFields (kvs : List (String × Wire)) : (fs : List (Field Ty)) → List String → Option (Ty.semFieldsWith Dsl.base fs).1
  | [], [] => some ()
  | ⟨_, f⟩ :: fs, key :: keys => do pure (← dec f (← kvs.lookup key), ← decFields kvs fs keys)
  | _, _ => none
/-- The value of the first variant named `tag`, read from the object `kvs` of its fields. -/
def decAlts (kvs : List (String × Wire)) (tag : String) : (vs : List (Alt Ty)) → Option (Ty.semAltsWith Dsl.base vs).1
  | [] => none
  | ⟨n, fs⟩ :: vs =>
    if n = tag then do
      let keys ← Alt.keys? ⟨n, fs⟩
      if kvs.length == keys.length then pure (.inl (← decFields kvs fs keys)) else none
    else (decAlts kvs tag vs).map .inr
end

theorem dec_adt {i : Nat} (hi : i ≠ PreludeTy.nil.index) (a : List Ty) (vs : List (Alt Ty)) (w : Wire) :
    dec lookup (.adt i a vs) w =
      if (vs.map (·.name)).Nodup then (variantOf? w).bind fun (tag, kvs) => decAlts lookup kvs tag vs else none :=
  ite_eq_right hi

end

#guard enc (fun _ => none) (.bag .int) ([2, 1, 2] : List Int) == some (Wire.arr [.num 1, .num 2, .num 2])

end Tazuna.Trace
