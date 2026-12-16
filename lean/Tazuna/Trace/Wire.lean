import Tazuna.Semantics.Rules
import Tazuna.Wire

namespace Tazuna.Trace

open Tazuna.Ir

variable {T : TypeTable}


def encNil : (vs : List (Alt Ty)) → (Ty.semAltsWith Dsl.base T vs).1 → Option Wire
  | ⟨_, []⟩ :: _, .inl _ => some .null
  | _, _ => none

def decNil : (vs : List (Alt Ty)) → Wire → Option (Ty.semAltsWith Dsl.base T vs).1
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

/-- A tuple's values each written by `f`; none if one has none. -/
def encsBy {β : Type} : (ts : List Ty) → (Ty.semsWith Dsl.base T ts).1 → ((t : Ty) → t ∈ ts → t.den0 T → Option β) →
    Option (List β)
  | [], (), _ => some []
  | t :: ts, (x, xs), f => do
    pure ((← f t List.mem_cons_self x) :: (← encsBy ts xs fun t' h => f t' (List.mem_cons_of_mem _ h)))

/-- A value of variants on the wire: an object whose one key names the variant and holds the object of its fields,
the fields' wire values by `f`. -/
def encAlts (vs : List (Alt Ty)) (x : (Ty.semAltsWith Dsl.base T vs).1)
    (f : (v : Fin vs.length) → (Ty.semsWith Dsl.base T (vs.get v).tys).1 → Option (List Wire)) : Option Wire := do
  let keys ← (vs.get (Alts.view x).1).keys?
  let ws ← f (Alts.view x).1 (Alts.view x).2
  pure (.obj [((vs.get (Alts.view x).1).name, .obj (sortKeys (keys.zip ws)))])

def enc : (t : Ty) → t.den0 T → Option Wire
  | .int, n | .span, n => some (.num n)
  | .bool, b => some (.bool b)
  | .str, s => some (.str s.1)
  | .list t, xs => (xs.mapM (enc t)).map .arr
  | .bag t, xs => ((Ty.sortBy t xs).mapM (enc t)).map .arr
  | .tuple ts, x => (encsBy ts x fun t _ y => enc t y).map .arr
  | .adt i args, x =>
    if i = PreludeTy.nil.index then encNil _ (Adt.toAlts x)
    else if ((TypeDecl.altsAt T i args).map (·.name)).Nodup then
      encAlts _ (Adt.toAlts x) fun _ y => encsBy _ y fun t _ z => enc t z
    else none
  | .table k v, x => ((Ty.sortKeys k v x.1).mapM fun (a, b) => do pure (Wire.arr [← enc k a, ← enc v b])).map .arr
  | .point _, n => some (.num n)
  | .id, .fresh a b => (name (.fresh a b)).map freshWire
  | .id, .named s => some (.str s.1)
  | .fn .., _ | .param _, _ | .dsl .., _ => none
termination_by t => t.size T

/-- A tuple's wire values. -/
abbrev encs (ts : List Ty) (x : (Ty.semsWith Dsl.base T ts).1) : Option (List Wire) := encsBy ts x fun t _ y => enc name t y

theorem enc_tuple (ts : List Ty) (x : (Ty.tuple ts).den0 T) : enc name (.tuple ts) x = (encs name ts x).map .arr := by
  rw [enc]

theorem enc_nil (a : List Ty) (x : (Ty.adt PreludeTy.nil.index a).den0 T) :
    enc name (.adt PreludeTy.nil.index a) x = encNil _ (Adt.toAlts x) := by
  rw [enc, ite_eq_left rfl]

theorem enc_nil_null (a : List Ty) (x : (Ty.adt PreludeTy.nil.index a).den0 T) :
    enc name (.adt PreludeTy.nil.index a) x = some .null := by
  rw [enc_nil]
  generalize Adt.toAlts x = y
  revert y
  rw [show PreludeTy.nil.index = 0 from rfl, TypeDecl.altsAt_nil]
  intro y; match y with | .inl () => rfl

theorem enc_adt {i : Nat} (hi : i ≠ PreludeTy.nil.index) (a : List Ty) (x : (Ty.adt i a).den0 T) :
    enc name (.adt i a) x = if ((TypeDecl.altsAt T i a).map (·.name)).Nodup then
      encAlts _ (Adt.toAlts x) (fun _ y => encs name _ y) else none := by
  rw [enc, ite_eq_right hi]

end

end Tazuna.Trace

namespace Tazuna.Trace

open Tazuna.Ir

variable {T : TypeTable}

section
variable (lookup : String → Option IdV)

/-- A pair read from a wire array of two values, the first by `f` and the second by `g`. -/
def pairOf {α β : Type} (f : Wire → Option α) (g : Wire → Option β) : Wire → Option (α × β)
  | .arr [a, b] => do pure (← f a, ← g b)
  | _ => none

/-- A tuple read from wire values, each value by `f`. -/
def decsBy : (ts : List Ty) → List Wire → ((t : Ty) → t ∈ ts → Wire → Option (t.den0 T)) →
    Option (Ty.semsWith Dsl.base T ts).1
  | [], [], _ => some ()
  | t :: ts, w :: ws, f => do pure (← f t List.mem_cons_self w, ← decsBy ts ws fun t' h => f t' (List.mem_cons_of_mem _ h))
  | _, _, _ => none

/-- A tuple read from the object `kvs`, the value at each key of `keys` in turn by `f`. -/
def decFieldsBy (kvs : List (String × Wire)) : (ts : List Ty) → List String →
    ((t : Ty) → t ∈ ts → Wire → Option (t.den0 T)) → Option (Ty.semsWith Dsl.base T ts).1
  | [], [], _ => some ()
  | t :: ts, key :: keys, f => do
    pure (← f t List.mem_cons_self (← kvs.lookup key), ← decFieldsBy kvs ts keys fun t' h => f t' (List.mem_cons_of_mem _ h))
  | _, _, _ => none

/-- The value of the first variant named `tag`, its fields read from the object `kvs` by `f` at the variant's keys. -/
def decAlts (kvs : List (String × Wire)) (tag : String) : (vs : List (Alt Ty)) →
    ((v : Fin vs.length) → List String → Option (Ty.semsWith Dsl.base T (vs.get v).tys).1) →
    Option (Ty.semAltsWith Dsl.base T vs).1
  | [], _ => none
  | ⟨n, fs⟩ :: vs, f =>
    if n = tag then do
      let keys ← Alt.keys? ⟨n, fs⟩
      if kvs.length == keys.length then pure (.inl ((← f ⟨0, by simp⟩ keys))) else none
    else (decAlts kvs tag vs fun v => f v.succ).map .inr

def dec : (t : Ty) → Wire → Option (t.den0 T)
  | .int, w | .span, w => match w with
    | .num n => some n
    | _ => none
  | .str, w => match w with
    | .str s => Str.of? s
    | _ => none
  | .bool, w => match w with
    | .bool b => some b
    | _ => none
  | .list t, w => match w with
    | .arr ws => ws.mapM (dec t)
    | _ => none
  | .bag t, w => match w with
    | .arr ws => ws.mapM (dec t)
    | _ => none
  | .tuple ts, w => match w with
    | .arr ws => decsBy ts ws fun t _ w => dec t w
    | _ => none
  | .adt i args, w =>
    if i = PreludeTy.nil.index then (decNil _ w).map Adt.ofAlts
    else if ((TypeDecl.altsAt T i args).map (·.name)).Nodup then
      ((variantOf? w).bind fun (tag, kvs) =>
        decAlts kvs tag _ fun _ keys => decFieldsBy kvs _ keys fun t _ w => dec t w).map Adt.ofAlts
    else none
  | .table k v, w => match w with
    | .arr ws => do
      let pairs ← ws.mapM (pairOf (dec k) (dec v))
      if h : KeysUnique (Ty.semWith Dsl.base T k).2 pairs then some ⟨pairs, h⟩ else none
    | _ => none
  | .point _, w => match w with
    | .num n => some n
    | _ => none
  | .id, w => match w with
    | .str s => (Str.of? s).map .named
    | .obj kvs => (freshName? kvs).bind fun s => freshOf (lookup s)
    | _ => none
  | .fn .., _ | .param _, _ | .dsl .., _ => none
termination_by t => t.size T

/-- A tuple read from wire values. -/
abbrev decs (ts : List Ty) (ws : List Wire) : Option (Ty.semsWith Dsl.base T ts).1 := decsBy ts ws fun t _ w => dec lookup t w

/-- A tuple read from the object `kvs` at `keys`. -/
abbrev decFields (kvs : List (String × Wire)) (ts : List Ty) (keys : List String) : Option (Ty.semsWith Dsl.base T ts).1 :=
  decFieldsBy kvs ts keys fun t _ w => dec lookup t w

theorem dec_tuple (ts : List Ty) (ws : List Wire) : dec lookup (.tuple ts) (.arr ws) = decs lookup ts ws (T := T) := by
  rw [dec.eq_def]

theorem dec_list (t : Ty) (ws : List Wire) : dec lookup (.list t) (.arr ws) = ws.mapM (dec lookup t (T := T)) := by
  rw [dec.eq_def]

theorem dec_bag (t : Ty) (ws : List Wire) : dec lookup (.bag t) (.arr ws) = ws.mapM (dec lookup t (T := T)) := by
  rw [dec.eq_def]

theorem dec_table (k v : Ty) (ws : List Wire) : dec lookup (.table k v) (.arr ws) = (do
    let pairs ← ws.mapM (pairOf (dec lookup k) (dec lookup v))
    if h : KeysUnique (Ty.semWith Dsl.base T k).2 pairs then some ⟨pairs, h⟩ else none) := by
  rw [dec.eq_def]

theorem dec_nil (a : List Ty) (w : Wire) :
    dec lookup (.adt PreludeTy.nil.index a) w (T := T) = (decNil _ w).map Adt.ofAlts := by
  rw [dec.eq_def]
  exact ite_eq_left rfl

theorem dec_adt {i : Nat} (hi : i ≠ PreludeTy.nil.index) (a : List Ty) (w : Wire) :
    dec lookup (.adt i a) w (T := T) =
      if ((TypeDecl.altsAt T i a).map (·.name)).Nodup then
        ((variantOf? w).bind fun (tag, kvs) => decAlts kvs tag _ fun _ keys => decFields lookup kvs _ keys).map Adt.ofAlts
      else none := by
  rw [dec.eq_def]
  exact ite_eq_right hi

end

#guard enc (T := TypeTable.ofPrelude) (fun _ => none) (.bag .int) ([2, 1, 2] : List Int) == some (Wire.arr [.num 1, .num 2, .num 2])

end Tazuna.Trace
