import Tazuna.Trace.Json
import Tazuna.Core

/-! What a value looks like in a trace. Its type says how it is read, so a trace names no types.

An id is `{"made":"x"}` where the service made it, and a plain text where anyone else did: a recorder can
know no more. Which id of the spec a made one is, only the run can tell, so the reader is given it. -/

namespace Tazuna.Trace

open Tazuna.Core

/-! ## Ids from outside

The spec numbers them and a trace has texts, so each text is a number: its characters are the digits. -/

private def base : Nat := 0x110000

private def digitsOf (b : Nat) (l : List Char) : Nat := l.foldl (fun n c => n * b + (c.toNat + 1)) 0

def numberOf (s : String) : Nat := digitsOf base s.toList

/-- The digits of such a number, the last one first. -/
private def lettersOf : (fuel : Nat) → Nat → List Char
  | 0, _ | _, 0 => []
  | fuel + 1, n + 1 => Char.ofNat (n % base) :: lettersOf fuel (n / base)

/-- The text with this number. -/
def textOf (n : Nat) : String := String.ofList (lettersOf n n).reverse

private theorem digit {b p q c d : Nat} (hc : c < b) (hd : d < b) (h : p * b + (c + 1) = q * b + (d + 1)) :
    p = q ∧ c = d := by
  have h : p * b + c = q * b + d := by omega
  have hm := congrArg (· % b) h
  have hq := congrArg (· / b) h
  simp only [Nat.mul_comm _ b, Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd,
    Nat.mul_add_div (Nat.zero_lt_of_lt hc), Nat.div_eq_of_lt hc, Nat.div_eq_of_lt hd, Nat.add_zero] at hm hq
  exact ⟨hq, hm⟩

private theorem digits_inj {b : Nat} (small : ∀ c : Char, c.toNat < b) : ∀ l m : List Char,
    digitsOf b l.reverse = digitsOf b m.reverse → l = m
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [digitsOf] at h
  | c :: l, d :: m, h => by
      simp only [digitsOf, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      obtain ⟨hr, hp⟩ := digit (small c) (small d) h
      rw [digits_inj small l m hr, show c = d from Char.ext (UInt32.toNat_inj.1 hp)]

/-- Two texts of one number are one text. -/
theorem numberOf_inj {a b : String} (h : numberOf a = numberOf b) : a = b := by
  have small : ∀ c : Char, c.toNat < base := fun c => by
    have := c.valid
    simp only [Char.toNat, base, UInt32.isValidChar, Nat.isValidChar] at *
    omega
  have := digits_inj small a.toList.reverse b.toList.reverse (by
    rw [List.reverse_reverse, List.reverse_reverse]; exact h)
  exact String.toList_inj.1 (List.reverse_inj.1 this)

/-! ## Reading -/

/-- Why a value is not read. -/
inductive Unread where
  /-- It is not of the form that its type has. -/
  | form (why : String)
  /-- It names an id that the service has not made. -/
  | notMade (name : String)

/-- `f` of each, or the first reason why not. -/
def mapOk {α β ε : Type} (f : α → Except ε β) : List α → Except ε (List β)
  | [] => .ok []
  | x :: xs => match f x with
    | .error e => .error e
    | .ok y => match mapOk f xs with
      | .error e => .error e
      | .ok ys => .ok (y :: ys)

private def expected {α : Type} (what : String) (j : Json) : Except Unread α :=
  .error (.form s!"{what} is expected, and there stands {j.text}")

def readAtom (made : String → Option Ident) : Atom → Json → Except Unread Val
  | .bool, .bool b => .ok (.b b)
  | .str, .str s => match Gleam.Str.of? s with
    | some s => .ok (.s s)
    | none => .error (.form "a text has a character above U+2FFFF")
  | .int, .num n | .instant, .num n | .duration, .num n | .date, .num n => .ok (.n n)
  | .id, .str s => .ok (.id (.outside (numberOf s)))
  | .id, .obj [("made", .str s)] => match made s with
    | some i => .ok (.id i)
    | none => .error (.notMade s)
  | .bool, j => expected "`true` or `false`" j
  | .str, j => expected "a text" j
  | .int, j => expected "a whole number" j
  | .instant, j => expected "a time, in milliseconds from the start of the trace," j
  | .duration, j => expected "a number of milliseconds" j
  | .date, j => expected "a day, counted from 1970-01-01," j
  | .id, j => expected "an id, a text or `{\"made\": ..}`," j
  | .fresh, _ => .error (.form "no value of this type is ever sent")

/-- The key of field `i`: its label, or its place. -/
def fieldKey (label : Option String) (i : Nat) : String := label.elim (toString i) id

def isTuple (name : String) : Bool := name.startsWith "#"

def asArray (what : String) : Json → Except Unread (List Json)
  | .arr items => .ok items
  | j => expected what j

/-- One key, and the object that stands at it. -/
def asOne (name : String) : Json → Except Unread (String × List (String × Json))
  | .obj [(c, .obj fields)] => .ok (c, fields)
  | j => expected s!"an object with one key, a constructor of `{name}`, and an object at it," j

def asRow : Json → Except Unread (Json × Json)
  | .arr [x, y] => .ok (x, y)
  | j => expected "a row, `[key, value]`," j

def asTable (k : Ty) (rows : List (Val × Val)) : Except Unread Val :=
  if apart k (rows.map (·.1)) then .ok (.tbl (rows.foldl (fun t e => Table.insert (Val.eqvAt k) e.1 e.2 t) []))
  else .error (.form "a table has one key twice")

def asNil : Json → Except Unread Val
  | .null => .ok (.con 0 [])
  | j => expected "`null`" j

mutual

def readVal (made : String → Option Ident) : Ty → Json → Except Unread Val
  | .atom a, j => readAtom made a j
  | .data name cs, j =>
      if name == "Nil" then asNil j
      else if isTuple name then (asArray "an array, for a tuple," j).bind (readTuple made cs)
      else (asOne name j).bind fun (c, fields) => readCtor made cs 0 c fields
  | .list a, j => (asArray "an array" j).bind fun items => (mapOk (readVal made a) items).map .lst
  | .bag a, j => (asArray "an array, for a bag," j).bind fun items => (mapOk (readVal made a) items).map .bag
  | .table k v, j => (asArray "an array of rows, for a table," j).bind fun items =>
      (mapOk (fun r => (asRow r).bind fun (x, y) => (readVal made k x).bind fun x =>
        (readVal made v y).map fun y => (x, y)) items).bind (asTable k)
termination_by t _ => sizeOf t

def readTuple (made : String → Option Ident) : Ctors → List Json → Except Unread Val
  | .cons _ fs _, items => (readItems made fs items).map (.con 0)
  | .nil, _ => .error (.form "its type has no value")
termination_by cs _ => sizeOf cs

def readItems (made : String → Option Ident) : Fields → List Json → Except Unread (List Val)
  | .nil, js => if js.isEmpty then .ok [] else .error (.form "an array is longer than its tuple")
  | .cons _ t r, js => match js with
    | j :: js => (readVal made t j).bind fun v => (readItems made r js).map (v :: ·)
    | [] => .error (.form "an array is shorter than its tuple")
termination_by fs _ => sizeOf fs

/-- `k` counts the constructors that were passed. -/
def readCtor (made : String → Option Ident) : Ctors → (k : Nat) → (name : String) → List (String × Json) →
    Except Unread Val
  | .nil, _, name, _ => .error (.form s!"its type has no constructor `{name}`")
  | .cons n fs r, k, name, fields =>
      if n == name then
        if fields.length == fs.count then (readFields made fs 0 fields).map (.con k)
        else .error (.form s!"`{name}` has {fs.count} fields, and here stand {fields.length}")
      else readCtor made r (k + 1) name fields
termination_by cs _ _ _ => sizeOf cs

def readFields (made : String → Option Ident) : Fields → (i : Nat) → List (String × Json) →
    Except Unread (List Val)
  | .nil, _, _ => .ok []
  | .cons l t r, i, fields => match fields.find? (·.1 == fieldKey l i) with
    | none => .error (.form s!"the field `{fieldKey l i}` is missing")
    | some (_, j) => (readVal made t j).bind fun v => (readFields made r (i + 1) fields).map (v :: ·)
termination_by fs _ _ => sizeOf fs

end

/-! ## Writing -/

/-- As a trace shows ids: `name` gives what a made one is called. -/
def showIdent (name : Int → Gleam.Str → String) : Ident → Json
  | .made step label => .obj [("made", .str (name step label))]
  | .outside n => .str (textOf n.toNat)

/-- In the order of their text, since a bag and a table have no order that anyone can rely on. -/
private def inOrder (items : List Json) : List Json :=
  ((items.map fun j => (j.text, j)).mergeSort fun a b => !(b.1 < a.1)).map (·.2)

mutual

def writeVal (ident : Ident → Json) : Ty → Val → Json
  | .atom _, .b b => .bool b
  | .atom _, .n n => .num n
  | .atom _, .s s => .str s.1
  | .atom _, .id i => ident i
  | .data name cs, .con k xs =>
      if name == "Nil" then .null
      else if isTuple name then .arr ((writeCtor ident cs k xs).2.map (·.2))
      else let (c, fields) := writeCtor ident cs k xs; .obj [(c, .obj fields)]
  | .list a, .lst xs => .arr (xs.map (writeVal ident a))
  | .bag a, .bag xs => .arr (inOrder (xs.map (writeVal ident a)))
  | .table k v, .tbl es => .arr (inOrder (es.map fun e => .arr [writeVal ident k e.1, writeVal ident v e.2]))
  | _, _ => .null
termination_by t _ => sizeOf t

def writeCtor (ident : Ident → Json) : Ctors → Nat → List Val → String × List (String × Json)
  | .nil, _, _ => ("", [])
  | .cons n fs _, 0, xs => (n, writeFields ident fs 0 xs)
  | .cons _ _ r, k + 1, xs => writeCtor ident r k xs
termination_by cs _ _ => sizeOf cs

def writeFields (ident : Ident → Json) : Fields → (i : Nat) → List Val → List (String × Json)
  | .cons l t r, i, x :: xs => (fieldKey l i, writeVal ident t x) :: writeFields ident r (i + 1) xs
  | _, _, _ => []
termination_by fs _ _ => sizeOf fs

end

/-! ## Ids of a value -/

mutual

/-- The ids in it that a service made, in the order they stand. -/
def madeIn : Val → List (Int × Gleam.Str)
  | .id (.made step label) => [(step, label)]
  | .con _ xs | .lst xs | .bag xs => madeInAll xs
  | .tbl es => madeInRows es
  | _ => []

def madeInAll : List Val → List (Int × Gleam.Str)
  | [] => []
  | x :: xs => madeIn x ++ madeInAll xs

def madeInRows : List (Val × Val) → List (Int × Gleam.Str)
  | [] => []
  | (k, v) :: es => madeIn k ++ madeIn v ++ madeInRows es

end

/-! ## Reading with more names

Once a value is read, knowing more names changes nothing of it. -/

/-- `g` knows what `f` knows. -/
def Knows (f g : String → Option Ident) : Prop := ∀ s i, f s = some i → g s = some i

variable {f g : String → Option Ident}

theorem mapOk_more {α β ε : Type} {p q : α → Except ε β} (h : ∀ x y, p x = .ok y → q x = .ok y) :
    ∀ {xs : List α} {ys : List β}, mapOk p xs = .ok ys → mapOk q xs = .ok ys
  | [], _, h' => h'
  | x :: xs, ys, h' => by
      unfold mapOk at h' ⊢
      split at h' <;> try cases h'
      rename_i y hy
      split at h' <;> cases h'
      rename_i zs hz
      rw [h x y hy, mapOk_more h hz]

theorem map_ok {α β ε : Type} {e e' : Except ε α} {k : α → β} {y : β} (h : e.map k = .ok y)
    (hx : ∀ x, e = .ok x → e' = .ok x) : e'.map k = .ok y := by
  cases e with
  | error => cases h
  | ok x => rw [hx x rfl]; exact h

theorem bind_ok {α β ε : Type} {e e' : Except ε α} {k k' : α → Except ε β} {y : β} (h : e.bind k = .ok y)
    (he : ∀ x, e = .ok x → e' = .ok x) (hk : ∀ x y, k x = .ok y → k' x = .ok y) : e'.bind k' = .ok y := by
  cases e with
  | error => cases h
  | ok x => rw [he x rfl]; exact hk x y h

private theorem readAtom_more (h : Knows f g) {a : Atom} {j : Json} {v : Val} (hv : readAtom f a j = .ok v) :
    readAtom g a j = .ok v := by
  unfold readAtom at hv ⊢
  split at hv <;> try exact hv
  split at hv <;> cases hv
  rename_i hi
  simp only [h _ _ hi]

mutual

theorem readVal_more (h : Knows f g) (t : Ty) {j : Json} {v : Val} (hv : readVal f t j = .ok v) :
    readVal g t j = .ok v := by
  match t with
  | .atom a => rw [readVal] at hv ⊢; exact readAtom_more h hv
  | .data name cs =>
    rw [readVal] at hv ⊢
    split at hv
    · rename_i c; rw [ite_eq_left c]; exact hv
    rename_i c; rw [ite_eq_right c]
    split at hv
    · rename_i c; rw [ite_eq_left c]; exact bind_ok hv (fun _ => id) fun _ _ => readTuple_more h cs
    · rename_i c; rw [ite_eq_right c]; exact bind_ok hv (fun _ => id) fun _ _ => readCtor_more h cs
  | .list a | .bag a =>
    rw [readVal] at hv ⊢
    exact bind_ok hv (fun _ => id) fun _ _ hv => map_ok hv fun _ => mapOk_more fun _ _ => readVal_more h a
  | .table k w =>
    rw [readVal] at hv ⊢
    exact bind_ok hv (fun _ => id) fun _ _ hv => bind_ok hv (fun _ => mapOk_more fun _ _ hr =>
      bind_ok hr (fun _ => id) fun _ _ hr => bind_ok hr (fun _ => readVal_more h k) fun _ _ hr =>
        map_ok hr fun _ => readVal_more h w) fun _ _ => id
termination_by sizeOf t

theorem readTuple_more (h : Knows f g) (cs : Ctors) {js : List Json} {v : Val} (hv : readTuple f cs js = .ok v) :
    readTuple g cs js = .ok v := by
  match cs with
  | .cons _ fs _ => rw [readTuple] at hv ⊢; exact map_ok hv fun _ => readItems_more h fs
  | .nil => rw [readTuple] at hv; cases hv
termination_by sizeOf cs

theorem readItems_more (h : Knows f g) (fs : Fields) {js : List Json} {vs : List Val}
    (hv : readItems f fs js = .ok vs) : readItems g fs js = .ok vs := by
  match fs with
  | .nil => rw [readItems] at hv ⊢; exact hv
  | .cons _ t r =>
    cases js with
    | nil => rw [readItems] at hv; cases hv
    | cons => rw [readItems] at hv ⊢; exact bind_ok hv (fun _ => readVal_more h t) fun _ _ hv => map_ok hv fun _ => readItems_more h r
termination_by sizeOf fs

theorem readCtor_more (h : Knows f g) (cs : Ctors) {k : Nat} {name : String} {fields : List (String × Json)}
    {v : Val} (hv : readCtor f cs k name fields = .ok v) : readCtor g cs k name fields = .ok v := by
  match cs with
  | .nil => rw [readCtor] at hv; cases hv
  | .cons n fs r =>
    rw [readCtor] at hv ⊢
    split at hv
    · rename_i c; rw [ite_eq_left c]
      split at hv
      · rename_i c; rw [ite_eq_left c]; exact map_ok hv fun _ => readFields_more h fs
      · cases hv
    · rename_i c; rw [ite_eq_right c]; exact readCtor_more h r hv
termination_by sizeOf cs

theorem readFields_more (h : Knows f g) (fs : Fields) {i : Nat} {fields : List (String × Json)}
    {vs : List Val} (hv : readFields f fs i fields = .ok vs) : readFields g fs i fields = .ok vs := by
  match fs with
  | .nil => rw [readFields] at hv ⊢; exact hv
  | .cons l t r =>
    rw [readFields] at hv ⊢
    split at hv
    · cases hv
    · exact bind_ok hv (fun _ => readVal_more h t) fun _ _ hv => map_ok hv fun _ => readFields_more h r
termination_by sizeOf fs

end

end Tazuna.Trace
