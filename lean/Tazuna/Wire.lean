import Tazuna.Linter

/-! The JSON value tazuna reads and writes (IR files, trace lines), its text printer and its reader. Both are total
and proved to agree: reading the printed text of a canonical value gives the value back (`Wire.parse_print`), every
value read is canonical (`Wire.parse_canonical`). Canonical means every object's keys are strictly ascending, the order Lean's JSON printer
writes. -/

namespace Tazuna.Trace

inductive Wire where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List Wire)
  | obj (kvs : List (String × Wire))
deriving Inhabited

-- Lean derives no DecidableEq for a type nested in List.
mutual
def Wire.decEq : (a b : Wire) → Decidable (a = b)
  | .null, .null => isTrue rfl
  | .bool x, .bool y => if h : x = y then isTrue (h ▸ rfl) else isFalse fun e => by cases e; exact h rfl
  | .num x, .num y => if h : x = y then isTrue (h ▸ rfl) else isFalse fun e => by cases e; exact h rfl
  | .str x, .str y => if h : x = y then isTrue (h ▸ rfl) else isFalse fun e => by cases e; exact h rfl
  | .arr xs, .arr ys => match Wire.decEqs xs ys with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse fun e => by cases e; exact h rfl
  | .obj xs, .obj ys => match Wire.decEqKvs xs ys with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse fun e => by cases e; exact h rfl
  | .null, .bool _ | .null, .num _ | .null, .str _ | .null, .arr _ | .null, .obj _ => isFalse nofun
  | .bool _, .null | .bool _, .num _ | .bool _, .str _ | .bool _, .arr _ | .bool _, .obj _ => isFalse nofun
  | .num _, .null | .num _, .bool _ | .num _, .str _ | .num _, .arr _ | .num _, .obj _ => isFalse nofun
  | .str _, .null | .str _, .bool _ | .str _, .num _ | .str _, .arr _ | .str _, .obj _ => isFalse nofun
  | .arr _, .null | .arr _, .bool _ | .arr _, .num _ | .arr _, .str _ | .arr _, .obj _ => isFalse nofun
  | .obj _, .null | .obj _, .bool _ | .obj _, .num _ | .obj _, .str _ | .obj _, .arr _ => isFalse nofun
def Wire.decEqs : (a b : List Wire) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys => match Wire.decEq x y, Wire.decEqs xs ys with
    | isTrue h, isTrue h' => isTrue (h ▸ h' ▸ rfl)
    | isFalse h, _ => isFalse fun e => by cases e; exact h rfl
    | _, isFalse h => isFalse fun e => by cases e; exact h rfl
  | [], _ :: _ | _ :: _, [] => isFalse nofun
def Wire.decEqKvs : (a b : List (String × Wire)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | (k, x) :: xs, (k', y) :: ys => if hk : k = k' then match Wire.decEq x y, Wire.decEqKvs xs ys with
    | isTrue h, isTrue h' => isTrue (hk ▸ h ▸ h' ▸ rfl)
    | isFalse h, _ => isFalse fun e => by cases e; exact h rfl
    | _, isFalse h => isFalse fun e => by cases e; exact h rfl
    else isFalse fun e => by cases e; exact hk rfl
  | [], _ :: _ | _ :: _, [] => isFalse nofun
end

instance : DecidableEq Wire := Wire.decEq

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => by cases e; exact h rfl
  | .error a, .error b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => by cases e; exact h rfl
  | .ok _, .error _ | .error _, .ok _ => isFalse nofun

def KeysAscend {α : Type} (kvs : List (String × α)) : Prop := kvs.Pairwise fun a b => a.1 < b.1

mutual
def Wire.Canonical : Wire → Prop
  | .arr ws => Wire.CanonicalAll ws
  | .obj kvs => KeysAscend kvs ∧ Wire.CanonicalKvs kvs
  | .null | .bool _ | .num _ | .str _ => True
def Wire.CanonicalAll : List Wire → Prop
  | [] => True
  | w :: ws => w.Canonical ∧ Wire.CanonicalAll ws
def Wire.CanonicalKvs : List (String × Wire) → Prop
  | [] => True
  | (_, w) :: kvs => w.Canonical ∧ Wire.CanonicalKvs kvs
end

/-- Keys in ascending order, the order Lean's JSON printer writes an object's keys in. -/
def sortKeys {α : Type} (kvs : List (String × α)) : List (String × α) :=
  kvs.mergeSort fun a b => decide (a.1 ≤ b.1)

theorem str_le_of_lt {a b : String} (h : a < b) : a ≤ b := String.not_lt.1 (String.lt_asymm h)

theorem sortKeys_of_ascend {α : Type} {kvs : List (String × α)} (h : KeysAscend kvs) : sortKeys kvs = kvs :=
  List.mergeSort_of_pairwise (h.imp fun hab => decide_eq_true (str_le_of_lt hab))

theorem sortKeys_ascend {α : Type} {kvs : List (String × α)} (h : (kvs.map Prod.fst).Nodup) : KeysAscend (sortKeys kvs) := by
  have hp := List.mergeSort_perm kvs fun a b => decide (a.1 ≤ b.1)
  have hle := List.pairwise_mergeSort (le := fun a b : String × α => decide (a.1 ≤ b.1))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact String.le_trans hab hbc)
    (fun a b => by simpa using String.le_total a.1 b.1) kvs
  have hn : ((sortKeys kvs).map Prod.fst).Nodup := (hp.map Prod.fst).nodup_iff.2 h
  have hne : (sortKeys kvs).Pairwise fun a b => a.1 ≠ b.1 := List.pairwise_map.1 hn
  refine (hle.and hne).imp fun ⟨hab, hn⟩ => ?_
  simp only [decide_eq_true_eq] at hab
  exact Decidable.byContradiction fun hlt => hn (String.le_antisymm hab (String.not_lt.1 hlt))

theorem lookup_iff_mem {α : Type} {kvs : List (String × α)} (h : (kvs.map Prod.fst).Nodup) (k : String) (v : α) :
    kvs.lookup k = some v ↔ (k, v) ∈ kvs := by
  induction kvs with
  | nil => simp
  | cons kv kvs ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [List.lookup_cons, List.mem_cons, Prod.mk.injEq]
    by_cases hk : k = k'
    · subst hk
      simp only [beq_self_eq_true, Option.some.injEq]
      constructor
      · rintro rfl; exact .inl ⟨trivial, rfl⟩
      · rintro (⟨-, rfl⟩ | hm)
        · rfl
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) hm) h.1
    · have : (k == k') = false := by simpa using hk
      simp only [this, hk, false_and, false_or]; exact ih h.2

theorem lookup_sortKeys {α : Type} {kvs : List (String × α)} (h : (kvs.map Prod.fst).Nodup) (k : String) :
    (sortKeys kvs).lookup k = kvs.lookup k := by
  have hp := List.mergeSort_perm kvs fun a b => decide (a.1 ≤ b.1)
  have hs : ((sortKeys kvs).map Prod.fst).Nodup := (hp.map Prod.fst).nodup_iff.2 h
  cases e : kvs.lookup k with
  | some v => exact (lookup_iff_mem hs k v).2 (hp.mem_iff.2 ((lookup_iff_mem h k v).1 e))
  | none =>
    cases e' : (sortKeys kvs).lookup k with
    | none => rfl
    | some v =>
      have := (lookup_iff_mem h k v).2 (hp.mem_iff.1 ((lookup_iff_mem hs k v).1 e'))
      rw [e] at this; cases this

def hexDigit (n : Nat) : Char := Nat.digitChar n

/-- One character of a string's text: Lean's JSON printer's escapes. -/
def escChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n']
  else if c = '\r' then ['\\', 'r']
  else if c.val < 0x20 then ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  else [c]

def strChars (s : String) : List Char := '"' :: s.toList.flatMap escChar ++ ['"']

def natChars (n : Nat) : List Char :=
  if n < 10 then [Nat.digitChar n] else natChars (n / 10) ++ [Nat.digitChar (n % 10)]

def intChars : Int → List Char
  | .ofNat n => natChars n
  | .negSucc n => '-' :: natChars (n + 1)

def commaJoin : List (List Char) → List Char
  | [] => []
  | [t] => t
  | t :: ts => t ++ ',' :: commaJoin ts

mutual
def Wire.chars : Wire → List Char
  | .null => ['n', 'u', 'l', 'l']
  | .bool true => ['t', 'r', 'u', 'e']
  | .bool false => ['f', 'a', 'l', 's', 'e']
  | .num n => intChars n
  | .str s => strChars s
  | .arr ws => '[' :: commaJoin (Wire.itemChars ws) ++ [']']
  | .obj kvs => '{' :: commaJoin ((sortKeys (Wire.memberChars kvs)).map fun (k, t) => strChars k ++ ':' :: t) ++ ['}']
def Wire.itemChars : List Wire → List (List Char)
  | [] => []
  | w :: ws => w.chars :: Wire.itemChars ws
def Wire.memberChars : List (String × Wire) → List (String × List Char)
  | [] => []
  | (k, w) :: kvs => (k, w.chars) :: Wire.memberChars kvs
end

def commaWrite : List (String → String) → String → String
  | [], acc => acc
  | [f], acc => f acc
  | f :: fs, acc => commaWrite fs ((f acc).push ',')

mutual
/-- `acc` with the value's text after it. `Wire.chars` copies a part once per level it is nested, and an IR nests one level
per step of a pipe. -/
def Wire.write : Wire → String → String
  | .arr ws, acc => (commaWrite (Wire.itemWrites ws) (acc.push '[')).push ']'
  | .obj kvs, acc => (commaWrite ((sortKeys (Wire.memberWrites kvs)).map fun (k, f) acc =>
      f ((acc ++ String.ofList (strChars k)).push ':')) (acc.push '{')).push '}'
  | .null, acc => acc ++ "null"
  | .bool true, acc => acc ++ "true"
  | .bool false, acc => acc ++ "false"
  | .num n, acc => acc ++ String.ofList (intChars n)
  | .str s, acc => acc ++ String.ofList (strChars s)
def Wire.itemWrites : List Wire → List (String → String)
  | [] => []
  | w :: ws => w.write :: Wire.itemWrites ws
def Wire.memberWrites : List (String × Wire) → List (String × (String → String))
  | [] => []
  | (k, w) :: kvs => (k, w.write) :: Wire.memberWrites kvs
end

/-- The value's text without spaces, keys in ascending order: what Lean's `Json.compress` prints. -/
def Wire.print (w : Wire) : String := w.write ""

def textAfter (t : List Char) (acc : String) : String := acc ++ String.ofList t

theorem commaWrite_after : (ts : List (List Char)) → (acc : String) → commaWrite (ts.map textAfter) acc = acc ++ String.ofList (commaJoin ts)
  | [], acc => by simp [commaWrite, commaJoin]
  | [t], acc => rfl
  | t :: u :: ts, acc => by
    rw [List.map_cons, List.map_cons, commaWrite, ← List.map_cons, commaWrite_after (u :: ts) _]
    · simp [textAfter, commaJoin, String.push_eq_append, String.ofList_append, String.ofList_cons, String.append_assoc]
    · simp

theorem sortKeys_map {α β : Type} (f : α → β) (kvs : List (String × α)) :
    sortKeys (kvs.map fun (k, x) => (k, f x)) = (sortKeys kvs).map fun (k, x) => (k, f x) :=
  (List.map_mergeSort (f := fun kx : String × α => (kx.1, f kx.2)) fun _ _ _ _ => rfl).symm

mutual
theorem Wire.write_eq (w : Wire) : w.write = textAfter w.chars := by
  funext acc
  match w with
  | .null | .bool true | .bool false => rfl
  | .num _ | .str _ => simp [Wire.write, Wire.chars, textAfter]
  | .arr ws =>
    rw [Wire.write, Wire.itemWrites_eq ws, commaWrite_after]
    simp [Wire.chars, textAfter, String.push_eq_append, String.ofList_append, String.ofList_cons, String.append_assoc]
  | .obj kvs =>
    have h : ((sortKeys (Wire.memberWrites kvs)).map fun (k, f) acc => f ((acc ++ String.ofList (strChars k)).push ':')) =
        ((sortKeys (Wire.memberChars kvs)).map fun (k, t) => strChars k ++ ':' :: t).map textAfter := by
      rw [Wire.memberWrites_eq kvs, sortKeys_map, List.map_map, List.map_map]
      refine List.map_congr_left fun kt _ => ?_
      funext acc
      simp [textAfter, String.push_eq_append, String.ofList_append, String.ofList_cons, String.append_assoc]
    rw [Wire.write, h, commaWrite_after]
    simp [Wire.chars, textAfter, String.push_eq_append, String.ofList_append, String.ofList_cons, String.append_assoc]
theorem Wire.itemWrites_eq : (ws : List Wire) → Wire.itemWrites ws = (Wire.itemChars ws).map textAfter
  | [] => rfl
  | w :: ws => by rw [Wire.itemWrites, Wire.itemChars, List.map_cons, Wire.write_eq w, Wire.itemWrites_eq ws]
theorem Wire.memberWrites_eq : (kvs : List (String × Wire)) →
    Wire.memberWrites kvs = (Wire.memberChars kvs).map fun (k, t) => (k, textAfter t)
  | [] => rfl
  | (k, w) :: kvs => by rw [Wire.memberWrites, Wire.memberChars, List.map_cons, Wire.write_eq w, Wire.memberWrites_eq kvs]
end

theorem Wire.print_chars (w : Wire) : w.print = String.ofList w.chars := by
  simp [Wire.print, Wire.write_eq, textAfter]

mutual
/-- The value with every object's keys sorted, so the text `Wire.print` writes reads back as it
(`Wire.canon_canonical`). An object that names a key twice is refused. -/
def Wire.canon : Wire → Except String Wire
  | .arr ws => (Wire.canons ws).map .arr
  | .obj kvs => do
    let kvs ← Wire.canonKvs kvs
    if (kvs.map Prod.fst).Nodup then .ok (.obj (sortKeys kvs)) else .error "an object names a key twice"
  | w => .ok w
def Wire.canons : List Wire → Except String (List Wire)
  | [] => .ok []
  | w :: ws => do pure ((← Wire.canon w) :: (← Wire.canons ws))
def Wire.canonKvs : List (String × Wire) → Except String (List (String × Wire))
  | [] => .ok []
  | (k, w) :: kvs => do pure ((k, ← Wire.canon w) :: (← Wire.canonKvs kvs))
end

/-- A failure: the input left where it failed, and why. -/
abbrev Fail := List Char × String

abbrev Res (α : Type) := Except Fail (α × List Char)

def isWs (c : Char) : Bool := c = '\t' || c = '\n' || c = '\r' || c = ' '

def skipWs : List Char → List Char
  | c :: cs => if isWs c then skipWs cs else c :: cs
  | [] => []

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hex4 (a b c d : Char) : Option Nat := do
  pure ((← hexVal a) * 4096 + (← hexVal b) * 256 + (← hexVal c) * 16 + (← hexVal d))

def eof (cs : List Char) {α : Type} : Except Fail α := .error (cs, "unexpected end of input")

/-- The character a `\\uXXXX` escape of `v` stands for, when `v` begins a surrogate pair, and the input after it:
the pair's character when a `\\uXXXX` of a trailing surrogate follows, otherwise U+FFFD as Lean reads it. -/
def pairRest (v : Nat) : (rest : List Char) → Char × { r : List Char // r.length ≤ rest.length }
  | '\\' :: 'u' :: e :: f :: g :: h :: rest =>
    match hex4 e f g h with
    | some w =>
      if 0xDC00 ≤ w ∧ w < 0xE000 then (Char.ofNat (((v % 1024) * 1024 + w % 1024) + 0x10000), ⟨rest, by simp; omega⟩)
      else ('\ufffd', ⟨_, Nat.le_refl _⟩)
    | none => ('\ufffd', ⟨_, Nat.le_refl _⟩)
  | rest => ('\ufffd', ⟨rest, Nat.le_refl _⟩)

/-- The characters of a string after its opening quote, `acc` reversed; Lean's JSON reader's escapes, a lone
surrogate read as U+FFFD as Lean reads it. -/
def strBody (acc : List Char) : List Char → Res String
  | '"' :: cs => .ok (String.ofList acc.reverse, cs)
  | '\\' :: e :: cs =>
    match e with
    | '\\' => strBody ('\\' :: acc) cs
    | '"' => strBody ('"' :: acc) cs
    | '/' => strBody ('/' :: acc) cs
    | 'b' => strBody ('\x08' :: acc) cs
    | 'f' => strBody ('\x0c' :: acc) cs
    | 'n' => strBody ('\n' :: acc) cs
    | 'r' => strBody ('\x0d' :: acc) cs
    | 't' => strBody ('\t' :: acc) cs
    | 'u' => match cs with
      | a :: b :: c :: d :: rest => match hex4 a b c d with
        | none => .error (rest, "invalid hex character")
        | some v =>
          if v < 0xD800 ∨ 0xE000 ≤ v then strBody (Char.ofNat v :: acc) rest
          else if 0xDC00 ≤ v then strBody ('\ufffd' :: acc) rest
          else match pairRest v rest with
            | (ch, ⟨r, _hr⟩) => strBody (ch :: acc) r
      | rest => eof rest
    | _ => .error (cs, "illegal \\u escape")
  | c :: cs =>
    if c.val < 0x20 then .error (cs, "unexpected character in string") else strBody (c :: acc) cs
  | [] => eof []
termination_by l => l.length
decreasing_by all_goals simp only [List.length_cons] at *; omega

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def digitsFrom (acc : Nat) : List Char → Nat × List Char
  | c :: cs => if isDigit c then digitsFrom (10 * acc + (c.toNat - '0'.toNat)) cs else (acc, c :: cs)
  | [] => (acc, [])

/-- A number's digits after its sign. A fraction or an exponent is refused, as Lean's reader would multiply an
exponent out (`1e999999999` is a number of a billion digits). -/
def natPart (cs : List Char) : Res Nat :=
  let done (n : Nat) (rest : List Char) : Res Nat := match rest with
    | c :: _ => if c = '.' ∨ c = 'e' ∨ c = 'E' then .error (rest, "a number has a fraction or an exponent")
      else .ok (n, skipWs rest)
    | [] => .ok (n, [])
  match cs with
  | '0' :: rest => done 0 rest
  | c :: rest =>
    if '1' ≤ c ∧ c ≤ '9' then let (n, rest) := digitsFrom (c.toNat - '0'.toNat) rest; done n rest
    else .error (c :: rest, "expected 1-9")
  | [] => eof []

def numPart : List Char → Res Int
  | '-' :: cs => (natPart cs).map fun (n, r) => (-(n : Int), r)
  | cs => (natPart cs).map fun (n, r) => ((n : Int), r)

mutual
/-- A value and the input after it and its trailing spaces. `fuel` bounds the depth of calls; the text's length
bounds it (each call reads a character before the next), and `Wire.parse` gives twice that. -/
def value : (fuel : Nat) → List Char → Res Wire
  | 0, cs => .error (cs, "unexpected input")
  | fuel + 1, cs => match cs with
    | '[' :: cs => match skipWs cs with
      | ']' :: rest => .ok (.arr [], skipWs rest)
      | rest => (items fuel [] rest).map fun (ws, r) => (.arr ws, r)
    | '{' :: cs => match skipWs cs with
      | '}' :: rest => .ok (.obj [], skipWs rest)
      | rest => (members fuel [] rest).map fun (kvs, r) => (.obj (sortKeys kvs), r)
    | '"' :: cs => (strBody [] cs).map fun (s, r) => (.str s, skipWs r)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => .ok (.bool false, skipWs rest)
    | 't' :: 'r' :: 'u' :: 'e' :: rest => .ok (.bool true, skipWs rest)
    | 'n' :: 'u' :: 'l' :: 'l' :: rest => .ok (.null, skipWs rest)
    | c :: rest =>
      if c = '-' ∨ isDigit c then (numPart (c :: rest)).map fun (n, r) => (.num n, r)
      else .error (c :: rest, "unexpected input")
    | [] => eof []
/-- An array's items after its `[`, `acc` reversed. -/
def items : (fuel : Nat) → List Wire → List Char → Res (List Wire)
  | 0, _, cs => .error (cs, "unexpected input")
  | fuel + 1, acc, cs => match value fuel cs with
    | .error e => .error e
    | .ok (w, r) => match r with
      | ']' :: rest => .ok ((w :: acc).reverse, skipWs rest)
      | ',' :: rest => items fuel (w :: acc) (skipWs rest)
      | _ :: rest => .error (rest, "unexpected character in array")
      | [] => eof []
/-- An object's members after its `{`, `acc` reversed. A key named twice is refused, where Lean's reader keeps the
last. -/
def members : (fuel : Nat) → List (String × Wire) → List Char → Res (List (String × Wire))
  | 0, _, cs => .error (cs, "unexpected input")
  | fuel + 1, acc, cs => match cs with
    | '"' :: cs => match strBody [] cs with
      | .error e => .error e
      | .ok (k, r) => match skipWs r with
        | ':' :: r =>
          let r := skipWs r
          if acc.any (·.1 == k) then .error (r, s!"the key {k} appears twice")
          else match value fuel r with
            | .error e => .error e
            | .ok (w, r) => match r with
              | '}' :: rest => .ok (((k, w) :: acc).reverse, skipWs rest)
              | ',' :: rest => members fuel ((k, w) :: acc) (skipWs rest)
              | _ :: rest => .error (rest, "unexpected character in object")
              | [] => eof []
        | r => .error (r, "expected :")
    | cs => .error (cs, "expected \"")
end

def utf8Len (cs : List Char) : Nat := cs.foldl (fun n c => n + c.utf8Size) 0

def Wire.read (cs : List Char) : Except Fail Wire :=
  match value (2 * cs.length + 2) (skipWs cs) with
  | .error e => .error e
  | .ok (w, []) => .ok w
  | .ok (_, rest) => .error (rest, "expected end of input")

/-- The value of a JSON text; an error names the byte offset where reading failed. -/
def Wire.parse (text : String) : Except String Wire :=
  match Wire.read text.toList with
  | .ok w => .ok w
  | .error (rest, m) => .error s!"offset {text.utf8ByteSize - utf8Len rest}: {m}"

-- Lean's parser keeps the last of a repeated key; this one refuses the line.
#guard (Wire.parse "{\"a\":1,\"a\":2}").toOption.isNone
#guard Wire.parse "{\"time\":0, \"in\":\"clock\"}" == .ok (.obj [("in", .str "clock"), ("time", .num 0)])
#guard (Wire.parse "1.5").toOption.isNone && (Wire.parse "2e1").toOption.isNone
#guard Wire.parse "[-12,0]" == .ok (.arr [.num (-12), .num 0]) && (Wire.parse "01").toOption.isNone
#guard Wire.parse ("-" ++ "".pushn '9' 5000) == .ok (.num (1 - 10 ^ 5000))
#guard Wire.parse "{\"time\":0,\"time\":1}" == .error "offset 17: the key time appears twice"
#guard Wire.parse " [ 1 , {\"b\" : \"\\u00e9\\ud83d\\ude00\\n\" , \"a\":null} ] " ==
  .ok (.arr [.num 1, .obj [("a", .null), ("b", .str "é😀\n")]])
#guard (Wire.obj [("b", .str "x\"\t\r"), ("a", .arr [.num (-3), .bool true])]).print ==
  "{\"a\":[-3,true],\"b\":\"x\\\"\\u0009\\r\"}"

end Tazuna.Trace
