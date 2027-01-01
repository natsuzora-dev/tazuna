import Tazuna.Trace.Json

/-! The lines of a trace, format 2. **The format stands here and nowhere else**: `kinds` is read by the
reader, by the writer and by the table of the documents. What a value looks like is in `Trace.Value`. -/

namespace Tazuna.Trace

/-- The number of this format, which the header names. -/
def format : Nat := 2

/-! ## The lines -/

inductive AskKind where
  | command | query
  deriving DecidableEq, Repr

def AskKind.name : AskKind → String
  | .command => "command"
  | .query => "query"

/-- One message that another party sent: how later lines name it, and what it is. -/
structure Sent where
  id : String
  topic : String
  value : Json

/-- What reaches a service, or happens around it. -/
inductive InLine where
  /-- So many milliseconds go by. -/
  | clock (advance : Nat)
  | ask (kind : AskKind) (name id : String) (caller payload : Json)
  /-- Another party has sent these together. The service does not see them yet. `ago` says how long before
  this line that was, where the recorder knows. -/
  | sent (party : String) (ago : Option Nat) (messages : List Sent)
  /-- A message reaches the service. A second such line is a copy. -/
  | arrival (of : String)
  | timer (name : String) (key : Json)

/-- What an ask is answered with. -/
inductive Reply where
  | accepted
  | resolved (result : Json)
  | rejected (why : Json)
  /-- `allows` did not let the caller in. -/
  | badCaller
  /-- These rules of `requires` do not hold. -/
  | badPayload (rules : List String)

/-- What a service did. -/
inductive OutLine where
  | response (to : String) (reply : Reply)
  | event (value : Json)
  | message (topic : String) (value : Json)

inductive Line where
  | in_ (line : InLine)
  | out (line : OutLine)

/-! ## Keys and what stands at them -/

/-- A JSON form: what it is called, how it is read and how it is written. -/
structure Form (α : Type) where
  what : String
  read : Json → Except String α
  write : α → Json

namespace Form

def json : Form Json := ⟨"a value", .ok, id⟩
def text : Form String := ⟨"a text", fun | .str s => .ok s | _ => .error "no text", .str⟩
def nat : Form Nat :=
  ⟨"a whole number, not below 0", fun | .num (.ofNat n) => .ok n | _ => .error "no whole number from 0 on", fun n => .num n⟩

def orNull {α : Type} (f : Form α) : Form (Option α) where
  what := f.what ++ ", or `null`"
  read
    | .null => .ok none
    | j => some <$> f.read j
  write := fun x => x.elim .null f.write

def list {α : Type} (f : Form α) : Form (List α) where
  what := "an array, each item " ++ f.what
  read
    | .arr items => items.mapM f.read
    | _ => .error "no array"
  write := fun xs => .arr (xs.map f.write)

end Form

/-- Some keys of an object, all of which it must have, with what is read from them and written at them. -/
structure Keys (α : Type) where
  keys : List (String × String)
  read : List (String × Json) → Except String α
  write : α → List (String × Json)

namespace Keys

def none_ : Keys Unit := ⟨[], fun _ => .ok (), fun _ => []⟩

def key {α : Type} (name : String) (f : Form α) : Keys α where
  keys := [(name, f.what)]
  read fields := match fields.find? (·.1 == name) with
    | some (_, j) => (f.read j).mapError fun e => s!"at `{name}` stands {e}"
    | none => .error s!"the key `{name}` is missing"
  write x := [(name, f.write x)]

def and {α β : Type} (a : Keys α) (b : Keys β) : Keys (α × β) where
  keys := a.keys ++ b.keys
  read fields := do return (← a.read fields, ← b.read fields)
  write x := a.write x.1 ++ b.write x.2

infixr:35 " &&& " => Keys.and

/-- An object with exactly these keys, besides the `fixed` ones, that are looked at before. -/
def readAll {α : Type} (k : Keys α) (fixed : List String) (fields : List (String × Json)) : Except String α := do
  match fields.find? fun f => !(fixed ++ k.keys.map (·.1)).contains f.1 with
  | some f => .error s!"such a line has no key `{f.1}`"
  | none => k.read fields

def form {α : Type} (what : String) (k : Keys α) : Form α where
  what := what
  read
    | .obj fields => k.readAll [] fields
    | _ => .error "no object"
  write := fun x => .obj (k.write x)

end Keys

/-! ## The kinds of lines -/

/-- A kind of line: what it always says, the keys that differ from line to line, and which lines it is. -/
structure LineKind where
  {Holds : Type}
  says : List (String × String)
  keys : Keys Holds
  make : Holds → Line
  is : Line → Option Holds
  /-- For a reader of the documents. -/
  means : String

open Keys Form

def messageForm : Form Sent :=
  let f := (key "id" text &&& key "topic" text &&& key "value" json).form "a message with `id`, `topic` and `value`"
  { f with read := fun j => (f.read j).map fun (id, topic, value) => { id, topic, value }
           write := fun s => f.write (s.id, s.topic, s.value) }

private def askKind (k : AskKind) (means : String) : LineKind where
  says := [("in", k.name)]
  keys := key "name" text &&& key "id" text &&& key "caller" json &&& key "payload" json
  make := fun (name, id, caller, payload) => .in_ (.ask k name id caller payload)
  is
    | .in_ (.ask j name id caller payload) => if j = k then some (name, id, caller, payload) else none
    | _ => none
  means

/-- **The format.** A line is of the first kind that it says all of. -/
def kinds : List LineKind := [
  { says := [("in", "clock")], keys := key "advance" nat
    make := fun n => .in_ (.clock n), is := fun | .in_ (.clock n) => some n | _ => none
    means := "So many milliseconds go by. No other line moves time." },
  askKind .command "A command is asked, by the name of its function. `id` names the ask, for its response.",
  askKind .query "A query is asked.",
  { says := [("in", "sent")], keys := key "by" text &&& key "ago" (orNull nat) &&& key "messages" (list messageForm)
    make := fun (party, ago, messages) => .in_ (.sent party ago messages)
    is := fun | .in_ (.sent party ago messages) => some (party, ago, messages) | _ => none
    means := "Another party has sent these messages together, `ago` milliseconds before this line; `null` where that is \
      not known. The service does not see them yet." },
  { says := [("in", "arrival")], keys := key "of" text
    make := fun m => .in_ (.arrival m), is := fun | .in_ (.arrival m) => some m | _ => none
    means := "A message that a `sent` line named reaches the service. A second such line is a copy." },
  { says := [("in", "timer")], keys := key "name" text &&& key "key" json
    make := fun (name, k) => .in_ (.timer name k), is := fun | .in_ (.timer name k) => some (name, k) | _ => none
    means := "A timer fires at the row with this key." },
  { says := [("out", "response"), ("outcome", "accepted")], keys := key "to" text
    make := fun to => .out (.response to .accepted)
    is := fun | .out (.response to .accepted) => some to | _ => none
    means := "The command was done." },
  { says := [("out", "response"), ("outcome", "resolved")], keys := key "to" text &&& key "result" json
    make := fun (to, r) => .out (.response to (.resolved r))
    is := fun | .out (.response to (.resolved r)) => some (to, r) | _ => none
    means := "The answer to a query." },
  { says := [("out", "response"), ("outcome", "rejected")], keys := key "to" text &&& key "rejection" json
    make := fun (to, r) => .out (.response to (.rejected r))
    is := fun | .out (.response to (.rejected r)) => some (to, r) | _ => none
    means := "The command was refused, with the reason that the spec gives." },
  { says := [("out", "response"), ("outcome", "invalid"), ("cause", "callers")], keys := key "to" text
    make := fun to => .out (.response to .badCaller)
    is := fun | .out (.response to .badCaller) => some to | _ => none
    means := "`allows` does not let this caller ask." },
  { says := [("out", "response"), ("outcome", "invalid"), ("cause", "rules")]
    keys := key "to" text &&& key "rules" (list text)
    make := fun (to, rs) => .out (.response to (.badPayload rs))
    is := fun | .out (.response to (.badPayload rs)) => some (to, rs) | _ => none
    means := "These rules of `requires` do not hold of what was asked." },
  { says := [("out", "event")], keys := key "value" json
    make := fun v => .out (.event v), is := fun | .out (.event v) => some v | _ => none
    means := "An event of the service's own." },
  { says := [("out", "message")], keys := key "topic" text &&& key "value" json
    make := fun (t, v) => .out (.message t v), is := fun | .out (.message t v) => some (t, v) | _ => none
    means := "The service sent this message." }]

private def says (fields : List (String × Json)) (w : String × String) : Bool :=
  fields.any fun (k, j) => k == w.1 && match j with
    | .str v => v == w.2
    | _ => false

def Line.read : Json → Except String Line
  | .obj fields => match kinds.find? fun k => k.says.all (says fields) with
    | some k => k.make <$> k.keys.readAll (k.says.map (·.1)) fields
    | none => .error "it is no kind of line"
  | _ => .error "it is no object"

def Line.write (l : Line) : Json := match kinds.findSome? fun k => (k.is l).map fun x =>
    k.says.map (fun (key, v) => (key, .str v)) ++ k.keys.write x with
  | some fields => .obj fields
  | none => .null

/-- Every line is of a kind, so what is written says what the line says. -/
theorem Line.write_obj (l : Line) : ∃ fields, l.write = .obj fields := by
  rcases l with l | l
  · cases l with
    | ask k => cases k <;> exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩
  · cases l with
    | response to r => cases r <;> exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩

theorem list_read_write {α : Type} {f : Form α} (h : ∀ x, f.read (f.write x) = .ok x) :
    ∀ xs : List α, (Form.list f).read ((Form.list f).write xs) = .ok xs := by
  have go : ∀ xs : List α, (xs.map f.write).mapM f.read = .ok xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, List.mapM_cons, h, ih]; rfl
  exact go

private theorem key_read {α : Type} {name : String} {f : Form α} {fields : List (String × Json)} {n : String} {j : Json}
    {x : α} (hj : fields.find? (·.1 == name) = some (n, j)) (hx : f.read j = .ok x) : (key name f).read fields = .ok x := by
  simp only [key, hj, hx, Except.mapError]

private theorem and_read {α β : Type} {a : Keys α} {b : Keys β} {fields : List (String × Json)} {x : α} {y : β}
    (ha : a.read fields = .ok x) (hb : b.read fields = .ok y) : (a &&& b).read fields = .ok (x, y) := by
  simp only [Keys.and, ha, hb]; rfl

private theorem read_as {k : LineKind} {fields : List (String × Json)} {x : k.Holds}
    (hk : (kinds.find? fun k => k.says.all (says fields)) = some k)
    (known : (fields.find? fun f => !(k.says.map (·.1) ++ k.keys.keys.map (·.1)).contains f.1) = none)
    (hx : k.keys.read fields = .ok x) : Line.read (.obj fields) = .ok (k.make x) := by
  simp only [Line.read, hk, Keys.readAll, known, hx]; rfl

/-- **What the writer writes, the reader reads as the same line.** -/
theorem Line.read_write (l : Line) : Line.read l.write = .ok l := by
  rcases l with l | l
  · cases l with
    | ask k => cases k <;> rfl
    | sent p ago ms =>
      have hm : (Form.list messageForm).read ((Form.list messageForm).write ms) = .ok ms :=
        list_read_write (fun _ => rfl) ms
      have ha : (orNull nat).read ((orNull nat).write ago) = .ok ago := by cases ago <;> rfl
      change Line.read (.obj [("in", .str "sent"), ("by", .str p), ("ago", (orNull nat).write ago),
        ("messages", (Form.list messageForm).write ms)]) = _
      revert hm ha
      generalize (Form.list messageForm).write ms = j, (orNull nat).write ago = a
      intro hm ha
      exact read_as (k := kinds[3]) (x := (p, ago, ms)) rfl rfl
        (and_read (key_read rfl rfl) (and_read (key_read rfl ha) (key_read rfl hm)))
    | _ => rfl
  · cases l with
    | response to r => cases r with
      | badPayload rs =>
        have hm : (Form.list text).read ((Form.list text).write rs) = .ok rs := list_read_write (fun _ => rfl) rs
        change Line.read (.obj [("out", .str "response"), ("outcome", .str "invalid"), ("cause", .str "rules"),
          ("to", .str to), ("rules", (Form.list text).write rs)]) = _
        revert hm
        generalize (Form.list text).write rs = j
        intro hm
        exact read_as (k := kinds[10]) (x := (to, rs)) rfl rfl (and_read (key_read rfl rfl) (key_read rfl hm))
      | _ => rfl
    | _ => rfl

def headerKeys : Keys (Nat × String) := key "format" nat &&& key "service" text

def header (service : String) : Json := .obj (headerKeys.write (format, service))

/-- The table of the kinds, for the documents. -/
def table : List String :=
  ["| Line | Other keys | It says |", "| --- | --- | --- |"] ++ kinds.map fun k =>
    let fixed := ", ".intercalate (k.says.map fun (a, b) => s!"`\"{a}\":\"{b}\"`")
    let keys := ", ".intercalate (k.keys.keys.map fun (a, b) => s!"`{a}`: {b}")
    s!"| {fixed} | {keys} | {k.means} |"

end Tazuna.Trace
