import Lean.Data.Json
import Tazuna.Trace.Wire

/-! The lines of a trace. Snapshots, the traces explore and search write, and verify's input share one format: a header line
`{"trace":1,"service":...}`, then one line per input (`"in"`) or output (`"out"`) of the service, each with the
service's time in ms. Inputs: a clock line, which moves time and fires the one timer it names, if any, by its
machine's name and its instance's key; a request to a command or query, with an `id`
the trace chooses; an answer to a request the service sent, naming it in `to`; an event the service subscribes to,
naming its source as the service's event lines do (`ServiceV.eventName`). Outputs: the answer to a request, naming it
in `to`; each event the service applied but a subscription's wrap of an event line's value, which follows from the spec;
each request the service sends, with its wire `id`. Payloads are values on the wire (`Tazuna.Trace.Wire`); `Line.ofWire_toWire` reads back every line
written. -/

namespace Tazuna.Trace

/-- How the service answered a request. -/
inductive Answer where
  | accepted
  | answered (output : Wire)
  | rejected (rejection : Wire)
  /-- Invalid: `callers` does not list the origin. -/
  | invalidCaller
  /-- Invalid: the input breaks these `accepts` rules. -/
  | invalid (rules : List String)
deriving Inhabited, DecidableEq

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => by cases e; exact h rfl
  | .error a, .error b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => by cases e; exact h rfl
  | .ok _, .error _ | .error _, .ok _ => isFalse nofun

inductive Line where
  | clock (time : Int) (timer : Option (String × Wire))
  | request (time : Int) (id name : String) (caller input : Wire)
  | answer (time : Int) (to : String) (result : Except Wire Wire)
  | event (time : Int) (name : String) (value : Wire)
  | answered (time : Int) (to : String) (answer : Answer)
  | applied (time : Int) (value : Wire)
  | sent (time : Int) (id external name : String) (input : Wire)
deriving Inhabited, DecidableEq

/-- Whether the line is an input, which opens the window of outputs that follow it. -/
def Line.isIn : Line → Bool
  | .clock .. | .request .. | .answer .. | .event .. => true
  | .answered .. | .applied .. | .sent .. => false

def Line.time : Line → Int
  | .clock t _ | .request t .. | .answer t .. | .event t .. | .answered t .. | .applied t .. | .sent t .. => t

def Line.toWire : Line → Wire
  | .clock t none => .obj [("time", .num t), ("in", .str "clock")]
  | .clock t (some (m, k)) => .obj [("time", .num t), ("in", .str "clock"), ("machine", .str m), ("key", k)]
  | .request t id n c i => .obj [("time", .num t), ("in", .str "request"), ("id", .str id), ("name", .str n),
      ("caller", c), ("input", i)]
  | .answer t to (.ok v) => .obj [("time", .num t), ("in", .str "answer"), ("to", .str to), ("ok", v)]
  | .answer t to (.error v) => .obj [("time", .num t), ("in", .str "answer"), ("to", .str to), ("error", v)]
  | .event t n v => .obj [("time", .num t), ("in", .str "event"), ("name", .str n), ("value", v)]
  | .answered t to .accepted => .obj [("time", .num t), ("out", .str "answer"), ("to", .str to),
      ("outcome", .str "accepted")]
  | .answered t to (.answered v) => .obj [("time", .num t), ("out", .str "answer"), ("to", .str to),
      ("outcome", .str "answered"), ("output", v)]
  | .answered t to (.rejected v) => .obj [("time", .num t), ("out", .str "answer"), ("to", .str to),
      ("outcome", .str "rejected"), ("rejection", v)]
  | .answered t to .invalidCaller => .obj [("time", .num t), ("out", .str "answer"), ("to", .str to),
      ("outcome", .str "invalid"), ("cause", .str "callers")]
  | .answered t to (.invalid rs) => .obj [("time", .num t), ("out", .str "answer"), ("to", .str to),
      ("outcome", .str "invalid"), ("cause", .str "rules"), ("rules", .arr (rs.map .str))]
  | .applied t v => .obj [("time", .num t), ("out", .str "event"), ("value", v)]
  | .sent t id x n i => .obj [("time", .num t), ("out", .str "request"), ("id", .str id), ("external", .str x),
      ("name", .str n), ("input", i)]

def Wire.str? : Wire → Option String
  | .str s => some s
  | _ => none

def Wire.strs? : Wire → Option (List String)
  | .arr ws => ws.mapM Wire.str?
  | _ => none

/-- Why a JSON value is no trace line. Each kind of line has exactly the keys `Line.toWire` writes for it, so a key
of another kind or none is refused, as a value of a wrong JSON type is, not read as absent. -/
inductive LineError where
  | notObject
  /-- The line lacks a key its kind has; a line with neither `in` nor `out` lacks `in`. -/
  | missingKey (key : String)
  /-- A key holds another JSON type than its kind gives it (`type`: string, integer or list of strings). -/
  | keyType (key type : String)
  /-- A key that tells the line's kind (`in`, `out`, `outcome`, `cause`) holds no kind's name. -/
  | unknownTag (key value : String)
  /-- The line has a key its kind does not have. -/
  | extraKey (key : String)
deriving DecidableEq

def Wire.keys : Wire → List String
  | .obj kvs => kvs.map (·.1)
  | _ => []

/-- Reads the line the keys write, by the keys that tell its kind and then that kind's own keys. -/
def Line.read (kvs : List (String × Wire)) : Except LineError Line := do
  let field (k : String) : Option Wire := kvs.lookup k
  let need (k : String) : Except LineError Wire := match field k with
    | some w => pure w
    | none => throw (.missingKey k)
  let str (k : String) : Except LineError String := do match ← need k with
    | .str s => pure s
    | _ => throw (.keyType k "string")
  let num (k : String) : Except LineError Int := do match ← need k with
    | .num n => pure n
    | _ => throw (.keyType k "integer")
  let strs (k : String) : Except LineError (List String) := do match (← need k).strs? with
    | some rs => pure rs
    | none => throw (.keyType k "list of strings")
  match field "in", field "out" with
  | some _, _ => match ← str "in" with
    | "clock" => match field "machine" with
      | none => pure (.clock (← num "time") none)
      | some _ => pure (.clock (← num "time") (some (← str "machine", ← need "key")))
    | "request" => pure (.request (← num "time") (← str "id") (← str "name") (← need "caller") (← need "input"))
    | "answer" => match field "ok", field "error" with
      | some v, _ => pure (.answer (← num "time") (← str "to") (.ok v))
      | none, some v => pure (.answer (← num "time") (← str "to") (.error v))
      | none, none => throw (.missingKey "ok")
    | "event" => pure (.event (← num "time") (← str "name") (← need "value"))
    | t => throw (.unknownTag "in" t)
  | none, some _ => match ← str "out" with
    | "answer" => do
      let t ← num "time"
      let to ← str "to"
      match ← str "outcome" with
      | "accepted" => pure (.answered t to .accepted)
      | "answered" => pure (.answered t to (.answered (← need "output")))
      | "rejected" => pure (.answered t to (.rejected (← need "rejection")))
      | "invalid" => match ← str "cause" with
        | "callers" => pure (.answered t to .invalidCaller)
        | "rules" => pure (.answered t to (.invalid (← strs "rules")))
        | c => throw (.unknownTag "cause" c)
      | o => throw (.unknownTag "outcome" o)
    | "event" => pure (.applied (← num "time") (← need "value"))
    | "request" => pure (.sent (← num "time") (← str "id") (← str "external") (← str "name") (← need "input"))
    | t => throw (.unknownTag "out" t)
  | none, none => throw (.missingKey "in")

/-- The line a JSON value writes: an object with exactly the keys of one kind of line. -/
def Line.ofWire : Wire → Except LineError Line
  | .obj kvs => do
    let l ← Line.read kvs
    match kvs.find? fun kv => !l.toWire.keys.contains kv.1 with
    | some (k, _) => throw (.extraKey k)
    | none => pure l
  | _ => throw .notObject

theorem strs?_map (rs : List String) : Wire.strs? (.arr (rs.map .str)) = some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp_all [Wire.strs?, Wire.str?, List.mapM_cons]

/-- Every line written reads back as itself. -/
theorem Line.ofWire_toWire (l : Line) : Line.ofWire l.toWire = .ok l := by
  cases l with
  | answer t to r => cases r <;> simp [Line.toWire, Line.ofWire, Line.read, Wire.keys, List.lookup, bind, Except.bind, pure, Except.pure]
  | answered t to a => cases a <;> simp [Line.toWire, Line.ofWire, Line.read, Wire.keys, List.lookup, strs?_map, bind, Except.bind, pure, Except.pure]
  | clock t tm => rcases tm with _ | ⟨m, k⟩ <;> simp [Line.toWire, Line.ofWire, Line.read, Wire.keys, List.lookup, bind, Except.bind, pure, Except.pure]
  | _ => simp [Line.toWire, Line.ofWire, Line.read, Wire.keys, List.lookup, bind, Except.bind, pure, Except.pure]

/-! Text. A line of text is JSON, which `Wire.parse` reads with the primitives of Lean's JSON parser (strings,
numbers, white space) and Lean's JSON library prints. A number is integer digits, at most `maxDigits` of them, and an
object holds each key once: Lean's own parser keeps the last of a repeated key, so a line could carry a value no
reader of it sees. -/

open Lean (Json JsonNumber)

partial def Wire.toJson : Wire → Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (JsonNumber.fromInt n)
  | .str s => .str s
  | .arr ws => .arr (ws.map Wire.toJson).toArray
  | .obj kvs => Json.mkObj (kvs.map fun (k, w) => (k, w.toJson))

def Wire.text (w : Wire) : String := w.toJson.compress

section
open Std.Internal.Parsec Std.Internal.Parsec.String

/-- The most digits a number may have. Building a number costs time quadratic in its digits (100,000 digits took 2 s,
a million 4 minutes), so Python reads at most 4300 digits of an int from text by default (CVE-2020-10735); the
bound is Python's. -/
def maxDigits : Nat := 4300

/-- A number's digits as `Json.Parser.nat` reads them, a leading zero being the whole number, but at most
`maxDigits` of them. -/
partial def wireNat : Parser Nat := do
  if (← peek!) == '0' then skip; return 0
  Json.Parser.lookahead (fun c => '1' <= c && c <= '9') "1-9"
  go 0 0
where
  go (acc k : Nat) : Parser Nat := do
    let some c ← peek? | return acc
    if !('0' <= c && c <= '9') then return acc
    if k == maxDigits then fail s!"a number has more than {maxDigits} digits"
    skip
    go (10 * acc + (c.val - '0'.val).toNat) (k + 1)

mutual
partial def wireArray (acc : Array Wire) : Parser (Array Wire) := do
  let acc := acc.push (← wireAny)
  let c ← any
  if c == ']' then ws; return acc
  else if c == ',' then ws; wireArray acc
  else fail "unexpected character in array"

partial def wireObject (acc : Array (String × Wire)) : Parser (Array (String × Wire)) := do
  Json.Parser.lookahead (· == '"') "\""; skip
  let k ← Json.Parser.str; ws
  Json.Parser.lookahead (· == ':') ":"; skip; ws
  if acc.any (·.1 == k) then fail s!"the key {k} appears twice"
  let acc := acc.push (k, ← wireAny)
  let c ← any
  if c == '}' then ws; return acc
  else if c == ',' then ws; wireObject acc
  else fail "unexpected character in object"

partial def wireAny : Parser Wire := do
  let c ← peek!
  if c == '[' then
    skip; ws
    if (← peek!) == ']' then skip; ws; return .arr []
    return .arr (← wireArray #[]).toList
  else if c == '{' then
    skip; ws
    if (← peek!) == '}' then skip; ws; return .obj []
    return .obj (← wireObject #[]).toList
  else if c == '"' then
    skip
    let s ← Json.Parser.str
    ws
    return .str s
  else if c == 'f' then skipString "false"; ws; return .bool false
  else if c == 't' then skipString "true"; ws; return .bool true
  else if c == 'n' then skipString "null"; ws; return .null
  else if c == '-' || ('0' <= c && c <= '9') then
    let n := (← Json.Parser.numSign) * (← wireNat)
    -- Lean's parser multiplies an exponent out (`1e999999999` is a number of a billion digits), so a number is
    -- digits only.
    if !(← isEof) then
      let c ← peek!
      if c == '.' || c == 'e' || c == 'E' then fail "a number has a fraction or an exponent"
    ws
    return .num n
  else fail "unexpected input"
end

def Wire.parse (text : String) : Except String Wire :=
  Parser.run (do ws; let w ← wireAny; eof; return w) text

end

-- Lean's parser keeps the last of a repeated key; this one refuses the line.
#guard (Wire.parse "{\"a\":1,\"a\":2}").toOption.isNone
#guard Wire.parse "{\"time\":0, \"in\":\"clock\"}" == .ok (.obj [("time", .num 0), ("in", .str "clock")])
#guard (Wire.parse "1.5").toOption.isNone && (Wire.parse "2e1").toOption.isNone
#guard Wire.parse "[-12,0]" == .ok (.arr [.num (-12), .num 0]) && (Wire.parse "01").toOption.isNone
#guard Wire.parse ("-" ++ "".pushn '9' maxDigits) == .ok (.num (1 - 10 ^ maxDigits))
#guard (Wire.parse ("".pushn '9' (maxDigits + 1))).toOption.isNone

-- Every kind of line, printed as text and parsed, reads back as itself. Lean's printer orders an object's keys, so the
-- payload's keys are in that order here.
#guard
  let v : Wire := .obj [("0", .arr [.num (-3), .null, .bool true, .obj [("fresh", .str "a\"\n✓")]]), ("tag", .str "Some")]
  [Line.clock 0 none, .clock 10 (some ("timer", v)), .request 1 "1" "pair" (.obj [("tag", .str "User")]) v,
    .answer 2 "r" (.ok v), .answer 2 "r" (.error (.str "no")), .event 3 "peer.moved" v, .answered 4 "1" .accepted,
    .answered 4 "1" (.answered v), .answered 4 "1" (.rejected v), .answered 4 "1" .invalidCaller,
    .answered 4 "1" (.invalid ["a", "b"]), .applied 5 v, .sent 6 "r" "bank" "pay" v].all fun l =>
    (Wire.parse l.toWire.text).toOption.bind (Line.ofWire · |>.toOption) == some l

end Tazuna.Trace
