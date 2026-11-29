import Lean.Data.Json
import Tazuna.Trace.Wire

/-! The lines of a trace. Snapshots, the traces explore and search write, and verify's input share one format: a header line
`{"trace":1,"service":...}`, then one line per input (`"in"`) or output (`"out"`) of the service, each with the
service's time in ms. Inputs: a clock line, which moves time and fires the one timer it names, if any, by its
machine's name and its instance's key; a request to a command or query, with an `id`
the trace chooses; an answer to a request the service sent, naming it in `to`; an event the service subscribes to.
Outputs: the answer to a request, naming it in `to`; each event the service applied; each request the service sends,
with its wire `id`. Payloads are values on the wire (`Tazuna.Trace.Wire`); `Line.ofWire_toWire` reads back every line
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
  | event (time : Int) (source name : String) (value : Wire)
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
  | .event t s n v => .obj [("time", .num t), ("in", .str "event"), ("source", .str s), ("name", .str n), ("value", v)]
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

def Wire.num? : Wire → Option Int
  | .num n => some n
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
    | "event" => pure (.event (← num "time") (← str "source") (← str "name") (← need "value"))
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

/-! Text. A line of text is JSON, which Lean's JSON library reads and writes; numbers must be integers. -/

open Lean (Json JsonNumber)

partial def Wire.ofJson : Json → Option Wire
  | .null => some .null
  | .bool b => some (.bool b)
  | .num n =>
    let d := (10 : Int) ^ n.exponent
    if n.mantissa % d == 0 then some (.num (n.mantissa / d)) else none
  | .str s => some (.str s)
  | .arr xs => xs.toList.mapM Wire.ofJson |>.map .arr
  | .obj kvs =>
    let pairs : List (String × Json) := kvs.foldl (fun acc k v => acc ++ [(k, v)]) []
    (pairs.mapM fun (kv : String × Json) => (Wire.ofJson kv.2).map (kv.1, ·)).map Wire.obj

partial def Wire.toJson : Wire → Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (JsonNumber.fromInt n)
  | .str s => .str s
  | .arr ws => .arr (ws.map Wire.toJson).toArray
  | .obj kvs => Json.mkObj (kvs.map fun (k, w) => (k, w.toJson))

def Wire.text (w : Wire) : String := w.toJson.compress

def Wire.parse (text : String) : Except String Wire :=
  match Json.parse text with
  | .ok j => match Wire.ofJson j with
    | some w => .ok w
    | none => .error "a number is not an integer"
  | .error e => .error e

end Tazuna.Trace
