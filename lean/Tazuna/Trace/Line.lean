import Lean.Data.Json
import Tazuna.Trace.Wire

namespace Tazuna.Trace

inductive Answer where
  | accepted
  | answered (output : Wire)
  | rejected (rejection : Wire)
  | invalidCaller
  | invalid (rules : List String)
deriving Inhabited, DecidableEq

inductive Line where
  | clock (time : Int) (timer : Option (String × Wire))
  | request (time : Int) (id name : String) (caller input : Wire)
  | answer (time : Int) (to : String) (result : Except Wire Wire)
  | event (time : Int) (name : String) (value : Wire)
  | answered (time : Int) (to : String) (answer : Answer)
  | applied (time : Int) (value : Wire)
  | sent (time : Int) (id external name : String) (input : Wire)
deriving Inhabited, DecidableEq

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

inductive LineError where
  | notObject
  | missingKey (key : String)
  | keyType (key type : String)
  | unknownTag (key value : String)
  | extraKey (key : String)
deriving DecidableEq

def Wire.keys : Wire → List String
  | .obj kvs => kvs.map (·.1)
  | _ => []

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

theorem Line.ofWire_toWire (l : Line) : Line.ofWire l.toWire = .ok l := by
  cases l with
  | answer t to r => cases r <;> simp [Line.toWire, Line.ofWire, Line.read, Wire.keys, List.lookup, bind, Except.bind, pure, Except.pure]
  | answered t to a => cases a <;> simp [Line.toWire, Line.ofWire, Line.read, Wire.keys, List.lookup, strs?_map, bind, Except.bind, pure, Except.pure]
  | clock t tm => rcases tm with _ | ⟨m, k⟩ <;> simp [Line.toWire, Line.ofWire, Line.read, Wire.keys, List.lookup, bind, Except.bind, pure, Except.pure]
  | _ => simp [Line.toWire, Line.ofWire, Line.read, Wire.keys, List.lookup, bind, Except.bind, pure, Except.pure]

open Lean (Json JsonNumber)

mutual
def Wire.toJson : Wire → Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (JsonNumber.fromInt n)
  | .str s => .str s
  | .arr ws => .arr (Wire.toJsons ws).toArray
  | .obj kvs => Json.mkObj (Wire.toJsonKvs kvs)
def Wire.toJsons : List Wire → List Json
  | [] => []
  | w :: ws => w.toJson :: Wire.toJsons ws
def Wire.toJsonKvs : List (String × Wire) → List (String × Json)
  | [] => []
  | (k, w) :: kvs => (k, w.toJson) :: Wire.toJsonKvs kvs
end

-- Lean's printer orders an object's keys, so the
-- payload's keys are in that order here.
#guard
  let v : Wire := .obj [("0", .arr [.num (-3), .null, .bool true, .obj [("fresh", .str "a\"\n✓")]]), ("tag", .str "Some")]
  [Line.clock 0 none, .clock 10 (some ("timer", v)), .request 1 "1" "pair" (.obj [("tag", .str "User")]) v,
    .answer 2 "r" (.ok v), .answer 2 "r" (.error (.str "no")), .event 3 "peer.moved" v, .answered 4 "1" .accepted,
    .answered 4 "1" (.answered v), .answered 4 "1" (.rejected v), .answered 4 "1" .invalidCaller,
    .answered 4 "1" (.invalid ["a", "b"]), .applied 5 v, .sent 6 "r" "bank" "pay" v].all fun l =>
    (Wire.parse l.toWire.print).toOption.bind (Line.ofWire · |>.toOption) == some l

end Tazuna.Trace
