import Lean.Data.Json
import Tazuna.Trace.Wire
import Tazuna.Wire.Thm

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

/-- The line's keys and values, keys in ascending order. -/
def Line.kvs : Line → List (String × Wire)
  | .clock t none => [("in", .str "clock"), ("time", .num t)]
  | .clock t (some (m, k)) => [("in", .str "clock"), ("key", k), ("machine", .str m), ("time", .num t)]
  | .request t id n c i => [("caller", c), ("id", .str id), ("in", .str "request"), ("input", i), ("name", .str n),
      ("time", .num t)]
  | .answer t to (.ok v) => [("in", .str "answer"), ("ok", v), ("time", .num t), ("to", .str to)]
  | .answer t to (.error v) => [("error", v), ("in", .str "answer"), ("time", .num t), ("to", .str to)]
  | .event t n v => [("in", .str "event"), ("name", .str n), ("time", .num t), ("value", v)]
  | .answered t to .accepted => [("out", .str "answer"), ("outcome", .str "accepted"), ("time", .num t),
      ("to", .str to)]
  | .answered t to (.answered v) => [("out", .str "answer"), ("outcome", .str "answered"), ("output", v),
      ("time", .num t), ("to", .str to)]
  | .answered t to (.rejected v) => [("out", .str "answer"), ("outcome", .str "rejected"), ("rejection", v),
      ("time", .num t), ("to", .str to)]
  | .answered t to .invalidCaller => [("cause", .str "callers"), ("out", .str "answer"),
      ("outcome", .str "invalid"), ("time", .num t), ("to", .str to)]
  | .answered t to (.invalid rs) => [("cause", .str "rules"), ("out", .str "answer"),
      ("outcome", .str "invalid"), ("rules", .arr (rs.map .str)), ("time", .num t), ("to", .str to)]
  | .applied t v => [("out", .str "event"), ("time", .num t), ("value", v)]
  | .sent t id x n i => [("external", .str x), ("id", .str id), ("input", i), ("name", .str n),
      ("out", .str "request"), ("time", .num t)]

def Line.toWire (l : Line) : Wire := .obj l.kvs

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

namespace Line.Field

variable (kvs : List (String × Wire))

def need (k : String) : Except LineError Wire := match kvs.lookup k with
  | some w => .ok w
  | none => .error (.missingKey k)

def str (k : String) : Except LineError String := match kvs.lookup k with
  | some (.str s) => .ok s
  | some _ => .error (.keyType k "string")
  | none => .error (.missingKey k)

def num (k : String) : Except LineError Int := match kvs.lookup k with
  | some (.num n) => .ok n
  | some _ => .error (.keyType k "integer")
  | none => .error (.missingKey k)

def strs (k : String) : Except LineError (List String) := match kvs.lookup k with
  | some w => match w.strs? with
    | some rs => .ok rs
    | none => .error (.keyType k "list of strings")
  | none => .error (.missingKey k)

variable {kvs}

theorem need_iff {k : String} {w : Wire} : need kvs k = .ok w ↔ kvs.lookup k = some w := by
  cases hk : kvs.lookup k <;> simp [need, hk]

theorem str_iff {k s : String} : str kvs k = .ok s ↔ kvs.lookup k = some (.str s) := by
  cases hk : kvs.lookup k with
  | none => simp [str, hk]
  | some w => cases w <;> simp [str, hk]

theorem num_iff {k : String} {n : Int} : num kvs k = .ok n ↔ kvs.lookup k = some (.num n) := by
  cases hk : kvs.lookup k with
  | none => simp [num, hk]
  | some w => cases w <;> simp [num, hk]

theorem map_str_inj : {a b : List String} → a.map Wire.str = b.map Wire.str → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq, Wire.str.injEq] at h
    rw [h.1, map_str_inj h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem strs?_map (rs : List String) : Wire.strs? (.arr (rs.map .str)) = some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp_all [Wire.strs?, Wire.str?, List.mapM_cons]

theorem strs?_eq : {w : Wire} → {rs : List String} → w.strs? = some rs → w = .arr (rs.map .str)
  | .arr ws, rs, h => by
    simp only [Wire.strs?] at h
    induction ws generalizing rs with
    | nil => simp at h; subst h; rfl
    | cons w ws ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨r, hr, rs', hrs, rfl⟩ := h
      cases w <;> simp [Wire.str?] at hr
      subst hr
      have := ih (rs := rs') hrs
      simp only [Wire.arr.injEq] at this
      simp [this]
  | .null, _, h | .bool _, _, h | .num _, _, h | .str _, _, h | .obj _, _, h => by simp [Wire.strs?] at h

theorem strs_iff {k : String} {rs : List String} : strs kvs k = .ok rs ↔ kvs.lookup k = some (.arr (rs.map .str)) := by
  unfold strs
  split
  · rename_i w hw
    rw [hw]
    split
    · rename_i rs' hs
      simp only [Except.ok.injEq, Option.some.injEq]
      rw [strs?_eq hs]
      constructor
      · rintro rfl; rfl
      · intro e; simp only [Wire.arr.injEq] at e
        exact map_str_inj e
    · rename_i hs
      simp only [reduceCtorEq, Option.some.injEq, false_iff]
      rintro rfl; rw [strs?_map] at hs; cases hs
  · rename_i hn; simp [hn]

end Line.Field

open Line.Field in
def Line.read (kvs : List (String × Wire)) : Except LineError Line := do
  match kvs.lookup "in", kvs.lookup "out" with
  | some _, _ => match ← str kvs "in" with
    | "clock" => match kvs.lookup "machine" with
      | none => pure (.clock (← num kvs "time") none)
      | some _ => pure (.clock (← num kvs "time") (some (← str kvs "machine", ← need kvs "key")))
    | "request" => pure (.request (← num kvs "time") (← str kvs "id") (← str kvs "name") (← need kvs "caller")
        (← need kvs "input"))
    | "answer" => match kvs.lookup "ok", kvs.lookup "error" with
      | some v, _ => pure (.answer (← num kvs "time") (← str kvs "to") (.ok v))
      | none, some v => pure (.answer (← num kvs "time") (← str kvs "to") (.error v))
      | none, none => throw (.missingKey "ok")
    | "event" => pure (.event (← num kvs "time") (← str kvs "name") (← need kvs "value"))
    | t => throw (.unknownTag "in" t)
  | none, some _ => match ← str kvs "out" with
    | "answer" => do
      let t ← num kvs "time"
      let to ← str kvs "to"
      match ← str kvs "outcome" with
      | "accepted" => pure (.answered t to .accepted)
      | "answered" => pure (.answered t to (.answered (← need kvs "output")))
      | "rejected" => pure (.answered t to (.rejected (← need kvs "rejection")))
      | "invalid" => match ← str kvs "cause" with
        | "callers" => pure (.answered t to .invalidCaller)
        | "rules" => pure (.answered t to (.invalid (← strs kvs "rules")))
        | c => throw (.unknownTag "cause" c)
      | o => throw (.unknownTag "outcome" o)
    | "event" => pure (.applied (← num kvs "time") (← need kvs "value"))
    | "request" => pure (.sent (← num kvs "time") (← str kvs "id") (← str kvs "external") (← str kvs "name")
        (← need kvs "input"))
    | t => throw (.unknownTag "out" t)
  | none, none => throw (.missingKey "in")

def Line.ofWire : Wire → Except LineError Line
  | .obj kvs => do
    let l ← Line.read kvs
    match kvs.find? fun kv => !l.toWire.keys.contains kv.1 with
    | some (k, _) => throw (.extraKey k)
    | none => pure l
  | _ => throw .notObject

-- Each case unfolds the reader's helpers it meets; the others go unused in that case.
set_option linter.unusedSimpArgs false in
theorem Line.ofWire_toWire (l : Line) : Line.ofWire l.toWire = .ok l := by
  simp only [Line.toWire]
  cases l with
  | answer t to r => cases r <;> simp [Line.kvs, Line.toWire, Line.ofWire, Line.read, Line.Field.need, Line.Field.str, Line.Field.num, Line.Field.strs, Wire.keys, List.lookup, bind, Except.bind, pure, Except.pure]
  | answered t to a => cases a <;> simp [Line.kvs, Line.toWire, Line.ofWire, Line.read, Line.Field.need, Line.Field.str, Line.Field.num, Line.Field.strs, Wire.keys, List.lookup, Line.Field.strs?_map, bind, Except.bind, pure, Except.pure]
  | clock t tm => rcases tm with _ | ⟨m, k⟩ <;> simp [Line.kvs, Line.toWire, Line.ofWire, Line.read, Line.Field.need, Line.Field.str, Line.Field.num, Line.Field.strs, Wire.keys, List.lookup, bind, Except.bind, pure, Except.pure]
  | _ => simp [Line.kvs, Line.toWire, Line.ofWire, Line.read, Line.Field.need, Line.Field.str, Line.Field.num, Line.Field.strs, Wire.keys, List.lookup, bind, Except.bind, pure, Except.pure]

/-- The values a line carries as given: its keys order the line itself, not these. -/
def Line.payloads : Line → List Wire
  | .clock _ none => []
  | .clock _ (some (_, k)) => [k]
  | .request _ _ _ c i => [c, i]
  | .answer _ _ (.ok v) | .answer _ _ (.error v) | .event _ _ v | .applied _ v => [v]
  | .answered _ _ (.answered v) | .answered _ _ (.rejected v) => [v]
  | .answered _ _ .accepted | .answered _ _ .invalidCaller | .answered _ _ (.invalid _) => []
  | .sent _ _ _ _ i => [i]

theorem Line.keysAscend (l : Line) : KeysAscend l.kvs := by
  cases l with
  | clock t tm => rcases tm with _ | ⟨m, k⟩ <;> simp [Line.kvs, KeysAscend]
  | answer t to r => cases r <;> simp [Line.kvs, KeysAscend]
  | answered t to a => cases a <;> simp [Line.kvs, KeysAscend]
  | _ => simp [Line.kvs, KeysAscend]

theorem canonicalAll_strs (rs : List String) : Wire.CanonicalAll (rs.map .str) :=
  (canonicalAll_iff _).2 fun w hw => by obtain ⟨r, -, rfl⟩ := List.mem_map.1 hw; trivial

theorem Line.toWire_canonical (l : Line) (h : ∀ w ∈ l.payloads, w.Canonical) : l.toWire.Canonical := by
  refine ⟨l.keysAscend, (canonicalKvs_iff _).2 fun kv hkv => ?_⟩
  cases l with
  | clock t tm =>
    rcases tm with _ | ⟨m, k⟩ <;> simp only [Line.kvs, List.mem_cons, List.mem_nil_iff, or_false] at hkv <;>
      rcases hkv with rfl | rfl | rfl | rfl <;> first | trivial | exact h _ (by simp [Line.payloads])
  | answer t to r =>
    cases r <;> simp only [Line.kvs, List.mem_cons, List.mem_nil_iff, or_false] at hkv <;>
      rcases hkv with rfl | rfl | rfl | rfl <;> first | trivial | exact h _ (by simp [Line.payloads])
  | answered t to a =>
    cases a <;> simp only [Line.kvs, List.mem_cons, List.mem_nil_iff, or_false] at hkv <;>
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | trivial | exact canonicalAll_strs _ | exact h _ (by simp [Line.payloads])
  | _ =>
    simp only [Line.kvs, List.mem_cons, List.mem_nil_iff, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> first | trivial | exact h _ (by simp [Line.payloads])

/-- A line written with canonical payloads reads back from its text as itself. -/
theorem Line.parse_print (l : Line) (h : ∀ w ∈ l.payloads, w.Canonical) :
    Wire.parse l.toWire.print = .ok l.toWire ∧ Line.ofWire l.toWire = .ok l :=
  ⟨Wire.parse_print _ (l.toWire_canonical h), l.ofWire_toWire⟩

/-- Each key and value of the line `read` returns is the object's. -/
theorem Line.read_lookup {kvs : List (String × Wire)} {l : Line} (h : Line.read kvs = .ok l) :
    ∀ k v, (k, v) ∈ l.kvs → kvs.lookup k = some v := by
  unfold Line.read at h
  repeat' (first | split at h | simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw, Except.ok.injEq, reduceCtorEq] at h)
  all_goals (try subst h)
  all_goals (intro k v hkv; simp only [Line.kvs, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hkv)
  all_goals (repeat' (first | (rcases hkv with ⟨rfl, rfl⟩ | hkv) | (obtain ⟨rfl, rfl⟩ := hkv)))
  all_goals (simp only [Line.Field.str_iff, Line.Field.num_iff, Line.Field.need_iff, Line.Field.strs_iff] at *)
  all_goals simp_all

theorem KeysAscend.nodup {kvs : List (String × Wire)} (h : KeysAscend kvs) : (kvs.map Prod.fst).Nodup :=
  List.pairwise_map.2 (h.imp fun hab e => by rw [e] at hab; exact String.lt_irrefl _ hab)

/-- Two objects whose keys ascend and that hold the same entries are the same list. -/
theorem eq_of_mem_iff : {a b : List (String × Wire)} → KeysAscend a → KeysAscend b → (∀ p, p ∈ a ↔ p ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 (List.mem_cons_self ..)) (by simp)
  | x :: _, [], _, _, h => absurd ((h x).1 (List.mem_cons_self ..)) (by simp)
  | x :: xs, y :: ys, ha, hb, h => by
    have ha' := List.pairwise_cons.1 ha
    have hb' := List.pairwise_cons.1 hb
    have hxy : x = y := by
      rcases List.mem_cons.1 ((h x).1 (List.mem_cons_self ..)) with e | hx
      · exact e
      rcases List.mem_cons.1 ((h y).2 (List.mem_cons_self ..)) with e | hy
      · exact e.symm
      exact absurd (hb'.1 x hx) (String.lt_asymm (ha'.1 y hy))
    subst hxy
    have hrest : ∀ p, p ∈ xs ↔ p ∈ ys := fun p => by
      constructor
      · intro hp
        rcases List.mem_cons.1 ((h p).1 (List.mem_cons_of_mem _ hp)) with rfl | hq
        · exact absurd (ha'.1 _ hp) (String.lt_irrefl _)
        · exact hq
      · intro hp
        rcases List.mem_cons.1 ((h p).2 (List.mem_cons_of_mem _ hp)) with rfl | hq
        · exact absurd (hb'.1 _ hp) (String.lt_irrefl _)
        · exact hq
    rw [eq_of_mem_iff ha'.2 hb'.2 hrest]

/-- A canonical value is the only one that reads as its line: `ofWire` reads no other text as the same line. -/
theorem Line.ofWire_unique {w : Wire} {l : Line} (hc : w.Canonical) (h : Line.ofWire w = .ok l) : l.toWire = w := by
  cases w with
  | obj kvs =>
    simp only [Line.ofWire, bind, Except.bind] at h
    split at h
    · cases h
    rename_i l' hl
    split at h
    · cases h
    rename_i hfind
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hnd := KeysAscend.nodup hc.1
    have hlook := Line.read_lookup hl
    have hkeys : ∀ kv ∈ kvs, kv.1 ∈ l'.toWire.keys := fun kv hkv => by
      have := List.find?_eq_none.1 hfind kv hkv
      simpa using this
    show Wire.obj l'.kvs = .obj kvs
    congr 1
    refine eq_of_mem_iff l'.keysAscend hc.1 fun ⟨k, v⟩ => ⟨fun hm => (lookup_iff_mem hnd k v).1 (hlook k v hm), fun hm => ?_⟩
    have hk := hkeys (k, v) hm
    simp only [Line.toWire, Wire.keys, List.mem_map] at hk
    obtain ⟨⟨k', v'⟩, hm', rfl⟩ := hk
    have e1 := hlook k' v' hm'
    have e2 := (lookup_iff_mem hnd k' v).2 hm
    rw [e1] at e2; cases e2; exact hm'
  | _ => simp [Line.ofWire] at h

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
