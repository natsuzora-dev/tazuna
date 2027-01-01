import Tazuna.Check
import Lean.Data.Json.Parser

/-! Runs functions of Gleam as the engine understands them, for the comparison with Erlang. The programs are those that
`gleam/dev/meaning.gleam` writes, a line for each.

    engine-check gleam <programs.jsonl> values
        what each public function of a program's root module gives, in the form that Erlang's `runs:main` writes, or
        what each part of its spec gives where it has one, and the functions with a meaning of their own that no
        program uses
    engine-check gleam <programs.jsonl> unlike=<file>
        for each program, those of its functions that give something else than the file says -/

namespace EngineCheck.Gleam

open Tazuna Tazuna.Check Tazuna.Syntax Tazuna.Core

/-- The atom that Gleam makes of a constructor's name. -/
def atomOf (name : String) : String :=
  String.ofList (name.toList.zipIdx.flatMap fun (c, i) => if c.isUpper && i != 0 then ['_', c.toLower] else [c.toLower])

def textOf (s : String) : String :=
  let char (c : Char) : String :=
    if 32 ≤ c.toNat && c.toNat < 127 && c != '"' && c != '\\' then c.toString
    else s!"\\u\{{String.ofList (Nat.toDigits 16 c.toNat)}}"
  s!"\"{String.join (s.toList.map char)}\""

def sorted (xs : List String) : String := ", ".intercalate (xs.mergeSort fun a b => !(b < a))

mutual

/-- The term that Erlang has for a value. What has no order is in the order of its text. -/
def termOf : Ty → Val → String
  | .atom .id, .id (.made step label) => s!"id({step}, {textOf label.1})"
  | .atom .bool, .b x => toString x
  | .atom .str, .s s => textOf s.1
  | .atom _, .n n => toString n
  | .data _ cs, .con k xs => ofCtor cs k xs
  | .list a, .lst xs => s!"[{", ".intercalate (xs.map (termOf a))}]"
  | .bag a, .bag xs => s!"bag({sorted (xs.map (termOf a))})"
  | .table k v, .tbl es => s!"table({sorted (es.map fun e => s!"{termOf k e.1}: {termOf v e.2}")})"
  | _, _ => "?"

def ofCtor : Ctors → Nat → List Val → String
  | .nil, _, _ => "?"
  | .cons n .nil _, 0, _ => atomOf n
  | .cons n fs _, 0, xs => s!"\{{", ".intercalate ((if n.startsWith "#" then [] else [atomOf n]) ++ ofFields fs xs)}}"
  | .cons _ _ r, k + 1, xs => ofCtor r k xs

def ofFields : Fields → List Val → List String
  | .cons _ t r, x :: xs => termOf t x :: ofFields r xs
  | _, _ => []

end

/-- The moments at which a function that takes a step is run, as `runs:main` has them. -/
def moments : List Int := [-86400001, 0, 1700000000123]

def publicOf (p : Program) : List Name :=
  let defs := (p.modules.find? (·.name == p.root)).elim [] (·.defs)
  (((defs.filter (·.isPublic)).map (·.name)).mergeSort fun a b => !(b < a)).map (⟨p.root, ·⟩)

/-- What a function or a part gives: its name, what it was given, and that. -/
structure Said where
  name : String
  given : String := ""
  gives : String

def Said.line (s : Said) : String := s!"{s.name}{s.given}: {s.gives}"

/-! ## The parts of a spec

Each function in it is run on all that the functions `tried_..` beside it give, as `runs:parts` does. -/

/-- A value with the text that names it. -/
abbrev Given := String × Val

/-- What is given to the functions of a spec. Of a past there are a few, each with what is in it. -/
structure Tried where
  (who what data event message : List Given)

def timed (xs : List Given) : Val := .bag (xs.zipIdx.map fun (x, i) => .con 0 [x.2, .n ((i + 1) * 1000)])

section

variable (t : Tried) (ts : Topics)

/-- What is on each topic, by what is said of it. -/
def sent : List Given :=
  let on (has : Topic → Bool) : Val := .con 0 (ts.map fun x => if has x then timed t.message else .bag [])
  ("nothing", on fun _ => false) :: ("all", on fun _ => true) :: ts.map fun x => (x.name, on (·.name == x.name))

def ownPasts : List Given :=
  let none_ : Val := .con 0 (ts.map fun _ => .bag [])
  let all := ((sent t ts).lookup "all").elim none_ id
  (sent t ts).map (fun (n, p) => (s!"sent {n}", .con 0 [p, none_, .bag []])) ++
    (sent t ts).map (fun (n, p) => (s!"heard {n}", .con 0 [none_, p, .bag []])) ++
    t.event.map (fun e => (s!"event {e.1}", .con 0 [none_, none_, timed [e]])) ++
    [("all", .con 0 [all, all, timed t.event])]

end

def instants : List Given := [0, 2000].map fun n => (toString n, .n n)
def steps : List Given := [0, 2000].map fun n => (s!"\{step, {n}, 3}", .con 0 [.n n, .n 3])

/-- Two values in a record. -/
def both (name : String) (xs ys : List Given) : List Given :=
  xs.flatMap fun x => ys.map fun y => (s!"\{{name}, {x.1}, {y.1}}", .con 0 [x.2, y.2])

/-- Each way to give a term what it takes, with what it gives then. -/
def ran (name : String) {ctx : List Ty} {t : Ty} (e : Term ctx t) (takes : List (List Given)) : List Said :=
  (ways ctx takes).map fun (given, env) => ⟨name, s!"({", ".intercalate given})", termOf t (run e env)⟩
where
  ways : (ctx : List Ty) → List (List Given) → List (List String × Env Run ctx)
    | [], [] => [([], ())]
    | _ :: ctx, xs :: rest => xs.flatMap fun x => (ways ctx rest).map fun (given, env) => (x.1 :: given, (x.2, env))
    | _, _ => []

def rules {ctx : List Ty} (name : String) (rs : List (Rule ctx)) (takes : List (List Given)) : List Said :=
  rs.flatMap fun r => ran s!"{name}.{r.name}" r.holds takes

def delay : Delay → String
  | .atMost ms => s!"\{at_most, {ms}}"
  | .noLimit => "no_limit"

section

variable (t : Tried) {ts : Topics}

def promises (party : String) (o : Sends ts) : List Said :=
  rules s!"{party}.{(ts.get o.topic).name}.promises" o.promises [t.message, instants, sent t ts]

def deadlines (party : String) (ds : List (Deadline ts)) : List Said := ds.flatMap fun d =>
  let name := s!"{party}.deadlines.{d.name}"
  ⟨s!"{name}.after", "", textOf (ts.get d.after).name⟩ ::
    ran s!"{name}.by" d.due [t.message, instants] ++ ran s!"{name}.done" d.done [t.message, sent t ts]

def service (s : Service ts) : List Said :=
  let asks := both "ask" t.who t.what
  let input (n : String) := s!"{s.name}.{n}"
  ⟨s!"{s.name}.start", "", termOf s.data (run s.start ())⟩ ::
  ran s!"{s.name}.apply" s.apply [t.data, t.event] ++
  s.commands.flatMap (fun c =>
    ran s!"{input c.name}.allows" c.allows [asks] ++ rules s!"{input c.name}.requires" c.requires [t.what] ++
    ran s!"{input c.name}.events" (c.events.term Answer.term) [t.data, asks, steps] ++
    rules s!"{input c.name}.ensures" c.ensures [both "change" t.data t.data, asks, steps]) ++
  s.queries.flatMap (fun q =>
    ran s!"{input q.name}.allows" q.allows [asks] ++ rules s!"{input q.name}.requires" q.requires [t.what] ++
    ran s!"{input q.name}.result" q.result [t.data, asks, instants]) ++
  s.hears.flatMap (fun h =>
    [⟨s!"{input h.name}.from", "", textOf (ts.get h.topic).name⟩, ⟨s!"{input h.name}.late_by", "", delay h.lateBy⟩] ++
    ran s!"{input h.name}.events" (h.events.term Term.listOf) [t.data, t.message, steps]) ++
  s.timers.flatMap (fun m =>
    let rows : List (Given × Given) := t.data.flatMap fun d => match run (ctx := [s.data]) m.rows (d.2, ()) with
      | .tbl rows => rows.map fun (k, v) => ((termOf m.key k, k), (termOf m.value v, v))
      | _ => []
    ⟨s!"{input m.name}.late_by", "", delay m.lateBy⟩ ::
    ran s!"{input m.name}.rows" m.rows [t.data] ++ ran s!"{input m.name}.due" m.due [rows.map (·.2)] ++
    ran s!"{input m.name}.events" (m.events.term Term.listOf) [t.data, rows.flatMap fun (k, v) => both "row" [k] [v], steps]) ++
  s.outputs.flatMap (fun o =>
    ran s!"{s.name}.{(ts.get o.topic).name}.messages" o.messages [t.event] ++ promises t s.name o.toSends) ++
  rules s!"{s.name}.always" s.always [t.data, ownPasts t ts] ++
  deadlines t s.name s.deadlines ++
  s.ownDeadlines.flatMap fun d =>
    let name := s!"{s.name}.own_deadlines.{d.name}"
    let told := if d.after.isSome then t.message else t.event
    ⟨s!"{name}.after", "", d.after.elim "own_events" fun x => textOf (ts.get x).name⟩ ::
      ran s!"{name}.by" d.due [told, instants] ++ ran s!"{name}.done" d.done [told, ownPasts t ts]

def external (x : External ts) : List Said :=
  ⟨s!"{x.name}.receives", "", s!"[{", ".intercalate (x.receives.map fun r => textOf (ts.get r).name)}]"⟩ ::
    x.sends.flatMap (promises t x.name) ++ deadlines t x.name x.deadlines

/-- The data at the place of a limit, with how much may be there. -/
def limit (name : String) (s : Service ts) (l : Limit) : List Said := t.data.map fun d =>
  let rec at_ : List Nat → Ty → Val → String
    | k :: ks, .data _ (.cons _ fs .nil), .con _ xs => match fs.tys[k]?, xs[k]? with
      | some t, some x => at_ ks t x
      | _, _ => "?"
    | _, t, x => termOf t x
  ⟨s!"{name}.limits", s!"({d.1})", s!"\{{at_ l.place s.data d.2}, {l.atMost}}"⟩

def model (spec : Spec) (m : Model) : List Said :=
  let is (what gives : String) : Said := ⟨s!"{m.name}.{what}", "", gives⟩
  [is "at_most" (toString m.atMost), is "ints" (termOf (.list .int) (.lst (m.ints.map .n))),
    is "strings" (termOf (.list .str) (.lst (m.strings.map .s))), is "dates" (termOf (.list .date) (.lst (m.dates.map .n))),
    is "outside_ids" (toString m.outsideIds)] ++
  m.except.flatMap fun l => (spec.services.filter (·.name == l.service)).flatMap fun s => limit t m.name s l

end

/-- What `tried_..` gives in the root module, at the first step. -/
def triedOf (p : Program) : Except (Array Finding) Tried := do
  let of (what : String) : Except (Array Finding) (List Given) := do
    match ← termsOf p [⟨p.root, s!"tried_{what}"⟩] with
    | [(_, ⟨[.step], .list t, e⟩)] => match run e (.con 0 [.n 0, .n 3], ()) with
      | .lst xs => return xs.map fun x => (termOf t x, x)
      | _ => throw #[]
    | _ => throw #[⟨.bug, none, s!"tried_{what} gives no list"⟩]
  return { who := ← of "who", what := ← of "what", data := ← of "data", event := ← of "event", message := ← of "message" }

def parts (p : Program) : Except (Array Finding) (List Said) := do
  let c ← check p
  let t ← triedOf p
  let all := c.spec.services.flatMap (service t) ++ c.spec.externals.flatMap (external t) ++ c.models.flatMap (model t c.spec)
  let lines := all.map fun s => { s with name := s!"{p.root}.{s.name}" }
  -- as `lists:usort` has them
  return (lines.mergeSort fun a b => !(b.line < a.line)).eraseDupsBy fun a b => a.line == b.line

/-- What each gives, by its name and the moment it is run at. -/
def values (p : Program) : Except (Array Finding) (List Said) := do
  if (publicOf p).any (·.name == "spec") then return ← parts p
  (← termsOf p (publicOf p)).flatMapM fun (n, ⟨ctx, t, e⟩) => do
    let name := s!"{n.module}.{n.name}"
    if h : ctx = [] then return [⟨name, "", termOf t (run e (h ▸ ()))⟩]
    else if h : ctx = [.step] then
      return moments.map fun at_ =>
        let step : Env Run [.step] := (.con 0 [.n at_, .n 3], ())
        ⟨name, s!" at {at_}", termOf t (run e (h ▸ step))⟩
    else throw #[⟨.bug, none, s!"{name} takes something else than a step"⟩]

def programs (path : String) : IO (List Program) := do
  ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty) |>.mapM fun line =>
    IO.ofExcept ((Lean.Json.parse line).bind Program.ofJson)

def tellAll (p : Program) (fs : Array Finding) : IO Unit := do
  IO.println s!"{p.root}: {fs.size} findings"
  for f in fs do IO.println s!"  {f.show p}"

def main (args : List String) : IO UInt32 := do
  let usage := do IO.eprintln "engine-check gleam <programs.jsonl> values | unlike=<file>"; return 2
  let [path, what] := args | usage
  if what != "values" && !what.startsWith "unlike=" then return ← usage
  let ps ← programs path
  if what == "values" then
    for p in ps do
      match values p with
      | .ok vs => for v in vs do IO.println v.line
      | .error fs => tellAll p fs
    let used := ps.flatMap fun p => usedBy p (publicOf p)
    for (n, _) in builtins.toList do
      if n.module != "tazuna" && !used.contains n then IO.println s!"{n.module}.{n.name} is never used"
  else
    let right := (← IO.FS.readFile (what.drop "unlike=".length).toString).splitOn "\n"
    for p in ps do
      match values p with
      | .ok vs =>
        let other := vs.filterMap fun v => if right.contains v.line then none else some v.name
        IO.println (" ".intercalate other.eraseDups)
      | .error fs => tellAll p fs
  return 0

end EngineCheck.Gleam
