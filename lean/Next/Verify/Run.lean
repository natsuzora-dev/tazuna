import Next.Say.Step
import Next.Verify.Match
import Next.Verify.Judge

/-! A trace, line after line. Each `in` line is given to the spec as `meansOf` says, the `out` lines are
held against what the spec does, and the judged rules are asked. Where several ways to name the new ids
fit and leave different data, all of them go on: the trace passes where one of them does. -/

namespace Tazuna.Verify

open Tazuna.Core Tazuna.Trace Tazuna.Meaning Tazuna.Change Tazuna.Say

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

/-- What had to happen by an instant and did not, and the rule that says so. -/
structure TooLate where
  rule : Parts
  late : Late

/-- What only the spec shows. -/
inductive Differs where
  /-- What had to come out and did not, and what came out and had not to. -/
  | outs (onlyInSpec onlyInTrace : List OutLine)
  /-- The timer has no such row, or the row is due only then. -/
  | timerNotDue (due : Option Int)
  /-- The clock went past the last instant at which these had to happen. -/
  | late (what : List TooLate)
  /-- The spec cannot take this line now. -/
  | notPossible

/-- An `in` line, and the time before it. -/
structure At where
  line : Nat
  now : Int
  input : InLine

def At.of (now : Int) (i : Item) : At := ⟨i.line, now, i.what⟩

inductive Stop where
  | bad (line : Nat) (why : Bad)
  | differs (at_ : At) (why : Differs)
  | broken (at_ : At) (rules : List Target) (late : List TooLate)
  /-- The search for names gave up before this line. -/
  | undecided (line : Nat)

/-- One way to understand the trace so far. -/
structure Way (s : Service ts) (others : List (Party ts)) where
  names : Names
  seen : Seen ts := {}
  view : View ts
  kept : Kept view
  holds : Holds s others view

/-! ## The `out` lines -/

/-- As the trace writes ids. One that the trace has not named is written as `{"new": label}`. -/
def Names.show (n : Names) (r : Reader) : Ident → Json
  | .made step label =>
      if step < 0 then match r.unknown[(-step - 1).toNat]? with
        | some name => .obj [("made", .str name)]
        | none => .null
      else match n.names[(step, label)]? with
        | some name => .obj [("made", .str name)]
        | none => .obj [("new", .str label.1)]
  | .outside n => .str (textOf n.toNat)

/-- The lines that say this. -/
def Expected.lines {event : Ty} (e : Expected ts event) (ident : Ident → Json) : List OutLine :=
  (match e.reply with
    | none => []
    | some (to, w) => [.response to (match w with
        | .accepted => .accepted
        | .resolved t v => .resolved (writeVal ident t v)
        | .rejected t v => .rejected (writeVal ident t v)
        | .badCaller => .badCaller
        | .badPayload rules => .badPayload rules)]) ++
  e.events.map (fun v => .event (writeVal ident event v)) ++
  e.messages.map fun (t, v) => .message (ts.get t).name (writeVal ident (ts.message t) v)

/-- An out line read and written again, so that two that say the same have one text. -/
def normal (r : Reader) (ident : Ident → Json) (event : Ty) (want : Option Want) (o : OutLine) :
    Except Bad OutLine :=
  let again (what : String) (t : Ty) (j : Json) : Except Bad Json := (readAt r.made what t j).map (writeVal ident t)
  match o, want with
  | .event j, _ => (again "an event" event j).map .event
  | .message topic j, _ => (named "topic of this spec" topic (place? Topic.name ts topic)).bind fun t =>
      (again s!"a message on `{topic}`" (ts.message t) j).map (.message topic)
  | .response to (.resolved j), some (.resolved t _) => (again "the result" t j).map fun j => .response to (.resolved j)
  | .response to (.rejected j), some (.rejected t _) => (again "the rejection" t j).map fun j => .response to (.rejected j)
  | o, _ => .ok o

/-- Why the lines do not fit. New ids are alike here, so that a pair which differs only in them is not told,
unless nothing else differs. -/
def whyNot {event : Ty} (n : Names) (at_ : At) (e : Expected ts event) (outs : List (Nat × OutLine)) : Stop :=
  let r := Reader.of n (outs.map fun o => (Line.out o.2).write)
  let blank : Ident → Json
    | .made step label => match n.names[(step, label)]? with
        | some name => .obj [("made", .str name)]
        | none => .obj [("new", .null)]
    | i => n.show r i
  let read (ident : Ident → Json) := mapOk (fun (o : Nat × OutLine) =>
    ((normal (ts := ts) r ident event (e.reply.map (·.2)) o.2).mapError fun b => (o.1, b)).map fun x => (o.1, x)) outs
  match read (n.show r), read blank with
  | .error (l, b), _ | _, .error (l, b) => .bad l b
  | .ok came, .ok blanks =>
    let text (o : OutLine) := (Line.out o).write.text
    -- Each line with its text, the new ids blanked.
    let a := (e.lines (n.show r)).zip ((e.lines blank).map text)
    let b := (came.map (·.2)).zip (blanks.map fun (x : Nat × OutLine) => text x.2)
    let less (a b : List (OutLine × String)) : List OutLine :=
      (a.foldl (fun (kept, b) x =>
        let i := b.idxOf x.2
        if i < b.length then (kept, b.eraseIdx i) else (x.1 :: kept, b))
        (([], b.map (·.2)) : List OutLine × List String)).1.reverse
    match less a b, less b a with
    | [], [] => .differs at_ (.outs (a.map (·.1)) (b.map (·.1)))
    | missing, extra => .differs at_ (.outs missing extra)

/-- The ways to name the new ids of a step with which the `out` lines are what the spec does. -/
def fits (n : Names) (now : Int) (i : Item) (e : Expected ts s.event) (data : Unit → Val) : Except Stop (List n.More × Bool) :=
  let outs := i.outs.map (·.2)
  let events := eventsOf outs
  let whys := match replies outs, e.reply with
    | [(_, .rejected j)], some (_, .rejected t v) => some (t, v, j)
    | _, _ => none
  let r := Reader.of n (events ++ (whys.map fun x => x.2.2).toList)
  let trace := (mapOk (fun (t, j) => (readVal r.made t j).map (t, ·))
    (events.map (s.event, ·) ++ (whys.map fun (t, _, j) => (t, j)).toList))
  let spec := e.events.map (s.event, ·) ++ (whys.map fun (t, v, _) => (t, v)).toList
  match trace with
  | .error _ => .error (whyNot n (.of now i) e i.outs)
  | .ok trace =>
    let w := ways n r trace spec fun _ => (s.data, data ())
    match w.ways.filter fun m => answers m.1.made e outs with
    | [] => .error (if w.gaveUp then .undecided i.line else whyNot n (.of now i) e i.outs)
    | ns => .ok (ns, w.gaveUp)

/-! ## One line -/

/-- As the trace names things. What it gives no name is told by what it is. -/
def Way.calls (w : Way s others) : Calls ts :=
  let ident := w.names.show (Reader.of w.names [])
  let ids := w.seen.toList
  { ident
    message := fun e => (ids.find? (·.2 == e.key)).elim (writeVal ident (ts.message e.topic) e.message) fun x => .str x.1
    event := fun _ e => writeVal ident s.event e.message }

/-- What was late when the clock went on by `n`. -/
def whyLate (w : Way s others) (n : Nat) : Differs :=
  let until_ := w.view.now + n
  .late ((openIn w.calls s w.view until_).filterMap fun (rule, of, last) => match last with
    | some t => if t < until_ then some ⟨rule, of, t, ()⟩ else none
    | none => none)

/-- What was not done in time, for each of these rules that is about time. -/
def Way.late (w : Way s others) (v' : View ts) (n : Nat) (rules : List Target) : List TooLate :=
  rules.flatMap fun r => (lateIn w.calls s w.view v' n r).map (⟨ruleOf s r, ·⟩)

def whyNotNow (w : Way s others) : Turn s others → Differs
  | .wait n => whyLate w n
  | .own (.fire t key) => .timerNotDue ((dueRow s.timers[t] w.view.data key).map (·.time))
  | _ => .notPossible

/-- The turn is taken, and the judged rules are asked. -/
def Way.take (rules : Rules s others) (w : Way s others) (i : Item) (t : Turn s others) (e : Expected ts s.event) :
    Except Stop (List (Way s others) × Bool) :=
  let seen := seeing w.seen w.view i.what t
  match t with
  | .own a =>
      if can w.view (.own a) then
        let v := after w.view (.own a)
        match fits (s := s) w.names w.view.now i e fun _ => v.data with
        | .error x => .error x
        | .ok (ns, gaveUp) =>
          let kept := w.kept.next (own_grows a)
          let broken := brokenOwn rules a w.view v w.kept.val kept.val
          if h : broken = [] then
            .ok (ns.map fun n => ⟨n.1, seen, v, kept, own_holds rules w.holds a
              (by rw [← w.kept.val_eq, ← kept.val_eq]; exact h)⟩, gaveUp)
          else .error (.broken (.of w.view.now i) broken (w.late v 0 broken))
      else .error (.differs (.of w.view.now i) (whyNotNow w (.own a)))
  | .other p ms =>
      let m : Move s := .other others[p] ms
      if can w.view m then
        let v := after w.view m
        match fits (s := s) w.names w.view.now i e fun _ => v.data with
        | .error x => .error x
        | .ok (ns, gaveUp) =>
          let kept := w.kept.next (other_grows (s := s) others[p] ms)
          let broken := brokenOther rules ms w.view v w.kept.val kept.val
          if h : broken = [] then
            .ok (ns.map fun n => ⟨n.1, seen, v, kept, other_holds rules w.holds others[p] ms
              (by rw [← w.kept.val_eq, ← kept.val_eq]; exact h)⟩, gaveUp)
          else .error (.broken (.of w.view.now i) broken (w.late v 0 broken))
      else .error (.differs (.of w.view.now i) (whyNotNow w (.other p ms)))
  | .wait n =>
      if mayWait s w.view n then
        match fits (s := s) w.names w.view.now i e fun _ => w.view.data with
        | .error x => .error x
        | .ok (ns, gaveUp) =>
          match brokenWait rules n w.view w.kept.val with
          | [] => .ok (ns.map fun m => ⟨m.1, seen, w.view.wait n, w.kept.wait n, w.holds⟩, gaveUp)
          | broken => .error (.broken (.of w.view.now i) broken (w.late (w.view.wait n) n broken))
      else .error (.differs (.of w.view.now i) (whyNotNow w (.wait n)))

/-- One line. The `Bool` says that there may be more ways. -/
def Way.step (rules : Rules s others) (w : Way s others) (i : Item) : Except Stop (List (Way s others) × Bool) :=
  match meansOf w.names.made s others w.seen w.view i.what with
  | .error b => .error (.bad i.line b)
  | .ok (none, e) => match fits (s := s) w.names w.view.now i e fun _ => w.view.data with
      | .error x => .error x
      | .ok (ns, gaveUp) => .ok (ns.map fun n => { w with names := n.1 }, gaveUp)
  | .ok (some t, e) => w.take rules i t e

/-! ## All lines -/

/-- How many ways are followed at once. -/
def most : Nat := 64

/-- The data in the names of the trace: what comes next is the same for two ways that have the same. -/
def Way.leaves (w : Way s others) : List String :=
  said (fun i => match w.names.names[i]? with
    | some name => .str name
    | none => .arr [.num i.1, .str i.2.1]) [(s.data, w.view.data)]

/-- One of each that have the same data. The ways that come from one way (`n` before the line) differ already. -/
def distinct (n : Nat) (ws : List (Way s others)) : List (Way s others) :=
  if n ≤ 1 || ws.length ≤ 1 then ws
  else (ws.foldl (fun (kept, seen) w =>
      let l := w.leaves
      if seen.contains l then (kept, seen) else (w :: kept, l :: seen))
      (([], []) : List (Way s others) × List (List String))).1.reverse

/-- Each way that goes on, whether some were left out, and why the first of the others does not. -/
def stepAll (rules : Rules s others) (i : Item) : List (Way s others) →
    List (Way s others) × Bool × Option Stop
  | [] => ([], false, none)
  | w :: ws =>
      let (on, more, why) := stepAll rules i ws
      match w.step rules i with
      | .error x => (on, more, some x)
      | .ok (ws, gaveUp) => (ws ++ on, more || gaveUp, why)

/-- `none` where the trace passes. `lost` says that some way was not followed: then nothing is found to be wrong. -/
def follow (rules : Rules s others) (lost : Bool) (ws : List (Way s others)) : List Item → Option Stop
  | [] => none
  | i :: is =>
      let (on, more, why) := stepAll rules i ws
      let on := distinct ws.length on
      let lost := lost || more || most < on.length
      match on.take most with
      | [] => some (match why with
          | some x => if lost then .undecided i.line else x
          | none => .undecided i.line)
      | on => follow rules lost on is

/-- The whole trace, the service starting at `now`. -/
def followAll (s : Service ts) (others : List (Party ts)) (now : Int) (items : List Item) : Option Stop :=
  let rules : Rules s others := {}
  let v := start s now
  let kept := Kept.of v
  match h : brokenStart rules v kept.val with
  | [] => follow rules false [⟨.none_, {}, v, kept, start_holds rules (by rw [← kept.val_eq]; exact h)⟩] items
  | broken => some (match items with
      | i :: _ => .broken (.of now i) broken []
      | [] => .undecided 1)

end Tazuna.Verify
