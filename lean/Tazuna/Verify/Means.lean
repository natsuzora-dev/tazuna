import Tazuna.Trace.Line
import Tazuna.Trace.Plan
import Tazuna.Trace.Value
import Tazuna.Meaning

/-! What the lines of a trace say, once it is known which id of the spec each name is: an `in` line is a
turn of a run, and the `out` lines after it are what the spec does in that turn. `verify` and what is
proved of it both speak of this. -/

namespace Tazuna.Verify

open Tazuna.Core Tazuna.Trace Tazuna.Meaning

variable {ts : Topics}

/-! ## What is wrong with a line -/

/-- The line does not speak of this service, or of what was there before it. Nothing has to be run to see it. -/
inductive Bad where
  | notJson (why : String)
  | notALine (why : String)
  | otherFormat (found : Nat)
  /-- The spec has no service of this name. -/
  | noService (name : String)
  | order (why : BadOrder)
  /-- What is named so is none of these: a command of the service, a topic that a party sends on. -/
  | noSuch (kind name : String)
  | value (of_ why : String)
  /-- No `out` line has shown an id of this name yet. -/
  | notMade (name : String)

def Bad.of (what : String) : Unread → Bad
  | .form why => .value what why
  | .notMade name => .notMade name

/-! ## What has to come out -/

inductive Want where
  | accepted
  | resolved (t : Ty) (v : Val)
  | rejected (t : Ty) (v : Val)
  | badCaller
  | badPayload (rules : List String)

structure Expected (ts : Topics) (event : Ty) where
  reply : Option (String × Want) := none
  events : List Val := []
  messages : List (ts.One × Val) := []

variable (made : String → Option Ident)

/-- What stands there is this value: the same up to the order of bags and tables. -/
def isVal (t : Ty) (v : Val) (j : Json) : Bool := match readVal made t j with
  | .ok w => Val.eqvAt t v w
  | .error _ => false

/-- These are the same values, in any order. -/
def areVals (t : Ty) (vs : List Val) (js : List Json) : Bool := match mapOk (readVal made t) js with
  | .ok ws => Val.eqvAt (.bag t) (.bag vs) (.bag ws)
  | .error _ => false

def Want.is : Want → Reply → Bool
  | .accepted, .accepted | .badCaller, .badCaller => true
  | .resolved t v, .resolved j | .rejected t v, .rejected j => isVal made t v j
  | .badPayload rules, .badPayload rules' => rules.isPerm rules'
  | _, _ => false

def replies (outs : List OutLine) : List (String × Reply) :=
  outs.filterMap fun | .response to r => some (to, r) | _ => none
def eventsOf (outs : List OutLine) : List Json := outs.filterMap fun | .event j => some j | _ => none
def messagesOf (outs : List OutLine) : List (String × Json) :=
  outs.filterMap fun | .message t j => some (t, j) | _ => none

/-- **The `out` lines are what the spec does**, in any order. -/
def answers {event : Ty} (e : Expected ts event) (outs : List OutLine) : Bool :=
  (match e.reply, replies outs with
    | none, [] => true
    | some (to, w), [(to', r)] => to == to' && w.is made r
    | _, _ => false) &&
  areVals made event e.events (eventsOf outs) &&
  (messagesOf outs).all (fun m => (List.finRange ts.length).any fun t => (ts.get t).name == m.1) &&
  (List.finRange ts.length).all fun t => areVals made (ts.message t)
    ((e.messages.filter (·.1 == t)).map (·.2)) (((messagesOf outs).filter (·.1 == (ts.get t).name)).map (·.2))

/-! ## What an `in` line asks -/

def place? {α : Type} (name : α → String) (l : List α) (n : String) : Option (Fin l.length) :=
  (List.finRange l.length).find? fun i => name (l.get i) == n

def named (kind n : String) {α : Type} : Option α → Except Bad α
  | some a => .ok a
  | none => .error (.noSuch kind n)

def readAt (what : String) (t : Ty) (j : Json) : Except Bad Val := (readVal made t j).mapError (Bad.of what)

def readSent (m : Sent) : Except Bad (ts.One × Val) :=
  (named "topic of this spec" m.topic (place? Topic.name ts m.topic)).bind fun t =>
    (readAt made s!"message `{m.id}`" (ts.message t) m.value).map fun v => (t, v)

/-- Which sent message a trace speaks of by this id. -/
abbrev Seen (ts : Topics) := Std.HashMap String (Key ts)

/-- An ask that is turned away: by its caller, or by the rules that do not hold. -/
def turnedAway {caller payload : Ty} (allows : Term [.ask caller payload] .bool) (rules : List (Rule [payload]))
    (who what : Val) : Want :=
  if holds allows (.con 0 [who, what], ()) then .badPayload (fail rules (what, ())) else .badCaller

variable {made}

/-- What comes out of an act. `id` is that of the ask. -/
def actOuts {s : Service ts} (v : View ts) (a : Act s) (id : String) : Expected ts s.event where
  reply := match a with
    | .command c _ => some (id, match a.outcome v with
        | .refused why => .rejected s.commands[c].refusal why
        | .done _ => .accepted)
    | _ => none
  events := (a.outcome v).events
  messages := a.says v

variable (made) {s : Service ts} {others : List (Party ts)}

/-- **What an `in` line asks of the spec** in this state, and what has to come out. No turn is taken by a
query, nor by an ask that the service does not let in. -/
def meansOf (s : Service ts) (others : List (Party ts)) (seen : Seen ts) (v : View ts) :
    InLine → Except Bad (Option (Turn s others) × Expected ts s.event)
  | .clock n => .ok (some (.wait n), {})
  | .sent party _ ms => (named "other party of this spec" party (place? Party.name others party)).bind fun p =>
      (mapOk (readSent made) ms).bind fun vs =>
        match vs.find? fun m => !others[p].sends.any (·.topic == m.1) with
        | some m => .error (.noSuch s!"topic that `{party}` sends on" (ts.get m.1).name)
        | none => .ok (some (.other p vs), {})
  | .arrival of_ => match seen[of_]? with
      | none => .error (.order (.arrivalNotSent of_))
      | some key => (named "topic that this service hears" (ts.get key.1).name
          ((List.finRange s.hears.length).find? fun h => s.hears[h].topic == key.1)).map fun h =>
            let a : Act s := .arrival h key
            (some (.own a), actOuts v a "")
  | .timer name key => (named "timer of this service" name (place? Timer.name s.timers name)).bind fun t =>
      (readAt made "the key" s.timers[t].key key).map fun k =>
        let a : Act s := .timer t k
        (some (.own a), actOuts v a "")
  | .ask .command name id who what => (named "command of this service" name (place? Command.name s.commands name)).bind fun c =>
      (readAt made "the caller" s.commands[c].caller who).bind fun who =>
        (readAt made "the payload" s.commands[c].payload what).map fun what =>
          let ask := Val.con 0 [who, what]
          if letsIn s.commands[c].allows s.commands[c].requires ask then
            let a : Act s := .command c ask
            (some (.own a), actOuts v a id)
          else (none, { reply := some (id, turnedAway s.commands[c].allows s.commands[c].requires who what) })
  | .ask .query name id who what => (named "query of this service" name (place? Query.name s.queries name)).bind fun q =>
      (readAt made "the caller" s.queries[q].caller who).bind fun who =>
        (readAt made "the payload" s.queries[q].payload what).map fun what =>
          (none, { reply := some (id, match answer s.queries[q] v (.con 0 [who, what]) with
            | some r => .resolved s.queries[q].answer r
            | none => turnedAway s.queries[q].allows s.queries[q].requires who what) })

/-- The messages that a `sent` line names, once they have been sent. -/
def seeing (seen : Seen ts) (v : View ts) : InLine → Turn s others → Seen ts
  | .sent _ _ ms, .other _ vs =>
      ((ms.zip vs).zipIdx).foldl (fun seen ((m, (t, _)), nth) => seen.insert m.id (t, v.step, nth)) seen
  | _, _ => seen

/-- **The trace tells of this run**: each `in` line asks for the turn that the run takes next, the turn can
happen then, and the `out` lines are what the spec does in it. -/
def Tells (seen : Seen ts) (v : View ts) : List Item → List (Turn s others) → Prop
  | [], turns => turns = []
  | i :: is, turns => ∃ turn expected, meansOf made s others seen v i.what = .ok (turn, expected) ∧
      answers made expected (i.outs.map (·.2)) = true ∧
      match turn with
      | none => Tells seen v is turns
      | some t => ∃ rest after, turns = t :: rest ∧ t.play v = some after ∧
          Tells (seeing seen v i.what t) after.view is rest

/-! ## More names change nothing of what is read -/

variable {f g : String → Option Ident}

theorem isVal_more (h : Knows f g) {t : Ty} {v : Val} {j : Json} (hv : isVal f t v j = true) : isVal g t v j = true := by
  unfold isVal at hv ⊢
  split at hv
  · rename_i hr; rw [readVal_more h t hr]; exact hv
  · cases hv

theorem areVals_more (h : Knows f g) {t : Ty} {vs : List Val} {js : List Json} (hv : areVals f t vs js = true) :
    areVals g t vs js = true := by
  unfold areVals at hv ⊢
  split at hv
  · rename_i hr; rw [mapOk_more (fun _ _ => readVal_more h t) hr]; exact hv
  · cases hv

theorem Want.is_more (h : Knows f g) {w : Want} {r : Reply} (hw : w.is f r = true) : w.is g r = true := by
  unfold Want.is at hw ⊢
  split at hw <;> first | exact hw | exact isVal_more h hw

theorem answers_more {event : Ty} (h : Knows f g) {e : Expected ts event} {outs : List OutLine}
    (ha : answers f e outs = true) : answers g e outs = true := by
  simp only [answers, Bool.and_eq_true, List.all_eq_true] at ha ⊢
  obtain ⟨⟨⟨hr, he⟩, hn⟩, hm⟩ := ha
  refine ⟨⟨⟨?_, areVals_more h he⟩, hn⟩, fun t ht => areVals_more h (hm t ht)⟩
  split at hr
  · exact hr
  · rw [Bool.and_eq_true] at hr ⊢; exact ⟨hr.1, Want.is_more h hr.2⟩
  · cases hr

private theorem readAt_more (h : Knows f g) {what : String} {t : Ty} {j : Json} {v : Val}
    (hv : readAt f what t j = .ok v) : readAt g what t j = .ok v := by
  unfold readAt at hv ⊢
  cases hr : readVal f t j with
  | error => rw [hr] at hv; cases hv
  | ok => rw [hr] at hv; rw [readVal_more h t hr]; exact hv

theorem meansOf_more (h : Knows f g) {seen : Seen ts} {v : View ts} {i : InLine}
    {x : Option (Turn s others) × Expected ts s.event} (hm : meansOf f s others seen v i = .ok x) :
    meansOf g s others seen v i = .ok x := by
  cases i with
  | clock => exact hm
  | sent =>
    exact bind_ok hm (fun _ => id) fun _ _ hm => bind_ok hm (fun _ => mapOk_more fun _ _ hr =>
      bind_ok hr (fun _ => id) fun _ _ hr => map_ok hr fun _ => readAt_more h) fun _ _ => id
  | arrival => exact hm
  | timer => exact bind_ok hm (fun _ => id) fun _ _ hm => map_ok hm fun _ => readAt_more h
  | ask k => cases k <;>
      exact bind_ok hm (fun _ => id) fun _ _ hm => bind_ok hm (fun _ => readAt_more h) fun _ _ hm =>
        map_ok hm fun _ => readAt_more h

end Tazuna.Verify
