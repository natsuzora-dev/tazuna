import Tazuna.Explore.Sight
import Tazuna.Meaning.Name
import Tazuna.Meaning.Run
import Tazuna.Verify.Judge

/-! What `explore` looks for: a run that breaks a rule, for each rule, and a run that shows each kind of
answer, event and message, each kind of message acted on, each timer, and each deadline owed once and met. The last ones
are for a spec whose rules hold because nothing ever happens. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Meaning Tazuna.Verify

/-- What a run of a service can be wanted for. A kind of an answer, an event or a message is the number of its
constructor. -/
inductive Aim {ts : Topics} (s : Service ts) where
  | breaks (what : Target)
  | accepts (command : Fin s.commands.length)
  | refuses (command : Fin s.commands.length) (why : Nat)
  | event (kind : Nat)
  | says (topic : ts.One) (kind : Nat)
  /-- an input that hears a message of this kind, and something happens -/
  | acts (hear : Fin s.hears.length) (kind : Nat)
  | fires (timer : Fin s.timers.length)
  | meets (deadline : Fin s.deadlines.length)
  | meetsOwn (deadline : Fin s.ownDeadlines.length)
  deriving DecidableEq

/-- The number of constructors; one for a type that has none. -/
def kindsOf : Ty → Nat
  | .data _ cs => cs.count
  | _ => 1

def kindName (t : Ty) (k : Nat) : Option String := match t with
  | .data _ cs => cs.nameOf? k
  | _ => none

/-! ## Which kinds an input can give at all

Commands often share one type for their refusals, and each gives only some of them. To look for the others
would only leave the author with lines about what cannot be. -/

/-- What is known of a value from the text alone: nothing, or the constructors it can have. -/
private inductive Shape where
  | any
  | oneOf (cases : List (Nat × List Shape))
  deriving Inhabited

private def Shape.canBe (k : Nat) : Shape → Bool
  | .any => true
  | .oneOf cs => cs.any (·.1 == k)

/-- What the fields are where it has this constructor. -/
private def Shape.fields (k : Nat) : Shape → List Shape
  | .any => []
  | .oneOf cs => (cs.find? (·.1 == k)).elim [] (·.2)

/-- Either of the two, so many levels deep. -/
private def Shape.orTo : (depth : Nat) → Shape → Shape → Shape
  | depth + 1, .oneOf xs, .oneOf ys => .oneOf ((xs.map fun x => match ys.find? (·.1 == x.1) with
      | some y => (x.1, x.2.zipWith (Shape.orTo depth) y.2)
      | none => x) ++ ys.filter fun y => !xs.any (·.1 == y.1))
  | _, _, _ => .any

private def Shape.or : Shape → Shape → Shape := Shape.orTo 5

private def place {ctx : List Ty} {t : Ty} : Var ctx t → Nat
  | .here => 0
  | .there v => place v + 1

/-- What is known of the fields that an arm binds, and of the rest. -/
private def bind (n : Nat) (fields env : List Shape) : List Shape :=
  (List.range n).map (fun i => (fields[i]?).elim .any id) ++ env

mutual

private def shape (env : List Shape) : {ctx : List Ty} → {t : Ty} → Term ctx t → Shape
  | _, _, .var v => (env[place v]?).elim .any id
  | _, _, .con k _ args => .oneOf [(k, shapes env args)]
  | _, _, .case of arms => (shapeOfArms env (shape env of) 0 arms).elim (.oneOf []) id
  | _, _, .ite _ a b => (shape env a).or (shape env b)
  | _, _, .let_ x body => shape (shape env x :: env) body
  | _, _, _ => .any

private def shapes (env : List Shape) : {ctx ts : List Ty} → Terms ctx ts → List Shape
  | _, _, .nil => []
  | _, _, .cons x xs => shape env x :: shapes env xs

private def shapeOfArms (env : List Shape) (of : Shape) (k : Nat) :
    {ctx : List Ty} → {cs : Ctors} → {t : Ty} → Branches ctx cs t → Option Shape
  | _, _, _, .nil => none
  | _, _, _, .cons (fs := fs) arm arms =>
    let rest := shapeOfArms env of (k + 1) arms
    if of.canBe k then
      let here := shape (bind fs.count (of.fields k) env) arm
      some (rest.elim here here.or)
    else rest

end

mutual

/-- The leaves that can be reached, as far as the text shows. -/
private def leaves {leaf : List Ty → Type} {α : Type} (f : {ctx : List Ty} → List Shape → leaf ctx → α)
    (env : List Shape) : {ctx : List Ty} → Tree leaf ctx → List α
  | _, .leaf x => [f env x]
  | _, .case of arms => leavesOfArms f env (shape env of) 0 arms
  | _, .ite _ a b => leaves f env a ++ leaves f env b
  | _, .let_ x body => leaves f (shape env x :: env) body

private def leavesOfArms {leaf : List Ty → Type} {α : Type} (f : {ctx : List Ty} → List Shape → leaf ctx → α)
    (env : List Shape) (of : Shape) (k : Nat) : {ctx : List Ty} → {cs : Ctors} → TreeArms leaf ctx cs → List α
  | _, _, .nil => []
  | _, _, .cons (fs := fs) arm arms =>
    (if of.canBe k then leaves f (bind fs.count (of.fields k) env) arm else []) ++ leavesOfArms f env of (k + 1) arms

end

private def refusals {data event : Ty} (c : Command data event) : List Nat :=
  let whys := (leaves (fun env => fun | .error why => some (shape env why) | .ok _ => none) [] c.events).filterMap id
  (List.range (kindsOf c.refusal)).filter fun k => whys.any (·.canBe k)

private def accepted {data event : Ty} (c : Command data event) : Bool :=
  (leaves (fun _ => fun | .error _ => false | .ok _ => true) [] c.events).any id

private def canAct {ts : Topics} {data event : Ty} (h : Hear ts data event) (k : Nat) : Bool :=
  -- the message stands under the data
  (leaves (fun _ es => !es.isEmpty) [.any, .oneOf [(k, [])]] h.events).any id

variable {ts : Topics}

/-- What a run of the service can show. -/
def shows (s : Service ts) : List (Aim s) :=
  (List.finRange s.commands.length).flatMap (fun c =>
    (if accepted s.commands[c] then [.accepts c] else []) ++ (refusals s.commands[c]).map (.refuses c)) ++
  (List.range (kindsOf s.event)).map .event ++
  s.outputs.flatMap (fun o => (List.range (kindsOf (ts.message o.topic))).map (.says o.topic)) ++
  (List.finRange s.hears.length).flatMap (fun h =>
    ((List.range (kindsOf (ts.message s.hears[h].topic))).filter (canAct s.hears[h])).map (.acts h)) ++
  (List.finRange s.timers.length).map .fires ++
  (List.finRange s.deadlines.length).map .meets ++ (List.finRange s.ownDeadlines.length).map .meetsOwn

/-- What it is called: a rule by its name, and what can happen by where it stands in the service and its constructor. -/
def Aim.parts {s : Service ts} (a : Aim s) : Parts := match a with
  | .breaks what => ruleOf s what
  | .accepts c => [s.name, "on_command", s.commands[c].name, "Ok"]
  | .refuses c why => [s.name, "on_command", s.commands[c].name, "Error"] ++ (kindName s.commands[c].refusal why).toList
  | .event k => [s.name, "events"] ++ (kindName s.event k).toList
  | .says t k => [s.name, "messages", (ts.get t).name] ++ (kindName (ts.message t) k).toList
  | .acts h k => [s.name, "on_message", s.hears[h].name] ++ (kindName (ts.message s.hears[h].topic) k).toList
  | .fires t => [s.name, "on_timer", s.timers[t].name]
  | .meets d => [s.name, "met", s.deadlines[d].name]
  | .meetsOwn d => [s.name, "met", s.ownDeadlines[d].name]

/-! ## A turn that is taken -/

/-- Something was owed at an instant that the clock leaves in the next `n` milliseconds, and is done. -/
private def met {m past : Ty} (due : Term [m, .instant] (.opt .instant)) (done : Term [m, past] .bool)
    (after : List Timed) (pastVal : Val) (now : Int) (n : Nat) : Bool :=
  after.any fun e => (dueTime due e).any (fun t => now ≤ t && t < now + n) && holds done (e.message, pastVal, ())

/-- A turn with what it does, worked out once for all that is asked of it. -/
inductive Taken (s : Service ts) (others : List (Party ts)) where
  | own (a : Act s) (did : Did ts)
  | other (p : Fin others.length) (messages : List (ts.One × Val))
  | wait (n : Nat)

namespace Taken

variable {s : Service ts} {others : List (Party ts)}

/-- In this state. -/
def of (v : View ts) : Turn s others → Taken s others
  | .own a => .own a (.of v a)
  | .other p messages => .other p messages
  | .wait n => .wait n

def turn : Taken s others → Turn s others
  | .own a _ => .own a
  | .other p messages => .other p messages
  | .wait n => .wait n

/-- Where it leads, if it can happen and the others keep their word in it, whatever the service breaks. -/
def view (v : View ts) (t : Taken s others) : Option (View ts) :=
  if !t.turn.can v then none else match t with
    | .own _ did => some did.view
    | .other p messages => if (brokenWord others[p] v.toShared messages).isEmpty then some (t.turn.after v) else none
    | .wait _ => if (t.turn.theirs v).isEmpty then some (t.turn.after v) else none

/-- What the service breaks in it, asked only of what it can have changed, since nothing was broken before it. A run that
is told is played as `Meaning` says. -/
def broken (rules : Rules s) (v v' : View ts) : Taken s others → List Target
  | .own a did => brokenOwn rules a v did (fun _ => v.ownPast) fun _ => v'.ownPast
  | .other _ messages => brokenOther rules messages v v' (fun _ => v.ownPast) fun _ => v'.ownPast
  | .wait n => brokenWait rules n v fun _ => v.ownPast

def shows (v : View ts) : Taken s others → List (Aim s)
  | .own a did =>
    (match a, did.outcome with
      | .command c _, .refused why => [.refuses c (ctorOf why)]
      | .command c _, .done _ => [.accepts c]
      | .arrival h key, .done (_ :: _) => (v.find key).toList.map fun e => .acts h (ctorOf e.message)
      | .timer t _, .done _ => [.fires t]
      | _, _ => []) ++
    did.outcome.events.map (.event <| ctorOf ·) ++ did.says.map fun (t, m) => .says t (ctorOf m)
  | .other .. => []
  | .wait n =>
    let sh := v.toShared
    ((List.finRange s.deadlines.length).filter fun i =>
      let d := s.deadlines[i]
      met d.due d.done (sh.on d.after) (asPast sh.sent) sh.now n).map .meets ++
    ((List.finRange s.ownDeadlines.length).filter fun i =>
      let d := s.ownDeadlines[i]
      met d.due d.done (v.about d.after) v.ownPast v.now n).map .meetsOwn

end Taken

/-- What a turn leaves where the others keep their word in it, whatever the service breaks. -/
def next {s : Service ts} {others : List (Party ts)} (v : View ts) (t : Turn s others) : Option (View ts) :=
  (Taken.of v t).view v

end Tazuna.Explore
