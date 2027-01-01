import Tazuna.Explore.Sight
import Tazuna.Meaning.Name
import Tazuna.Meaning.Run
import Tazuna.Verify.Judge

/-! What `explore` looks for: a run that breaks a rule, for each rule, and a run that shows each thing that can happen.
Those are for a spec whose rules hold because nothing ever happens. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Meaning Tazuna.Verify

/-- A `kind` of an answer, an event or a message is the number of its constructor. -/
inductive Aim {ts : Topics} (s : Service ts) where
  | breaks (what : Target)
  | accepts (command : Fin s.commands.length)
  | refuses (command : Fin s.commands.length) (why : Nat)
  | turnsAway (command : Fin s.commands.length)
  | answers (query : Fin s.queries.length)
  | turnsAwayQuery (query : Fin s.queries.length)
  | event (kind : Nat)
  | says (topic : ts.One) (kind : Nat)
  | acts (hear : Fin s.hears.length) (kind : Nat)
  | copy (hear : Fin s.hears.length)
  | fires (timer : Fin s.timers.length)
  | meets (deadline : Fin s.deadlines.length)
  | meetsOwn (deadline : Fin s.ownDeadlines.length)
  deriving DecidableEq

def Aim.isOfAsk {ts : Topics} {s : Service ts} : Aim s → Bool
  | .turnsAway _ | .answers _ | .turnsAwayQuery _ => true
  | _ => false

/-- one for a type that has no constructors -/
def kindsOf : Ty → Nat
  | .data _ cs => cs.count
  | _ => 1

def kindName (t : Ty) (k : Nat) : Option String := match t with
  | .data _ cs => cs.nameOf? k
  | _ => none

/-! Commands often share one type for their refusals, and each gives only some of them. Many let in all who ask. To look
for the others would only leave the author with lines about what cannot be. -/

/-- What the text shows of a value. `true` is `1`. -/
private inductive Shape where
  | any
  | oneOf (cases : List (Nat × List Shape))
  deriving Inhabited

private def Shape.canBe (k : Nat) : Shape → Bool
  | .any => true
  | .oneOf cs => cs.any (·.1 == k)

private def Shape.fields (k : Nat) : Shape → List Shape
  | .any => []
  | .oneOf cs => (cs.find? (·.1 == k)).elim [] (·.2)

private def Shape.orTo : (depth : Nat) → Shape → Shape → Shape
  | depth + 1, .oneOf xs, .oneOf ys => .oneOf ((xs.map fun x => match ys.find? (·.1 == x.1) with
      | some y => (x.1, x.2.zipWith (Shape.orTo depth) y.2)
      | none => x) ++ ys.filter fun y => !xs.any (·.1 == y.1))
  | _, _, _ => .any

private def Shape.truth (b : Bool) : Shape := .oneOf [(b.toNat, [])]

/-- `none` where some values of these shapes are equal and some are not, as far as the text shows. -/
private def Shape.same : (depth : Nat) → Shape → Shape → Option Bool
  | depth + 1, .oneOf [(j, xs)], .oneOf [(k, ys)] =>
    if j != k then some false else
      let each := xs.zipWith (Shape.same depth) ys
      if each.contains (some false) then some false else if each.all (· == some true) then some true else none
  | _, .oneOf xs, .oneOf ys => if xs.any fun x => ys.any (·.1 == x.1) then none else some false
  | _, _, _ => none

private def ofBuiltIn {ins : List Ty} {fns : List Arg} {out : Ty} : Bi ins fns out → List Shape → Shape
  | .eq _, [x, y] => (Shape.same 5 x y).elim .any .truth
  | .not, [.oneOf [(k, _)]] => .truth (k == 0)
  | _, _ => .any

private def Shape.or : Shape → Shape → Shape := Shape.orTo 5

private def place {ctx : List Ty} {t : Ty} : Var ctx t → Nat
  | .here => 0
  | .there v => place v + 1

private def bind (n : Nat) (fields env : List Shape) : List Shape :=
  (List.range n).map (fun i => (fields[i]?).elim .any id) ++ env

mutual

private def shape (env : List Shape) : {ctx : List Ty} → {t : Ty} → Term ctx t → Shape
  | _, _, .var v => (env[place v]?).elim .any id
  | _, _, .con k _ args => .oneOf [(k, shapes env args)]
  | _, _, .case of arms => (shapeOfArms env (shape env of) 0 arms).elim (.oneOf []) id
  | _, _, .ite c a b => match shape env c with
    | .oneOf [(k, _)] => if k == 1 then shape env a else shape env b
    | _ => (shape env a).or (shape env b)
  | _, _, .bool b => .truth b
  | _, _, .bi b args _ => ofBuiltIn b (shapes env args)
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

/-- one for each constructor -/
private def shapesOf : Ty → List Shape
  | .data _ cs => (List.range cs.count).map fun k => .oneOf [(k, .replicate ((cs.at? k).elim 0 (·.count)) .any)]
  | _ => [.any]

private def letsAllIn {caller payload : Ty} (allows : Term [.ask caller payload] .bool) (rules : List (Rule [payload])) : Bool :=
  rules.isEmpty && (shapesOf caller).all fun who => match shape [.oneOf [(0, [who, .any])]] allows with
    | .oneOf [(t, _)] => t == 1
    | _ => false

private def shopCaller : Ty := .data "Caller" (.cons "Clerk" .nil (.cons "Member" (.cons (some "id") .id .nil) .nil))
private def isClerk : Term [.ask shopCaller .int] .bool := .bi (.eq _) (.cons (.field 0 .v0) (.cons (.con 0 rfl .nil) .nil)) .nil
private def isMember (id : Term [.id, .ask shopCaller .int] .bool) : Term [.ask shopCaller .int] .bool :=
  .case (.field 0 .v0) (.cons (fs := .nil) (.bool false) (.cons (fs := .cons (some "id") .id .nil) id .nil))

#guard letsAllIn (.ite isClerk (.bool true) (isMember (.bool true))) []
#guard !letsAllIn isClerk []
#guard !letsAllIn (.ite isClerk (.bool true) (isMember (.bi (.eq _) (.cons .v0 (.cons .v0 .nil)) .nil))) []

variable {ts : Topics}

def shows (s : Service ts) : List (Aim s) :=
  (List.finRange s.commands.length).flatMap (fun c =>
    (if accepted s.commands[c] then [.accepts c] else []) ++ (refusals s.commands[c]).map (.refuses c) ++
      if letsAllIn s.commands[c].allows s.commands[c].requires then [] else [.turnsAway c]) ++
  (List.finRange s.queries.length).flatMap (fun q =>
    .answers q :: if letsAllIn s.queries[q].allows s.queries[q].requires then [] else [.turnsAwayQuery q]) ++
  (List.range (kindsOf s.event)).map .event ++
  s.outputs.flatMap (fun o => (List.range (kindsOf (ts.message o.topic))).map (.says o.topic)) ++
  (List.finRange s.hears.length).flatMap (fun h =>
    ((List.range (kindsOf (ts.message s.hears[h].topic))).filter (canAct s.hears[h])).map (.acts h) ++ [.copy h]) ++
  (List.finRange s.timers.length).map .fires ++
  (List.finRange s.deadlines.length).map .meets ++ (List.finRange s.ownDeadlines.length).map .meetsOwn

def Aim.parts {s : Service ts} (a : Aim s) : Parts := match a with
  | .breaks what => ruleOf s what
  | .accepts c => [s.name, "on_command", s.commands[c].name, "Ok"]
  | .refuses c why => [s.name, "on_command", s.commands[c].name, "Error"] ++ (kindName s.commands[c].refusal why).toList
  | .turnsAway c => [s.name, "on_command", s.commands[c].name, "invalid"]
  | .answers q => [s.name, "on_query", s.queries[q].name]
  | .turnsAwayQuery q => [s.name, "on_query", s.queries[q].name, "invalid"]
  | .event k => [s.name, "events"] ++ (kindName s.event k).toList
  | .says t k => [s.name, "messages", (ts.get t).name] ++ (kindName (ts.message t) k).toList
  | .acts h k => [s.name, "on_message", s.hears[h].name] ++ (kindName (ts.message s.hears[h].topic) k).toList
  -- no constructor has a `_`, so no disk takes the name for that of a message
  | .copy h => [s.name, "on_message", s.hears[h].name, "a_copy"]
  | .fires t => [s.name, "on_timer", s.timers[t].name]
  | .meets d => [s.name, "met", s.deadlines[d].name]
  | .meetsOwn d => [s.name, "met", s.ownDeadlines[d].name]

private def met {m past : Ty} (due : Term [m, .instant] (.opt .instant)) (done : Term [m, past] .bool)
    (after : List Timed) (pastVal : Val) (now : Int) (n : Nat) : Bool :=
  after.any fun e => (dueTime due e).any (fun t => now ≤ t && t < now + n) && holds done (e.message, pastVal, ())

inductive Taken (s : Service ts) (others : List (Party ts)) where
  | own (a : Act s) (did : Did ts)
  | other (p : Fin others.length) (messages : List (ts.One × Val))
  | wait (n : Nat)

namespace Taken

variable {s : Service ts} {others : List (Party ts)}

def of (v : View ts) : Turn s others → Taken s others
  | .own a => .own a (.of v a)
  | .other p messages => .other p messages
  | .wait n => .wait n

def turn : Taken s others → Turn s others
  | .own a _ => .own a
  | .other p messages => .other p messages
  | .wait n => .wait n

/-- `none` if it cannot happen or the others break their word in it. What the service breaks does not matter here. -/
def view (v : View ts) (t : Taken s others) : Option (View ts) :=
  if !t.turn.can v then none else match t with
    | .own _ did => some did.view
    | .other p messages => if (brokenWord others[p] v.toShared messages).isEmpty then some (t.turn.after v) else none
    | .wait _ => if (t.turn.theirs v).isEmpty then some (t.turn.after v) else none

/-- It asks only what the turn can have changed, since nothing was broken before it. A run that is told is played again
as `Meaning` says. -/
def broken (rules : Rules s) (v v' : View ts) : Taken s others → List Target
  | .own a did => brokenOwn rules a v did (fun _ => v.ownPast) fun _ => v'.ownPast
  | .other _ messages => brokenOther rules messages v v' (fun _ => v.ownPast) fun _ => v'.ownPast
  | .wait n => brokenWait rules n v fun _ => v.ownPast

def shows (v : View ts) : Taken s others → List (Aim s)
  | .own a did =>
    (match a, did.outcome with
      | .command c _, .refused why => [.refuses c (ctorOf why)]
      | .command c _, .done _ => [.accepts c]
      | .arrival h key, .done es =>
        (if es.isEmpty then [] else (v.find key).toList.map fun e => .acts h (ctorOf e.message)) ++
          if v.heard.contains key then [.copy h] else []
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

/-- A query takes no turn, nor does an ask that is turned away. -/
inductive Step (s : Service ts) (others : List (Party ts)) where
  | turn (t : Turn s others)
  | query (q : Fin s.queries.length) (ask : Val)
  | turnedAway (c : Fin s.commands.length) (ask : Val)

namespace Step

variable {s : Service ts} {others : List (Party ts)}

def turn? : Step s others → Option (Turn s others)
  | .turn t => some t
  | _ => none

def shows (v : View ts) : Step s others → List (Aim s)
  | .turn t => (Taken.of v t).shows v
  | .query q ask => [if (answer s.queries[q] v ask).isSome then .answers q else .turnsAwayQuery q]
  | .turnedAway c ask => if letsIn s.commands[c].allows s.commands[c].requires ask then [] else [.turnsAway c]

end Step

def next {s : Service ts} {others : List (Party ts)} (v : View ts) (t : Turn s others) : Option (View ts) :=
  (Taken.of v t).view v

end Tazuna.Explore
