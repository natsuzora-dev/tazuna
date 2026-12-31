import Next.Explore.Place
import Next.Meaning.Run

/-! What `explore` looks for: a run that breaks a rule, for each rule, and a run that shows each kind of
answer, event and message, each kind of message acted on, and each deadline owed once and met. The last ones
are for a spec whose rules hold because nothing ever happens. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Meaning

/-- What a run can be wanted for. Constructors, parties and inputs are by their number. -/
inductive Aim where
  | breaks (what : Target)
  | accepts (command : Nat)
  | refuses (command why : Nat)
  | event (kind : Nat)
  | says (topic kind : Nat)
  /-- an input that hears a message of this kind, and something happens -/
  | acts (hear kind : Nat)
  /-- a deadline of another party, by its number among the others -/
  | othersMeet (party deadline : Nat)
  | meets (deadline : Nat)
  | meetsOwn (deadline : Nat)
  deriving DecidableEq, Repr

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
def shows (s : Service ts) (others : List (Party ts)) : List Aim :=
  s.commands.zipIdx.flatMap (fun (c, i) =>
    (if accepted c then [.accepts i] else []) ++ (refusals c).map (.refuses i)) ++
  (List.range (kindsOf s.event)).map .event ++
  s.outputs.flatMap (fun o => (List.range (kindsOf (ts.message o.topic))).map (.says o.topic)) ++
  s.hears.zipIdx.flatMap (fun (h, i) => ((List.range (kindsOf (ts.message h.topic))).filter (canAct h)).map (.acts i)) ++
  (List.range s.deadlines.length).map .meets ++ (List.range s.ownDeadlines.length).map .meetsOwn ++
  others.zipIdx.flatMap fun (p, i) => (List.range p.deadlines.length).map (.othersMeet i)

/-- Every rule of the service. -/
def rules (s : Service ts) : List Target :=
  s.outputs.flatMap (fun o => o.promises.map fun r => .promise (ts.get o.topic).name r.name) ++
  s.commands.flatMap (fun c => c.ensures.map fun r => .ensures c.name r.name) ++
  s.always.map (.always ·.name) ++ s.deadlines.map (.deadline ·.name) ++ s.ownDeadlines.map (.deadline ·.name) ++
  (s.timers.filter isLimited).map (.rowTooLate ·.name) ++
  (if s.timers.any isLimited then [.timeStands] else [])

private def kindText (t : Ty) (k : Nat) : String := (kindName t k).elim "" ("." ++ ·)

/-- What a person calls it. The parts of an aim that the service does not have are left out. -/
def Aim.text (s : Service ts) (others : List (Party ts)) : Aim → String
  | .breaks what => match what with
    | .promise topic rule => s!"promise {topic}.{rule}"
    | .ensures command rule => s!"ensures {command}.{rule}"
    | .always rule => s!"always {rule}"
    | .deadline rule => s!"deadline {rule}"
    | .rowTooLate timer => s!"{timer} is too late"
    | .timeStands => "time can go on"
  | .accepts c => s!"answer {command c}: Ok"
  | .refuses c why => s!"answer {command c}: Error({((s.commands[c]?).bind fun c => kindName c.refusal why).elim "" id})"
  | .event k => s!"event {(kindName s.event k).elim "" id}"
  | .says t k => s!"message {topic t k}"
  | .acts h k => s!"acts on {(s.hears[h]?).elim "" fun h => topic h.topic k}"
  | .othersMeet p d => (others[p]?).elim "" fun p => s!"deadline {p.name}.{(p.deadlines[d]?).elim "" (·.name)} is met"
  | .meets d => s!"deadline {(s.deadlines[d]?).elim "" (·.name)} is met"
  | .meetsOwn d => s!"deadline {(s.ownDeadlines[d]?).elim "" (·.name)} is met"
where
  command (c : Nat) : String := (s.commands[c]?).elim "" (·.name)
  topic (t k : Nat) : String := (ts[t]?).elim "" fun t => t.name ++ kindText t.message k

/-! ## What a turn shows -/

/-- Something was owed at an instant that the clock leaves in the next `n` milliseconds, and is done. -/
private def met {m past : Ty} (due : Term [m, .instant] (.opt .instant)) (done : Term [m, past] .bool)
    (after : List Timed) (pastVal : Val) (now : Int) (n : Nat) : Bool :=
  after.any fun e => (dueTime due e).any (fun t => now ≤ t && t < now + n) && holds done (e.message, pastVal, ())

private def metAmong (ds : List (Deadline ts)) (sh : Shared ts) (n : Nat) (aim : Nat → Aim) : List Aim :=
  ds.zipIdx.filterMap fun (d, i) => if met d.due d.done (sh.on d.after) (asPast sh.sent) sh.now n then some (aim i) else none

def Act.showsBy {s : Service ts} (v : View ts) (a : Act s) (out : Outcome) (says : List (ts.One × Val)) : List Aim :=
  (match a, out with
    | .command c _, .refused why => [.refuses c (ctorOf why)]
    | .command c _, .done _ => [.accepts c]
    | .hear h key, .done (_ :: _) => (v.find key).toList.map fun e => .acts h (ctorOf e.message)
    | _, _ => []) ++
  out.events.map (.event <| ctorOf ·) ++ says.map fun (t, m) => .says t (ctorOf m)

def Act.shows {s : Service ts} (v : View ts) (a : Act s) : List Aim := Act.showsBy v a (a.outcome v) (a.says v)

/-- What is shown by a turn that is taken in this state. -/
def Turn.shows {s : Service ts} {others : List (Party ts)} (v : View ts) : Turn s others → List Aim
  | .own a => Act.shows v a
  | .other .. => []
  | .wait n =>
    metAmong s.deadlines v.toShared n .meets ++
    s.ownDeadlines.zipIdx.filterMap (fun (d, i) =>
      let after := match d.after with
        | none => v.events
        | some t => v.on t
      if met d.due d.done after v.ownPast v.now n then some (.meetsOwn i) else none) ++
    others.zipIdx.flatMap fun (p, i) => metAmong p.deadlines v.toShared n (.othersMeet i)

end Tazuna.Explore
