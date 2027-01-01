import Tazuna.Check.Rough
import Tazuna.Check.Type

/-! What an expression of a spec is once its helpers are put in place: a term, a part of the spec, or a
function from such things to such a thing. A function never reaches a term; it is used up where it is
called or given to a built-in. -/

namespace Tazuna.Check

open Core

/-! ## Parts -/

/-- What a function of the spec takes, with the numbers of its variables, and its body. -/
structure Body where
  params : List (Nat × Ty)
  body : Rough
  /-- where the author wrote it -/
  at_ : Option Place

/-- A rule, by the function that returns it. -/
abbrev NamedRule := Name × Body

inductive Input where
  | command (event refusal : Ty) (allows : Body) (needs : List NamedRule) (events : Body) (after : List NamedRule)
  | query (allows : Body) (needs : List NamedRule) (result : Body) (answer : Ty)
  | message (event : Ty) (topic : Name) (lateBy events : Body)
  | timer (event key value : Ty) (rows due lateBy events : Body)

/-- What a deadline is after. -/
inductive After where
  | topic (name : Name)
  /-- the service's own events, of the type that the deadline takes them for -/
  | ownEvents (as : MTy)

/-- A deadline. -/
structure Due where
  after : After
  due : Body
  done : Body

/-- A part that the function which returns it names. -/
inductive Named where
  | rule (check : Body)
  | deadline (x : Due)
  | input (x : Input)

/-- One topic of a party: what is promised on it, and its messages where a service sends it. -/
structure Sent where
  at_ : Option Place
  topic : Name
  messages : Option Body
  promises : List NamedRule

structure ServicePart where
  at_ : Option Place
  name : Body
  data : Ty
  /-- the type of the data as the author named it: two types may be alike and not the same -/
  dataAs : MTy
  event : Ty
  start : Body
  apply : Body
  inputs : List (Name × Option Place × Input)
  outputs : List Sent
  always : List NamedRule
  deadlines : List (Name × Option Place × Due)
  ownDeadlines : List (Name × Option Place × Due)
  /-- the topics whose `heard` its functions ask for -/
  heard : List (Name × Option Place)

structure ExternalPart where
  at_ : Option Place
  name : Body
  hears : List Name
  outputs : List Sent
  deadlines : List (Name × Option Place × Due)

/-- What one collection may hold: the function that reads it, and how much. -/
structure LimitPart where
  at_ : Option Place
  dataAs : MTy
  collection : Body
  atMost : Body

structure ModelPart where
  at_ : Option Place
  atMost : Body
  except : List LimitPart
  values : Body

inductive Data where
  | code (r : Rough)
  | named (at_ : Option Place) (name : Option Name) (x : Named)
  /-- a topic is the function that makes it -/
  | topic (name : Option Name) (at_ : Option Place)
  | ownEvents
  | sent (x : Sent)
  | receives (topic : Name)
  | service (x : ServicePart)
  | external (x : ExternalPart)
  | spec (services : List ServicePart) (externals : List ExternalPart)
  /-- a list of parts, written out -/
  | parts (xs : List Data)
  | limit (x : LimitPart)
  | model (x : ModelPart)
  /-- one that something is wrong with, so that the other parts are still looked at -/
  | lost
  deriving Inhabited

section

variable (f : Rough → Rough)

def Body.map (b : Body) : Body := { b with body := f b.body }

def Due.map (d : Due) : Due := { d with due := d.due.map f, done := d.done.map f }

private def rules (rs : List NamedRule) : List NamedRule := rs.map fun r => (r.1, r.2.map f)

private def dues (ds : List (Name × Option Place × Due)) := ds.map fun d => (d.1, d.2.1, d.2.2.map f)

def Input.map : Input → Input
  | .command e r a b c d => .command e r (a.map f) (rules f b) (c.map f) (rules f d)
  | .query a b c t => .query (a.map f) (rules f b) (c.map f) t
  | .message e t a b => .message e t (a.map f) (b.map f)
  | .timer e k v a b c d => .timer e k v (a.map f) (b.map f) (c.map f) (d.map f)

def Named.map : Named → Named
  | .rule b => .rule (b.map f)
  | .deadline d => .deadline (d.map f)
  | .input x => .input (x.map f)

def Sent.map (s : Sent) : Sent := { s with messages := s.messages.map (·.map f), promises := rules f s.promises }

def ServicePart.map (s : ServicePart) : ServicePart := { s with
  name := s.name.map f, start := s.start.map f, apply := s.apply.map f
  inputs := s.inputs.map fun i => (i.1, i.2.1, i.2.2.map f), outputs := s.outputs.map (·.map f)
  always := rules f s.always, deadlines := dues f s.deadlines, ownDeadlines := dues f s.ownDeadlines }

def ExternalPart.map (x : ExternalPart) : ExternalPart := { x with
  name := x.name.map f, outputs := x.outputs.map (·.map f), deadlines := dues f x.deadlines }

def LimitPart.map (x : LimitPart) : LimitPart := { x with collection := x.collection.map f, atMost := x.atMost.map f }

def ModelPart.map (x : ModelPart) : ModelPart := { x with
  atMost := x.atMost.map f, except := x.except.map (·.map f), values := x.values.map f }

mutual

/-- With something around each term in it: a name that was given outside of the part, say. -/
def Data.map : Data → Data
  | .code r => .code (f r)
  | .named a n x => .named a n (x.map f)
  | .sent x => .sent (x.map f)
  | .service x => .service (x.map f)
  | .external x => .external (x.map f)
  | .spec ss xs => .spec (ss.map (·.map f)) (xs.map (·.map f))
  | .limit x => .limit (x.map f)
  | .model x => .model (x.map f)
  | .parts xs => .parts (Data.mapAll xs)
  | x@(.topic ..) | x@.ownEvents | x@(.receives _) | x@.lost => x

def Data.mapAll : List Data → List Data
  | [] => []
  | x :: xs => x.map :: Data.mapAll xs

end

end

/-! ## Building -/

structure Building where
  types : Types
  /-- the functions that make the topics, in the order of `types.topics` -/
  topics : List Name := []
  /-- 0 is no variable, so that one which is missing is seen -/
  next : Nat := 1
  findings : Array Finding := #[]
  /-- the topics whose `heard` was asked for since the last service -/
  heard : List (Name × Option Place) := []
  cache : Std.HashMap MTy Ty := {}
  /-- a part was lost, so there is no spec, and a finding says why -/
  lost : Bool := false

/-- To build something, or to have said why not. -/
abbrev B := OptionT (StateM Building)

namespace B

def say {α : Type} (kind : FindingKind) (at_ : Option Place) (message : String) : B α := do
  modify fun s => { s with findings := s.findings.push ⟨kind, at_, message⟩ }
  failure

def bug {α : Type} (at_ : Option Place) (what : String) : B α :=
  say .bug at_ s!"tazuna could not follow this: {what}. This is a fault of tazuna; please report it."

private def losing : B Unit := modify ({ · with lost := true })

def orLost (x : B Data) : B Data := do
  match ← attempt x with
  | some x => return x
  | none => losing; return .lost

/-- Each part by itself, without those that something is wrong with. -/
def parts {α β : Type} (f : α → B β) (xs : List α) : B (List β) := do
  let ys ← xs.mapM fun x => attempt (f x)
  if ys.any (·.isNone) then losing
  return ys.filterMap id

def fresh : B Nat := modifyGet fun s => (s.next, { s with next := s.next + 1 })

/-- The first of so many numbers in a row. -/
def freshes (n : Nat) : B Nat := modifyGet fun s => (s.next, { s with next := s.next + n })

def ty (at_ : Option Place) (t : MTy) : B Ty := do
  match (← get).cache[t]? with
  | some u => return u
  | none => match (← get).types.core t with
    | .ok u => modify fun s => { s with cache := s.cache.insert t u }; return u
    | .error r => say r.kind at_ r.message

end B

mutual

inductive Shape where
  | data
  | fn (takes : Shapes) (gives : Shape)

inductive Shapes where
  | nil
  | cons (s : Shape) (rest : Shapes)

end

deriving instance DecidableEq for Shape, Shapes

mutual

@[reducible] def Val : Shape → Type
  | .data => Data
  | .fn takes gives => Vals takes → B (Val gives)

@[reducible] def Vals : Shapes → Type
  | .nil => Unit
  | .cons s rest => Val s × Vals rest

end

mutual

def shapeOf : MTy → Shape
  | .fn takes gives => .fn (shapesOf takes) (shapeOf gives)
  | _ => .data

def shapesOf : List MTy → Shapes
  | [] => .nil
  | x :: xs => .cons (shapeOf x) (shapesOf xs)

end

structure Any where
  {shape : Shape}
  val : Val shape

instance : Inhabited Any := ⟨{ shape := .data, val := default }⟩

namespace Any

def data (x : Data) : Any := { shape := .data, val := x }
def code (r : Rough) : Any := { shape := .data, val := .code r }

/-- As one of this shape, which it is where the types were found right. -/
def cast (at_ : Option Place) (s : Shape) (x : Any) : B (Val s) :=
  if h : x.shape = s then return h ▸ x.val else B.bug at_ "a function stands where a value is wanted, or the other way round"

def list : {ss : Shapes} → Vals ss → List Any
  | .nil, _ => []
  | .cons _ _, (x, xs) => ⟨x⟩ :: list xs

def castAll (at_ : Option Place) : (ss : Shapes) → List Any → B (Vals ss)
  | .nil, [] => return ()
  | .cons s ss, x :: xs => return (← x.cast at_ s, ← castAll at_ ss xs)
  | _, _ => B.bug at_ "a function is called with another number of arguments"

/-- A function of these types. -/
def ofFn (at_ : Option Place) (takes : List MTy) (gives : MTy) (f : List Any → B Any) : Any :=
  { shape := .fn (shapesOf takes) (shapeOf gives), val := fun xs => do (← f (list xs)).cast at_ (shapeOf gives) }

def call (at_ : Option Place) (f : Any) (args : List Any) : B Any :=
  match f with
  | { shape := .fn takes _, val } => return ⟨← val (← castAll at_ takes args)⟩
  | { shape := .data, val := _ } => B.bug at_ "something is called that is no function"

def functionText : String := "A function is kept in a value here. A function can be given to another function, or be named \
  with `let`, but not be put in a list, a tuple, a table or a custom type. Keep a value that says which function is meant, \
  and choose it with `case` where it is used."

def partText : String := "A part of the spec stands here where a value is wanted, or is chosen with `case`. The parts of a \
  spec are not values, and which parts it has cannot depend on anything. Return each from a function of its own, and \
  write that function's call in the list where the part belongs."

def toData (at_ : Option Place) (x : Any) : B Data :=
  match x with
  | { shape := .data, val } => return val
  | _ => B.say .functionInData at_ functionText

/-- As a term. -/
def toCode (at_ : Option Place) (x : Any) : B Rough := do
  match ← x.toData at_ with
  | .code r => return r
  | _ => B.say .structureValue at_ partText

/-- With something around it. A function has it around what it gives. -/
private def wrapVal (f : Rough → Rough) : (s : Shape) → Val s → Val s
  | .data, x => Data.map f x
  | .fn _ gives, g => fun xs => return wrapVal f gives (← g xs)

def wrap (f : Rough → Rough) (x : Any) : Any := ⟨wrapVal f x.shape x.val⟩

private def joinVal (at_ : Option Place) (f : List Rough → Rough) : (s : Shape) → List (Val s) → B (Val s)
  | .data, xs => do
    if let [x] := xs then
      if let .code _ := x then pure () else return Data.map (fun r => f [r]) x
    return .code (f (← xs.mapM fun | .code r => return r | _ => B.say .structureValue at_ partText))
  | .fn _ gives, gs => return fun args => do joinVal at_ f gives (← gs.mapM (· args))

/-- One of several, chosen by a term: `f` is given what each would be. -/
def join (at_ : Option Place) (f : List Rough → Rough) (xs : List Any) : B Any :=
  match xs with
  | [] => B.bug at_ "a case without a clause"
  | x :: rest => return ⟨← joinVal at_ f x.shape (← (x :: rest).mapM (·.cast at_ x.shape))⟩

/-- The body with a name for a value. What is no term, or small, goes in itself. -/
def named (at_ : Option Place) (t : MTy) (x : Any) (body : Any → B Any) : B Any := do
  match x with
  | { shape := .data, val } => match val with
    | .code r =>
      if r.small then body x
      else
        let t ← B.ty at_ t
        let n ← B.fresh
        return (← body (code (.var n))).wrap (.let_ n t r)
    | _ => body x
  | _ => body x

def namedAll (at_ : Option Place) : List (MTy × Any) → (List Any → B Any) → B Any
  | [], body => body []
  | (t, x) :: rest, body => named at_ t x fun x => namedAll at_ rest fun xs => body (x :: xs)

/-- The function's body, and the variables it stands under. -/
def toBody (at_ : Option Place) (takes : List MTy) (f : Any) : B Body := do
  let tys ← every (B.ty at_) takes
  let ns := List.range' (← B.freshes tys.length) tys.length
  let body ← (← f.call at_ (ns.map fun n => code (.var n))).toCode at_
  return { params := ns.zip tys, body, at_ }

end Any

end Tazuna.Check
