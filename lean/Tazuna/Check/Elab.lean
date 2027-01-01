import Tazuna.Check.Match
import Tazuna.Check.World

/-! What each expression is: its type is found while it is walked, and what builds it once all types
are known comes back with it. So a function is walked twice, however often it is put in place: for what it uses, and
once that is known for what it is. -/

namespace Tazuna.Check

open Syntax (Span Expr Stmt Pattern TypeExpr Module Def)
open Core

/-! ## What is known of a function -/

/-- Where something is built. -/
structure Frame where
  /-- a type of the function that is walked, as it is here -/
  close : MTy → MTy
  /-- the author's file, or `none` in a package's -/
  own : Option String
  /-- what called this, where it is not the author's -/
  site : Option Place
  locals : Std.HashMap Nat Any := {}

def Frame.at (f : Frame) (s : Span) : Option Place := f.own.elim f.site fun p => some ⟨p, s⟩

/-- A function or a constant that has been walked. -/
structure Known where
  labels : List (Option String)
  /-- its holes and names stand for any type -/
  ty : MTy
  /-- given what those are, and where it is used -/
  build : (MTy → MTy) → Option Place → B Any

/-- What is known of a function of tazuna or of Gleam's library: what it is called with, and where. -/
abbrev Builtin := (takes : List MTy) → (gives : MTy) → Option Place → B Any

structure Env where
  world : World
  scope : Scope
  own : Option String
  known : Std.HashMap Name (Except Refusal Known)
  locals : List (String × Nat × MTy) := []
  /-- the names for types in what the function takes and gives, each of which may be any type -/
  anyTypes : List String := []

structure Walk where
  holes : Holes := {}
  findings : Array Finding := #[]
  next : Nat := 0
  uses : Array Name := #[]
  /-- fields of values whose type was not known yet: the value, the field, and what it is -/
  later : List (MTy × String × MTy × Span) := []
  /-- the other names for types in the function: each is one type, to be found -/
  oneType : List (String × MTy) := []
  /-- a pattern was refused, and what it names is not known -/
  lostNames : Bool := false

abbrev E := ReaderT Env (StateM Walk)

structure Elab where
  ty : MTy
  build : Frame → B Any

namespace E

def hole : E MTy := modifyGet fun s => let (t, h) := s.holes.fresh; (t, { s with holes := h })

def holes (n : Nat) : E (List MTy) := (List.range n).mapM fun _ => hole

def resolve (t : MTy) : E MTy := return (← get).holes.resolve t

/-- Something that has no meaning. The rest is still walked. -/
def say (kind : FindingKind) (at_ : Span) (message : String) : E Elab := do
  let place := (← read).own.map (⟨·, at_⟩)
  modify fun s => { s with findings := s.findings.push ⟨kind, place, message⟩ }
  return { ty := ← hole, build := fun _ => failure }

/-- One that was reported before. -/
def lost : E Elab := return { ty := ← hole, build := fun _ => failure }

def bug (at_ : Span) (what : String) : E Elab :=
  say .bug at_ s!"tazuna could not follow this: {what}. This is a fault of tazuna; please report it."

def unify (at_ : Span) (a b : MTy) : E Unit := do
  match (← get).holes.unify a b with
  | some h => modify fun s => { s with holes := h }
  | none => discard (bug at_ s!"`{(← resolve a).text}` and `{(← resolve b).text}` are not one type")

/-- The type with new holes for what stands for any type. -/
def instantiate (t : MTy) : E (MTy × List (MTy × MTy)) := do
  let news ← t.open_.mapM fun x => return (x, ← hole)
  let of (x : MTy) : MTy := (news.lookup x).elim x id
  return (t.map (fun n => of (.hole n)) (fun v => of (.var v)), news)

def annotated (t : TypeExpr) : E MTy := do
  let env ← read
  let t := written env.scope env.world.aliases t
  let news ← (t.open_.filterMap fun | .var v => some v | _ => none).mapM fun v => do
    if env.anyTypes.contains v then return (v, .var v)
    if v.startsWith "_" then return (v, ← hole)
    if let some t := (← get).oneType.lookup v then return (v, t)
    let t ← hole
    modify fun s => { s with oneType := (v, t) :: s.oneType }
    return (v, t)
  return t.map .hole fun v => (news.lookup v).elim (.var v) id

def ctorNamed (module : Option String) (n : String) : E (Option CtorInfo) := do
  let env ← read
  let name : Option Name := match module with
    | some m => some ⟨(env.scope.modules[m]?).elim m id, n⟩
    | none => env.scope.ctors[n]?
  return name.bind (env.world.ctors[·]?)

/-- A type's parameters, each with a hole. -/
def holesFor (c : CtorInfo) : E (List (String × MTy) × MTy) := do
  let news ← c.params.mapM fun p => return (p, ← hole)
  return (news, .con c.type (news.map (·.2)))

def newLocal : E Nat := modifyGet fun s => (s.next, { s with next := s.next + 1 })

end E

/-! ## Texts and numbers -/

/-- What Gleam reads in the text between two quotes. -/
def unescape (s : String) : Option String := go s.toList []
where
  hex (cs : List Char) : Option Nat := cs.foldlM (init := 0) fun n c =>
    if c.isDigit then some (n * 16 + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (n * 16 + (c.toNat - 'a'.toNat + 10))
    else if 'A' ≤ c ∧ c ≤ 'F' then some (n * 16 + (c.toNat - 'A'.toNat + 10))
    else none
  /-- within `\u{..}` where `code` is what was read of it, last digit first -/
  unicode (code : List Char) (done : List Char) : List Char → Option String
    | '}' :: cs => do outside ((Char.ofNat (← hex code.reverse)) :: done) cs
    | c :: cs => unicode (c :: code) done cs
    | [] => none
  outside (done : List Char) : List Char → Option String
    | [] => some (String.ofList done.reverse)
    | '\\' :: 'u' :: '{' :: cs => unicode [] done cs
    | '\\' :: 'n' :: cs => outside ('\n' :: done) cs
    | '\\' :: 'r' :: cs => outside ('\r' :: done) cs
    | '\\' :: 't' :: cs => outside ('\t' :: done) cs
    | '\\' :: 'f' :: cs => outside ('\x0c' :: done) cs
    | '\\' :: c :: cs => if c == '"' || c == '\\' then outside (c :: done) cs else none
    | c :: cs => outside (c :: done) cs
  go (cs done : List Char) : Option String := outside done cs

#guard unescape "a\\n\\\"\\\\\\u{1F600}" == some "a\n\"\\😀"

/-- `1_000`, `-1`, `0xFF`, `0o17`, `0b11`. -/
def readInt (s : String) : Option Int :=
  let digits (base : Nat) (cs : List Char) : Option Int := do
    if cs.isEmpty then none
    let n ← cs.foldlM (init := 0) fun n c => do
      let d := if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
      if d < base then some (n * base + d) else none
    return (n : Int)
  let whole : List Char → Option Int
    | '0' :: 'x' :: cs | '0' :: 'X' :: cs => digits 16 cs
    | '0' :: 'o' :: cs | '0' :: 'O' :: cs => digits 8 cs
    | '0' :: 'b' :: cs | '0' :: 'B' :: cs => digits 2 cs
    | cs => digits 10 cs
  match s.toList.filter (· != '_') with
  | '-' :: cs => (whole cs).map (- ·)
  | cs => whole cs

#guard ["1_000", "-7", "0xFf", "0o17", "0b11"].map readInt == [some 1000, some (-7), some 255, some 15, some 3]

def highText : String := "A text here has a character above U+2FFFF, which the solver has no text for. Write another."

/-! ## Values of custom types -/

/-- The type's constructors, where it has some. -/
def dataOf (at_ : Option Place) (t : MTy) : B (String × Ctors) := do
  match ← B.ty at_ t with
  | .data name cs => return (name, cs)
  | _ => B.bug at_ s!"`{t.text}` has no constructors"

def makeCtor (at_ : Option Place) (c : CtorInfo) (t : MTy) (args : List Any) : B Any := do
  if c.type == ⟨"gleam", "Bool"⟩ then return .code (.bool (c.k == 0))
  if c.order.contains none then
    B.say .structureValue at_ "A past is made here. Only what was sent and what happened is a past: take the one that the rule is given."
  let (name, cs) ← dataOf at_ t
  return .code (.con name cs c.k (← every (·.toCode at_) args))

/-- A field that every constructor of a type has, or that some have. -/
def fieldsAt (w : World) (type : Name) (label : String) : List (Option (Nat × MTy)) :=
  ((w.types[type]?).elim [] id).map fun c =>
    (c.fields.zipIdx.find? (·.1.1 == some label)).bind fun (f, i) => (c.order.idxOf? (some i)).map (·, f.2)

def readField (w : World) (at_ : Option Place) (t : MTy) (label : String) (x : Rough) : B Any := do
  let (name, cs) ← dataOf at_ t
  let places ← match t with
    | .con ⟨"gleam", _⟩ _ => pure [label.toNat?]
    | .con n _ => pure ((fieldsAt w n label).map (·.map (·.1)))
    | _ => pure []
  match places.mapM id with
  | some all =>
    let arms ← (all.zipIdx).mapM fun (i, k) => do
      let count := (cs.at? k).elim 0 (·.tys.length)
      let n ← B.freshes count
      return (List.range' n count, .var (n + i))
    return .code (.case name cs x arms)
  | none =>
    return .code (.field at_ label (places.zipIdx.filterMap fun (i, k) => i.map (k, ·)) x)

/-! ## Operators -/

private inductive Op where
  | ints (gives : MTy) (f : Rough → Rough → Rough)
  | bools (f : Rough → Rough → Rough)
  | same (f : Rough → Rough)
  | texts
  | float

private def opOf (op : String) : Op :=
  let two {t : Ty} (b : Bi [.int, .int] [] t) (x y : Rough) : Rough := .bi ⟨b⟩ [x, y] []
  match op with
  | "+" => .ints .int (two .add)
  | "-" => .ints .int (two .sub)
  | "*" => .ints .int (two .mul)
  | "/" => .ints .int (two .div)
  | "%" => .ints .int (two .mod)
  | "<" => .ints .bool (two .lt)
  | "<=" => .ints .bool (two .le)
  | ">" => .ints .bool fun x y => two .lt y x
  | ">=" => .ints .bool fun x y => two .le y x
  | "&&" => .bools .and
  | "||" => .bools .or
  | "==" => .same id
  | "!=" => .same .not
  | "<>" => .texts
  | _ => .float

private def floatText : String := "A Float has no exact meaning in a proof. Use an Int of the smallest unit, such as cents or \
  milliseconds."

/-- Two values and what is made of them. -/
private def both (at_ : Span) (x y : Elab) (gives : MTy) (f : Option Place → Rough → Rough → B Rough) : Elab where
  ty := gives
  build fr := do
    let xs ← every (fun (e : Elab) => do (← e.build fr).toCode (fr.at at_)) [x, y]
    match xs with
    | [a, b] => return .code (← f (fr.at at_) a b)
    | _ => failure

private def binary (at_ : Span) (op : String) (x y : Elab) : E Elab := do
  let ofType (t : MTy) := do E.unify at_ x.ty t; E.unify at_ y.ty t
  match opOf op with
  | .ints gives f => ofType .int; return both at_ x y gives fun _ a b => return f a b
  | .bools f => ofType .bool; return both at_ x y .bool fun _ a b => return f a b
  | .texts => ofType .string; return both at_ x y .string fun _ a b => return .bi ⟨.strAppend⟩ [a, b] []
  | .float => .say .float at_ floatText
  | .same f =>
    E.unify at_ x.ty y.ty
    return {
      ty := .bool
      build := fun fr => do
        let t := fr.close x.ty
        if let .fn .. := t then
          B.say .incomparable (fr.at at_) "Two functions are compared. No proof can tell whether two functions are the same: compare what they give."
        let ty ← B.ty (fr.at at_) t
        (both at_ x y .bool fun _ a b => return f (.eq ty a b)).build fr }

/-! ## Names and calls -/

/-- What a name of a module says, and the labels of what it takes. -/
abbrev Callee := Elab × List (Option String)

private def ofDef (at_ : Span) (n : Name) : E Callee := do
  modify fun s => { s with uses := s.uses.push n }
  match (← read).known[n]? with
  | some (.ok k) =>
    let (t, news) ← E.instantiate k.ty
    return ({ ty := t, build := fun fr => k.build (fun u =>
      let of (x : MTy) : MTy := (news.lookup x).elim x fr.close
      u.map (fun i => of (.hole i)) (fun v => of (.var v))) (fr.at at_) }, k.labels)
  | some (.error r) => return (← E.say r.kind at_ r.message, [])
  | none => return (← E.lost, [])

private def ofCtor (at_ : Span) (n : Name) : E Callee := do
  match (← read).world.ctors[n]? with
  | none => return (← E.bug at_ s!"there is no `{n.text}`", [])
  | some c =>
    let (news, t) ← E.holesFor c
    let put := MTy.map .hole fun v => (news.lookup v).elim (.var v) id
    let takes := c.fields.map fun f => put f.2
    if takes.isEmpty then return ({ ty := t, build := fun fr => makeCtor (fr.at at_) c (fr.close t) [] }, [])
    return ({ ty := .fn takes t, build := fun fr =>
      return .ofFn (fr.at at_) (takes.map fr.close) (fr.close t) (makeCtor (fr.at at_) c (fr.close t)) }, c.fields.map (·.1))

private def ofModuleName (at_ : Span) (n : Name) : E Callee :=
  if n.name.toList.head?.any (·.isUpper) then ofCtor at_ n else ofDef at_ n

/-- An argument as it was written, to be walked when its turn comes. -/
structure Arg where
  label : Option String := none
  walk : E Elab

/-- Where each argument goes: a label says it, and the others take what is left in their order. -/
private def placesOf (labels : List (Option String)) (args : List (Option String)) : List Nat :=
  let count := max labels.length args.length
  let labelled := args.map fun l => l.bind fun _ => labels.idxOf? l
  let free := (List.range count).filter fun i => !labelled.contains (some i)
  (labelled.foldl (fun (done, free) l => match l, free with
    | some i, free => (i :: done, free)
    | none, i :: free => (i :: done, free)
    | none, [] => (count :: done, [])) (([] : List Nat), free)).1.reverse

#guard placesOf [none, some "a", some "b"] [some "b", none, some "a"] == [2, 0, 1]
#guard placesOf [] [none, none] == [0, 1]

/-- The arguments in the order of the parameters. -/
private def inOrder {α : Type} (places : List Nat) (xs : List α) : List α :=
  (List.range xs.length).filterMap fun i => (places.zip xs).lookup i

private def call (at_ : Span) (f : Callee) (args : List Arg) : E Elab := do
  let places := placesOf f.2 (args.map (·.label))
  let (takes, gives) ← match ← E.resolve f.1.ty with
    | .fn takes gives => pure (takes, gives)
    | t =>
      let takes ← E.holes args.length
      let gives ← E.hole
      E.unify at_ t (.fn takes gives)
      pure (takes, gives)
  if takes.length != args.length then return ← E.bug at_ "a function is called with another number of arguments"
  let xs ← (args.zip places).mapM fun (a, i) => do
    let x ← a.walk
    if let some t := takes[i]? then E.unify at_ x.ty t
    return x
  let xs := inOrder places xs
  return { ty := gives, build := fun fr => do
    let f ← attempt (f.1.build fr)
    let xs ← every (fun (x : Elab) => x.build fr) xs
    match f with
    | some f => f.call (fr.at at_) xs
    | none => failure }

/-- The author's own list keeps its place: where events are wanted, it may have to be named. -/
private def listed (at_ : Span) (x : Elab) : Elab where
  ty := x.ty
  build fr := do
    let v ← x.build fr
    match fr.close x.ty, v with
    | .con ⟨"gleam", "List"⟩ _, { shape := .data, val := .code r } => return .code (.here (fr.at at_) r)
    | _, _ => return v

/-! ## Fields -/

/-- The type of a field, once the value's type is known. -/
private def fieldType (label : String) (t : MTy) : E (Option MTy) := do
  match t with
  | .con ⟨"gleam", _⟩ args => match label.toNat? with
    | some i => return args[i]?
    | none => return none
  | .con n args =>
    let w := (← read).world
    match (fieldsAt w n label).filterMap id |>.head?, (w.types[n]?).bind (·.head?) with
    | some (_, t), some c => return some (t.map .hole fun v => ((c.params.zip args).lookup v).elim (.var v) id)
    | _, _ => return none
  | _ => return none

private def isOpen : MTy → Bool
  | .hole _ => true
  | _ => false

private def field (at_ : Span) (x : Elab) (label : String) : E Elab := do
  let t ← E.resolve x.ty
  let gives ← if isOpen t then do
      let g ← E.hole
      modify fun s => { s with later := (t, label, g, at_) :: s.later }
      pure g
    else match ← fieldType label t with
      | some g => pure g
      | none => return ← E.bug at_ s!"`{t.text}` has no `{label}`"
  let w := (← read).world
  return { ty := gives, build := fun fr => do
    let v ← (← x.build fr).toCode (fr.at at_)
    readField w (fr.at at_) (fr.close x.ty) label v }

/-- Settles the fields whose value is of a known type by now; as often as there is one more to settle. -/
def settle : Nat → E Unit
  | 0 => return
  | n + 1 => do
    let waiting := (← get).later
    modify fun s => { s with later := [] }
    for (t, label, g, at_) in waiting do
      let t ← E.resolve t
      if isOpen t then modify fun s => { s with later := (t, label, g, at_) :: s.later }
      else match ← fieldType label t with
        | some u => E.unify at_ g u
        | none => discard (E.bug at_ s!"`{t.text}` has no `{label}`")
    settle n

/-! ## Patterns -/

/-- The names that a pattern binds, so far. -/
abbrev P := StateT (List (String × Nat × MTy)) E

private def bindName (at_ : Span) (name : String) (t : MTy) : P Nat := do
  match (← get).lookup name with
  | some (n, u) => E.unify at_ t u; return n
  | none =>
    let n ← E.newLocal
    modify ((name, n, t) :: ·)
    return n

private def sayP (kind : FindingKind) (at_ : Span) (message : String) : P (Frame → Pat) := do
  discard (E.say kind at_ message)
  modifyThe Walk ({ · with lostNames := true })
  return fun _ => .any

private def listText : String := "A list is taken apart here. How many items a list has shows only when the spec runs, so a \
  proof cannot follow them one by one. Ask of all items with `list.any`, `list.all` or `list.map`, or keep them in a \
  `Table` or a `Bag`. Only `[]` and `[_, ..]`, whether there is an item, can be told apart."

mutual

/-- The pattern for a value of this type, once types are known. -/
private def pattern (t : MTy) : Pattern → P (Frame → Pat)
  | .any _ => return fun _ => .any
  | .var a n => do let i ← bindName a n t; return fun _ => .bind i .any
  | .as a p n => do
    let p ← pattern t p
    let i ← bindName a n t
    return fun f => .bind i (p f)
  | .int a s => do
    E.unify a t .int
    match readInt s with
    | some n => return fun _ => .int n
    | none => sayP .bug a s!"`{s}` is no whole number"
  | .string a s => do
    E.unify a t .string
    match (unescape s).bind Gleam.Str.of? with
    | some s => return fun _ => .str s
    | none => sayP .highCodePoint a highText
  | .tuple a ps => do
    let ts ← E.holes ps.length
    E.unify a t (.tuple ts)
    let ps ← patterns ts ps
    return fun f => .ctor (f.close t) 0 (ps.map (· f))
  | .list a ps tail => do
    let item ← E.hole
    E.unify a t (.list item)
    let isAny : Pattern → Bool := fun | .any _ => true | _ => false
    match ps, tail with
    | [], none => return fun f => .empty (f.close item) true
    | [], some p => pattern t p
    | [.any _], some p => if isAny p then return fun f => .empty (f.close item) false else sayP .listPattern a listText
    | _, _ => sayP .listPattern a listText
  | .ctor a m n args _ => do
    match ← E.ctorNamed m n with
    | none => sayP .bug a s!"there is no `{n}`"
    | some c =>
      let (news, type) ← E.holesFor c
      E.unify a t type
      let tys := c.fields.map fun f => f.2.map .hole fun v => (news.lookup v).elim (.var v) id
      let places := placesOf (c.fields.map (·.1)) (args.map fun (x : Syntax.Field Pattern) => match x with | .item _ => none | .label _ l _ | .short _ l => some l)
      let ps ← fields (places.map fun i => (tys[i]?).elim MTy.nil id) args
      return fun f =>
        let at_ (i : Nat) : Pat := ((places.zip ps).lookup i).elim .any (· f)
        .ctor (f.close t) c.k (c.order.map fun o => o.elim .any at_)
  | .float a => sayP .float a floatText
  | .bits a => sayP .bitArray a "A bit array has no meaning in a spec. Hold the value as an Int, a String or a custom type."
  | .prefix a => sayP .stringPrefixPattern a "A text is taken apart here, which a proof cannot follow. Hold what the text says \
      as a custom type, such as `Email(user: String, domain: String)`, and match that."

private def patterns : List MTy → List Pattern → P (List (Frame → Pat))
  | t :: ts, p :: ps => return (← pattern t p) :: (← patterns ts ps)
  | _, _ => return []

private def fields : List MTy → List (Syntax.Field Pattern) → P (List (Frame → Pat))
  | t :: ts, .item p :: ps | t :: ts, .label _ _ p :: ps => return (← pattern t p) :: (← fields ts ps)
  | t :: ts, .short a l :: ps => do let i ← bindName a l t; return (fun _ => .bind i .any) :: (← fields ts ps)
  | _, _ => return []

end

private def withLocals {α : Type} (names : List (String × Nat × MTy)) (x : E α) : E α :=
  withReader (fun e => { e with locals := names ++ e.locals }) x

private def Frame.give (f : Frame) (xs : List (Nat × Any)) : Frame := { f with locals := f.locals.insertMany xs }

/-- A function of these, whose arguments get a name before the body reads them. -/
private def lambda (at_ : Span) (takes : List (Nat × MTy)) (body : Elab) : Elab where
  ty := .fn (takes.map (·.2)) body.ty
  build fr :=
    let tys := takes.map fun t => fr.close t.2
    return .ofFn (fr.at at_) tys (fr.close body.ty) fun xs =>
      Any.namedAll (fr.at at_) (tys.zip xs) fun xs => body.build (fr.give ((takes.map (·.1)).zip xs))

/-- One clause, walked. -/
private structure Case where
  rows : List (List (Frame → Pat))
  binds : List (Nat × MTy)
  guard : Option Elab
  body : Elab

private def caseOf (at_ : Span) (subjects : List Elab) (gives : MTy) (clauses : List Case) : Elab where
  ty := gives
  build fr := do
    let xs ← every (fun (x : Elab) => return (fr.close x.ty, ← x.build fr)) subjects
    let within (c : Case) (x : Elab) (locals : Nat → Option Any) : B Any :=
      x.build (fr.give (c.binds.filterMap fun b => (locals b.1).map (b.1, ·)))
    matchOn (fr.at at_) xs (clauses.map fun c => {
      rows := c.rows.map (·.map (· fr))
      binds := c.binds.map fun b => (b.1, fr.close b.2)
      guard := c.guard.map (within c)
      body := within c c.body })

/-- A pattern that takes anything, by the name it gives. -/
private def nameOnly : Pattern → Option (Option String)
  | .any _ => some none
  | .var _ n => some (some n)
  | _ => none

/-- With a function's parameters named, and their patterns matched in front of the body. -/
private def underParams (at_ : Span) (takes : List (Pattern × Option TypeExpr)) (body : E Elab) : E Elab := do
  let ps ← takes.mapM fun (p, t) => do
    let t ← match t with | some t => E.annotated t | none => E.hole
    let i ← E.newLocal
    return (p, i, t)
  let names := ps.filterMap fun (p, i, t) => match nameOnly p with | some (some n) => some (n, i, t) | _ => none
  let apart := ps.filter fun (p, _, _) => (nameOnly p).isNone
  let body ← if apart.isEmpty then withLocals names body else do
    let (pats, binds) ← (patterns (apart.map (·.2.2)) (apart.map (·.1))).run []
    let x ← withLocals (binds ++ names) body
    let subjects := apart.map fun (_, i, t) => ({ ty := t, build := fun fr => (fr.locals[i]?).elim failure pure } : Elab)
    pure (caseOf at_ subjects x.ty [{ rows := [pats], binds := binds.map (·.2), guard := none, body := x }])
  return lambda at_ (ps.map (·.2)) body

/-! ## Expressions -/

private def simple (t : MTy) (r : Rough) : Elab := { ty := t, build := fun _ => return .code r }

private def isPartType : MTy → Bool
  | .con n _ => isPart n
  | _ => false

private def nameOf (at_ : Span) (n : String) : E Callee := do
  let env ← read
  match env.locals.lookup n with
  | some (i, t) => return (listed at_ { ty := t, build := fun fr => (fr.locals[i]?).elim failure pure }, [])
  | none => match env.scope.values[n]?, env.scope.ctors[n]? with
    | some n, _ => ofDef at_ n
    | none, some n => ofCtor at_ n
    | none, none =>
      if (← get).lostNames then return (← E.lost, [])
      return (← E.bug at_ s!"there is no `{n}`", [])

/-- `m.label`, where `m` is a value or a module. A value that has the field hides the module, and one
that has not does not. -/
private def fieldOfName (at_ m_ : Span) (m label : String) : E Callee := do
  let env ← read
  let ofModule : Option Name := (env.scope.modules[m]?).map (⟨·, label⟩)
  let isCtor := label.toList.head?.any (·.isUpper)
  let ofValue : E Callee := do return (listed at_ (← field at_ (← nameOf m_ m).1 label), [])
  match env.locals.lookup m, ofModule with
  | some (_, t), some n =>
    if (isCtor || env.world.defs.contains n) && (← fieldType label (← E.resolve t)).isNone then ofModuleName at_ n
    else ofValue
  | none, some n => ofModuleName at_ n
  | _, none => ofValue

mutual

private def expr (e : Expr) : E Elab := do
  match e with
  | .int a s => match readInt s with
    | some n => return simple .int (.int n)
    | none => .bug a s!"`{s}` is no whole number"
  | .string a s => match (unescape s).bind Gleam.Str.of? with
    | some s => return simple .string (.str s)
    | none => .say .highCodePoint a highText
  | .float a => .say .float a floatText
  | .bits a => .say .bitArray a "A bit array has no meaning in a spec. Hold the value as an Int, a String or a custom type."
  | .panic a => .say .panic a "`panic` gives no value, so there is nothing to prove of what follows. Give an answer for this \
      case too, such as an `Error` with a refusal of its own."
  | .todo a => .say .todo a "`todo` gives no value. Write this part before it is proved."
  | .echo a => .say .echo a "`echo` prints, and a spec does nothing but give a value. Take it away."
  | .var a n => return (← nameOf a n).1
  | .field a (.var b m) label => return (← fieldOfName a b m label).1
  | .field a x label => return listed a (← field a (← expr x) label)
  | .index a x n => return listed a (← field a (← expr x) (toString n))
  | .negate a x => do
    let x ← expr x
    E.unify a x.ty .int
    return both a (simple .int (.int 0)) x .int fun _ x y => return .bi ⟨.sub⟩ [x, y] []
  | .not a x => do
    let x ← expr x
    E.unify a x.ty .bool
    return { ty := .bool, build := fun fr => return .code (.not (← (← x.build fr).toCode (fr.at a))) }
  | .block a xs => stmts a xs
  | .tuple a xs => do
    let xs ← exprs xs
    let t := MTy.tuple (xs.map (·.ty))
    return { ty := t, build := fun fr => do
      let args ← every (fun (x : Elab) => do (← x.build fr).toCode (fr.at a)) xs
      let (name, cs) ← dataOf (fr.at a) (fr.close t)
      return .code (.con name cs 0 args) }
  | .list a xs rest => do
    let item ← E.hole
    let xs ← exprs xs
    for x in xs do E.unify a x.ty item
    let rest ← match rest with
      | some r => do let r ← expr r; E.unify a r.ty (.list item); pure (some r)
      | none => pure none
    return { ty := .list item, build := fun fr => do
      let at_ := fr.at a
      let t := fr.close item
      if isPartType t then
        let xs ← xs.mapM fun x => B.orLost do (← x.build fr).toData at_
        let rest ← rest.mapM (·.build fr)
        let rest ← match rest with
          | some r => some <$> r.toData at_
          | none => pure none
        match rest with
        | none => return .data (.parts xs)
        | some (.parts ys) => return .data (.parts (xs ++ ys))
        | some _ => B.say .structureValue at_ Any.partText
      let xs ← every (fun (x : Elab) => x.build fr) xs
      let rest ← rest.mapM (·.build fr)
      let t ← B.ty at_ t
      let xs ← every (·.toCode at_) xs
      let rest ← rest.elim (pure (.listNil t)) (·.toCode at_)
      return .code (xs.foldr (.listCons t) rest) }
  | .fn a takes gives body =>
    underParams a (takes.map fun (n, t) => (if n.startsWith "_" then .any a else .var a n, t)) do
      let x ← stmts a body
      if let some t := gives then E.unify a x.ty (← E.annotated t)
      return x
  | .update a m n record fs => do
    match ← E.ctorNamed m n with
    | none => .bug a s!"there is no `{n}`"
    | some c =>
      let (olds, old) ← E.holesFor c
      let (news, new) ← E.holesFor c
      let put (ps : List (String × MTy)) := MTy.map .hole fun v => (ps.lookup v).elim (.var v) id
      let r ← expr record
      E.unify a r.ty old
      let given ← updates fs
      for (l, t) in c.fields do
        match l.bind fun l => given.lookup l with
        | some x => E.unify a x.ty (put news t)
        | none => E.unify a (put olds t) (put news t)
      let w := (← read).world
      return { ty := new, build := fun fr => do
        let at_ := fr.at a
        let v ← r.build fr
        let given ← every (fun (l, (x : Elab)) => return (l, ← x.build fr)) given
        Any.named at_ (fr.close old) v fun v => do
          let v ← v.toCode at_
          let args ← every (fun (l, _) => match l.bind fun l => given.lookup l, l with
            | some x, _ => return x
            | none, some l => readField w at_ (fr.close old) l v
            | none, none => B.bug at_ "a field without a label is copied") c.fields
          makeCtor at_ c (fr.close new) args }
  | .call a f args => do
    let f ← callee f
    return listed a (← call a f (← fieldArgs args))
  | .capture a label f before after => do
    let f ← callee f
    let i ← E.newLocal
    let t ← E.hole
    let hole : Arg := { label, walk := return { ty := t, build := fun fr => (fr.locals[i]?).elim failure pure } }
    return lambda a [(i, t)] (← call a f ((← fieldArgs before) ++ hole :: (← fieldArgs after)))
  | .case a xs cs => do
    let xs ← exprs xs
    let gives ← E.hole
    let cs ← clauses a (xs.map (·.ty)) gives cs
    return caseOf a xs gives cs
  | .binary a op x y => do
    let before := (← get).findings.size
    let x ← expr x
    if op != "|>" then
      let y ← expr y
      -- of an operator of Floats and its two Floats, one is enough to say
      if let .float := opOf op then modify fun s =>
        { s with findings := s.findings.take before ++ (s.findings.drop before).filter (·.kind != .float) }
      return ← binary a op x y
    let first : Arg := { walk := return x }
    match y with
    | .call b f args => do
      let f ← callee f
      let args ← fieldArgs args
      -- `x |> f(y)` is `f(x, y)`, or `f(y)(x)` where `f` takes one argument less
      match ← E.resolve f.1.ty with
      | .fn takes _ =>
        if takes.length == args.length then return listed a (← call a (← call b f args, []) [first])
        else return listed a (← call a f (first :: args))
      | _ => return listed a (← call a f (first :: args))
    | y => return listed a (← call a (← callee y) [first])
termination_by (sizeOf e, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by simp_wf; try omega)

/-- An expression with the labels of what it takes. -/
private def callee (e : Expr) : E Callee := do
  match e with
  | .var a n => nameOf a n
  | .field a (.var b m) label => fieldOfName a b m label
  | e => return (← expr e, [])
termination_by (sizeOf e, 1)
decreasing_by all_goals exact Prod.Lex.right _ (by omega)

private def exprs (es : List Expr) : E (List Elab) := do
  match es with
  | [] => return []
  | x :: xs => return (← expr x) :: (← exprs xs)
termination_by (sizeOf es, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by simp_wf; try omega)

private def fieldArgs (es : List (Syntax.Field Expr)) : E (List Arg) := do
  match es with
  | [] => return []
  | .item x :: xs => return { walk := expr x } :: (← fieldArgs xs)
  | .label _ l x :: xs => return { label := some l, walk := expr x } :: (← fieldArgs xs)
  | .short a l :: xs => return { label := some l, walk := return (← nameOf a l).1 } :: (← fieldArgs xs)
termination_by (sizeOf es, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by simp_wf; try omega)

private def updates (fs : List (String × Option Expr)) : E (List (String × Elab)) := do
  match fs with
  | [] => return []
  | (l, some x) :: xs => return (l, ← expr x) :: (← updates xs)
  | (l, none) :: xs => return (l, (← nameOf default l).1) :: (← updates xs)
termination_by (sizeOf fs, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by simp_wf; try omega)

private def clauses (at_ : Span) (ts : List MTy) (gives : MTy) (cs : List Syntax.Clause) : E (List Case) := do
  match cs with
  | [] => return []
  | .mk rows guard body :: rest => do
    let (rows, names) ← (rows.mapM (patterns ts)).run []
    let c ← withLocals names do
      let guard ← match guard with
        | some g => do let g ← expr g; E.unify at_ g.ty .bool; pure (some g)
        | none => pure none
      let body ← expr body
      E.unify at_ body.ty gives
      return ({ rows, binds := names.map (·.2), guard, body } : Case)
    return c :: (← clauses at_ ts gives rest)
termination_by (sizeOf cs, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by simp_wf; try omega)

private def stmts (at_ : Span) (ss : List Stmt) : E Elab := do
  match ss with
  | [] => .bug at_ "a block without a value"
  | [.do x] => expr x
  | .do x :: rest => do
    -- what it gives is not used, but what it says may have no meaning
    let x ← expr x
    let y ← stmts at_ rest
    return { y with build := fun fr => do
      match ← attempt (x.build fr) with
      | some _ => y.build fr
      | none => failure }
  | .let a p t x :: rest => do
    let x ← expr x
    if let some t := t then E.unify a x.ty (← E.annotated t)
    match nameOnly p with
    | some name =>
      let i ← E.newLocal
      let y ← match rest with
        | [] => pure x
        | rest => withLocals (name.elim [] fun n => [(n, i, x.ty)]) (stmts at_ rest)
      return { ty := y.ty, build := fun fr => do
        let v ← x.build fr
        Any.named (fr.at a) (fr.close x.ty) v fun v => y.build (fr.give [(i, v)]) }
    | none =>
      let (p, names) ← (pattern x.ty p).run []
      let y ← match rest with
        | [] => pure x
        | rest => withLocals names (stmts at_ rest)
      return caseOf a [x] y.ty [{ rows := [[p]], binds := names.map (·.2), guard := none, body := y }]
  | .use a takes f :: rest => do
    let last : Arg := { walk := underParams a takes (stmts at_ rest) }
    match f with
    | .call b f args => do
      let f ← callee f
      return listed b (← call b f ((← fieldArgs args) ++ [last]))
    | f => return listed a (← call a (← callee f) [last])
  | .letAssert a :: _ => .say .letAssert a "`let assert` stops the program where the pattern does not match, and a spec never \
      stops. Use `case`, and give an answer for the other values too."
  | .assert a :: _ => .say .assert a "`assert` stops the program where it is not true, and a spec never stops. Write what must \
      hold as a rule."
termination_by (sizeOf ss, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by simp_wf; try omega)

end

/-- What a function or a constant is, and all that it uses. `n` is its name. -/
def walkDef (env : Env) (n : Name) (d : Def) : Known × Walk :=
  let walk : E Elab := do
    let body ← if d.isConstant then stmts d.at_ d.body else
      underParams d.at_ (d.takes.map fun p => (if p.name.startsWith "_" then .any d.at_ else .var d.at_ p.name, p.ty)) do
        let x ← stmts d.at_ d.body
        if let some t := d.gives then E.unify d.at_ x.ty (← E.annotated t)
        return x
    if d.isConstant then if let some t := d.gives then E.unify d.at_ body.ty (← E.annotated t)
    settle ((← get).later.length + 1)
    if let (_, l, _, a) :: _ := (← get).later then
      discard (E.say .annotationNeeded a s!"What has the field `{l}` here is not said anywhere before. Write the type of the parameter.")
    return body
  let says := (d.takes.filterMap (·.ty) ++ d.gives.toList).flatMap fun t => (written env.scope env.world.aliases t).open_
  let anyTypes := says.filterMap fun | .var v => if v.startsWith "_" then none else some v | _ => none
  let (x, s) := (walk.run { env with anyTypes }).run {}
  let resolve := s.holes.resolve
  ({ labels := d.takes.map (·.label), ty := resolve x.ty
     build := fun close site => do
      let fr : Frame := { close := fun t => close (resolve t), own := env.own, site }
      let v ← x.build fr
      if env.own.isNone then return v
      return nameIn (d.takes.isEmpty) v }, s)
where
  /-- A part is named by the function that gives it to the list where it belongs. -/
  nameData (bare : Bool) : Data → Data
    | .named a _ x => .named a (some n) x
    | .topic none a => .topic (if bare then some n else none) a
    | x => x
  nameVal (bare : Bool) : (s : Shape) → Val s → Val s
    | .data, x => nameData bare x
    | .fn _ gives, f => fun xs => return nameVal bare gives (← f xs)
  nameIn (bare : Bool) (x : Any) : Any := ⟨nameVal bare x.shape x.val⟩

end Tazuna.Check
