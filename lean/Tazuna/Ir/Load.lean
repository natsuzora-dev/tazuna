import Tazuna.Ir.Elab
import Tazuna.Ir.Content

/-! Loading a whole IR: the type table, every global's signature, the check that no global depends on itself (through
calls, constants or function values alike), elaboration in dependency order, and the root's type. -/

namespace Tazuna.Ir.Load

open Surface (SurfaceTy At)
open Elab

inductive Body where
  | fn (params : List (Option String × String × SurfaceTy)) (ret : SurfaceTy) (body : Surface.Expr)
  | const (ty : SurfaceTy) (value : Surface.Expr)

structure Global where
  name : String
  pos : At
  sig : Sig
  body : Body

def moduleOf (name : String) : String := ".".intercalate (name.splitOn ".").dropLast

-- An argument or clause without an expression references nothing.
set_option linter.tazuna.silentDefault false in
/-- Every global reference in an expression, with its position and type arguments. -/
partial def refs : Surface.Expr → List (String × At × List (String × SurfaceTy))
  | .mk pos _ node =>
    let args (as : List Surface.Arg) := as.flatMap fun | .mk _ _ v => (v.map refs).getD []
    match node with
    | .int _ | .str _ | .var _ => []
    | .ref n targs => [(n, pos, targs)]
    | .ctor _ _ as => args as
    | .field e _ | .index e _ | .un _ e => refs e
    | .update _ _ e fs => refs e ++ args fs
    | .call f as => refs f ++ args as
    | .capture _ f bs as => refs f ++ args bs ++ args as
    | .pipe l r | .bin _ l r => refs l ++ refs r
    | .lam _ _ b => refs b
    | .block stmts => stmts.flatMap fun
      | .let_ _ _ _ v | .expr v => refs v
      | .use _ _ c => refs c
    | .case ss cs => ss.flatMap refs ++ cs.flatMap fun
      | .mk _ g b => (g.map refs).getD [] ++ refs b
    | .list es | .tuple es => es.flatMap refs

/-- The references to other globals; built-ins are not globals. -/
def Global.refs (g : Global) : List (String × At × List (String × SurfaceTy)) :=
  (match g.body with
    | .fn _ _ b => Load.refs b
    | .const _ v => Load.refs v).filter fun (n, _, _) => (Prim.byName? n).isNone

/-- Elaboration's state, from the definitions `base` on: what it has added keeps `base` as its prefix. -/
structure LoadState (T : List TypeDecl) {G0 : List Ty} (base : Defs G0) where
  G : List Ty
  defs : Defs G
  pre : Defs.Prefix base defs
  /-- Each elaborated instance: global name and type arguments, position from the bottom of `G`, type. -/
  done : List ((String × List Ty) × Nat × Ty)
  /-- Each definition's content term, oldest first, with types and variants by index and what it reads in place
  (`Content.inlined`), from which a later definition's sites get their digests. -/
  content : Array Content.ContentTerm

def LoadState.glob {T : List TypeDecl} {G0 : List Ty} {base : Defs G0} (st : LoadState T base) (n : String) (args : List Ty) : Option ((t : Ty) × Var st.G t) :=
  match st.done.find? fun ((m, a), _) => m == n && (Ty.sames a args).isSome with
  | some (_, k, t) => (Var.at? st.G (st.G.length - 1 - k) t).map fun v => ⟨t, v⟩
  | none => none

abbrev LoadM (T : List TypeDecl) {G0 : List Ty} (base : Defs G0) := StateT (LoadState T base) (Except LoadError)

structure LoadContext where
  sources : List (String × String)
  globals : List Global

def LoadContext.file (c : LoadContext) (global : String) : Option String := c.sources.lookup (moduleOf global)

def inGlobal {α T} {G0 : List Ty} {base : Defs G0} (c : LoadContext) (g : String) (e : E α) : LoadM T base α :=
  match e with
  | .ok a => pure a
  | .error f => throw ⟨c.file g, f.pos, s!"{g}: {f.message}", f.restricted⟩

-- `Content.collect` lists every site of a body, so the empty digest is never read.
set_option linter.tazuna.silentDefault false in
/-- Elaborates `g` at the type arguments `args`, after every instance its body refers to. Terminates because the
references are acyclic (checked before). -/
partial def demand {T : List TypeDecl} {G0 : List Ty} {base : Defs G0} (c : LoadContext) (name : String) (args : List Ty) :
    LoadM T base Unit := do
  if ((← get).glob name args).isSome then return
  let some g := c.globals.find? (·.name == name) | throw ⟨none, none, s!"internal: unknown global {name}", none⟩
  let σ := g.sig.tvars.zip args
  for (n, pos, targs) in g.refs do
    let some h := c.globals.find? (·.name == n) | throw ⟨c.file g.name, some pos, s!"{g.name}: unknown global {n}", none⟩
    let args' ← inGlobal c g.name <| h.sig.tvars.mapM fun v => match targs.lookup v with
      | some t => match toTy T σ t with | .ok t => pure t | .error e => fail pos e
      | none => fail pos s!"{n} needs the type argument {v}"
    demand c n args'
  let st ← get
  let owner := if args.isEmpty then name else s!"{name}({", ".intercalate (args.map (showTy T))})"
  let key (p : At) : Nat := p.line * 2 ^ 32 + p.col
  let ⟨t, body⟩ ← (inGlobal c g.name do
    let cx : ElabContext T st.G :=
      { site := fun p => ⟨owner, key p, ""⟩, σ, sigs := c.globals.map fun g => (g.name, g.sig), glob := st.glob }
    let ty (s : SurfaceTy) : E Ty := match toTy T σ s with | .ok t => pure t | .error e => fail g.pos e
    match g.body with
    | .fn params ret b =>
      let tys ← params.mapM fun (_, _, s) => ty s
      let rt ← ty ret
      let pl : Scope := (params.map (·.2.1)).zip tys
      let ⟨bt, be⟩ ← elabExpr cx pl b
      let be ← coerce cx b.pos rt bt be
      let be ← castList (F := fun Γ => Expr st.G Γ rt) g.pos be (b := tys ++ [])
      pure (⟨.fn tys rt, .lam be⟩ : (t : Ty) × Expr st.G [] t)
    | .const s v =>
      let want ← ty s
      let ⟨vt, ve⟩ ← elabExpr cx [] v
      pure ⟨want, ← coerce cx v.pos want vt ve⟩ : LoadM T base ((t : Ty) × Expr st.G [] t))
  -- A site's ordinal is its rank among the instance's sites by where the source writes them. Elaboration names each
  -- site by its position first; the kept functions the body holds are then numbered in the order it holds them, so a
  -- source elaborated more than once (each alternative of a clause elaborates the clause's body) gives sites of their
  -- own, which rank among themselves in that order.
  let keys := (Id.run ((body.mapSitesM (m := StateM (Array Nat)) fun s => do
    modify (·.push s.ordinal); pure s) |>.run #[])).2
  let ranked := (keys.toList.zipIdx.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)).map (·.2)
  let body := Id.run ((body.mapSitesM (m := StateM Nat) fun _ => do
    let i ← modifyGet fun i => (i, i + 1)
    pure ⟨owner, ranked.idxOf i + 1, ""⟩) |>.run' 0)
  -- Each site's digest, as `Content.sites` gives it for the whole program: a site's content reads only its global and
  -- the definitions before it.
  let raw := Content.ofExpr [] body
  let digests := (Content.collect raw).map fun x => let (s, i) := Content.info st.content x; (s.ordinal, i.digest)
  let body := Id.run (body.mapSitesM (m := Id) fun s => pure { s with digest := (digests.lookup s.ordinal).getD "" })
  let next : LoadState T base :=
    { G := t :: st.G, defs := .snoc st.defs t body, pre := Defs.Prefix.snoc st.pre t body,
      done := ((name, args), st.G.length, t) :: st.done,
      content := st.content.push (Content.reduce 10000 (Content.inline st.content raw)) }
  set next

/-- Finds a global that depends on itself, reporting the reference that closes the cycle. -/
partial def findCycle (c : LoadContext) : Except LoadError Unit := do
  let rec visit (path : List String) (finished : List String) (g : Global) : Except LoadError (List String) := do
    if finished.contains g.name then return finished
    let mut finished := finished
    for (n, pos, _) in g.refs do
      if n == g.name || path.contains n then
        let cycle := (path.reverse.dropWhile (· != n)) ++ [g.name, n]
        throw ⟨c.file g.name, some pos, s!"{g.name}: {n} depends on itself: {" -> ".intercalate cycle}", none⟩
      let some h := c.globals.find? (·.name == n) | throw ⟨c.file g.name, some pos, s!"{g.name}: unknown global {n}", none⟩
      finished ← visit (g.name :: path) finished h
    return g.name :: finished
  discard <| c.globals.foldlM (fun finished g => visit [] finished g) []

/-- The user types a field type names, after alias expansion. -/
partial def namedTypes : SurfaceTy → List String
  | .con n args => n :: args.flatMap namedTypes
  | .fn ps r => ps.flatMap namedTypes ++ namedTypes r
  | .tuple ts => ts.flatMap namedTypes
  | .var _ | .hole _ => []

/-- The user types, each with its fields' types expanded. A type is elaborated after every type its fields name, so a
type that refers to itself, directly or through others, is refused: its values would be infinite trees. -/
def userTypes (fileOf : String → Option String) (types : List Surface.TypeDef) (aliases : List Surface.AliasDef) :
    Except LoadError (List TypeDecl) := do
  let names := prelude.map (·.name) ++ types.map (·.name) ++ aliases.map (·.name)
  if let some n := nodup names then throw ⟨none, none, s!"type {n} is declared twice or is built in", none⟩
  let err (t : Surface.TypeDef) (msg : String) : LoadError := ⟨fileOf t.name, some t.pos, s!"{t.name}: {msg}", none⟩
  let deps (t : Surface.TypeDef) : List String :=
    (t.variants.flatMap fun (_, fs) => fs.flatMap fun (_, s) => namedTypes s).filter fun n => types.any (·.name == n)
  -- Depth-first: `path` holds the types being visited, so meeting one again closes a cycle.
  let rec visit (fuel : Nat) (path : List String) (order : List String) (n : String) :
      Except LoadError (List String) := do
    let some t := types.find? (·.name == n) | return order
    if order.contains n then return order
    if path.contains n then
      throw (err t s!"refers to itself: {" -> ".intercalate ((path.reverse.dropWhile (· != n)) ++ [n])}")
    match fuel with
    | 0 => throw (err t "internal: the type nesting is deeper than the number of types")
    | fuel + 1 =>
      let order ← (deps t).foldlM (visit fuel (n :: path)) order
      return order ++ [n]
  let order ← types.foldlM (fun o t => visit (types.length + 1) [] o t.name) []
  let shells : List TypeDecl := prelude ++ types.map fun t => { name := t.name, params := t.params, variants := [] }
  let filled ← order.foldlM (init := shells) fun T n => do
    let some t := types.find? (·.name == n) | throw ⟨none, none, s!"internal: type {n}", none⟩
    let some i := T.findIdx? (·.name == n) | throw ⟨none, none, s!"internal: type {n}", none⟩
    if builtinName t.name || ownedByTazuna t.name then throw (err t "this type belongs to Lean")
    if let some p := nodup t.params then throw (err t s!"type parameter {p} is declared twice")
    if let some v := nodup (t.variants.map (·.1)) then throw (err t s!"variant {v} is declared twice")
    -- Gleam's naming rules give each variant its own atom; the canonical order (`Ty.ordered`) rests on it.
    if let some a := nodup (t.variants.map (atomName ·.1)) then
      throw (err t s!"two variants have the Erlang atom {a}")
    let σ := t.params.zipIdx.map fun (p, k) => (p, Ty.param k)
    let variants ← t.variants.mapM fun (v, fields) => do
      if let some l := nodup (fields.filterMap (·.1)) then throw (err t s!"{v} has the label {l} twice")
      let fields ← fields.mapM fun (l, s) => match toTy T σ s with
        | .ok ty => pure ({ label := l, ty } : Field)
        | .error e => throw (err t e)
      pure ({ name := v, fields } : Variant)
    pure (T.set i { name := t.name, params := t.params, variants })
  return filled.drop prelude.length

/-- Every alias must stand for a type, even one nothing uses: its parameters distinct, its body's type variables among
them, and its expansion free of cycles and well formed. -/
def checkAliases (fileOf : String → Option String) (T : List TypeDecl) (aliases : List Surface.AliasDef) :
    Except LoadError Unit :=
  aliases.forM fun a => do
    let err (msg : String) : LoadError := ⟨fileOf a.name, some a.pos, s!"{a.name}: {msg}", none⟩
    if builtinName a.name || ownedByTazuna a.name then throw (err "this type belongs to Lean")
    if let some p := nodup a.params then throw (err s!"type parameter {p} is declared twice")
    if let some v := (tvarsOf [] a.ty).find? (!a.params.contains ·) then throw (err s!"unbound type variable {v}")
    let body ← match Surface.expandAliases aliases [a.name] a.ty with
      | .ok t => pure t
      | .error e => throw (err e)
    match toTy T (a.params.zipIdx.map fun (p, k) => (p, Ty.param k)) body with
    | .ok _ => pure ()
    | .error e => throw (err e)

def globalsOf (fileOf : String → Option String) (p : Surface.Program) : Except LoadError (List Global) := do
  let fns ← p.functions.mapM fun f => do
    let labels := f.params.map (·.1)
    if let some l := nodup (labels.filterMap id) then throw ⟨fileOf f.name, some f.pos, s!"{f.name}: label {l} is declared twice", none⟩
    let ty := SurfaceTy.fn (f.params.map (·.2.2)) f.ret
    pure { name := f.name, pos := f.pos, sig := { tvars := tvarsOf [] ty, labels := some labels, ty },
           body := .fn f.params f.ret f.body : Global }
  let consts ← p.constants.mapM fun c => do
    unless (tvarsOf [] c.ty).isEmpty do throw ⟨fileOf c.name, some c.pos, s!"{c.name}: a constant's type has type variables", none⟩
    pure { name := c.name, pos := c.pos, sig := { tvars := [], labels := none, ty := c.ty }, body := .const c.ty c.value }
  let all := fns ++ consts
  if let some n := nodup (all.map (·.name)) then throw ⟨none, none, s!"global {n} is defined twice", none⟩
  return all

/-- The program the IR holds, its declarations by name: Gleam gives top-level declarations no order, so nothing the
engine prints or asks depends on the order the source writes them in. -/
def read (j : Lean.Json) : Except LoadError Surface.Program :=
  match Surface.readProgram (builtinAliases.map (·.1)) j with
  | .ok p => pure { p with
      types := p.types.mergeSort (·.name ≤ ·.name), aliases := p.aliases.mergeSort (·.name ≤ ·.name),
      functions := p.functions.mergeSort (·.name ≤ ·.name), constants := p.constants.mergeSort (·.name ≤ ·.name) }
  | .error e => throw ⟨none, e.pos, match e.global with | some g => s!"{g}: {e.message}" | none => e.message, none⟩

/-- The model functions of the root module, by their names in it: functions that take nothing and return a
`tazuna.Model`. -/
def models (j : Lean.Json) : Except LoadError (List String) := do
  let p ← read j
  let module := moduleOf p.root
  return p.functions.filterMap fun f =>
    match f.params, f.ret with
    | [], .con "tazuna.Model" [] => if moduleOf f.name == module then (f.name.splitOn ".").getLast? else none
    | _, _ => none

/-- A program's types and globals, checked: what loading reads before it elaborates a root. -/
structure Prepared where
  T : List TypeDecl
  c : LoadContext

def one {α : Type} (e : Except LoadError α) : Except (List LoadError) α := e.mapError ([·])

/-- Whether two errors say the same thing at the same place: a global that uses a refused one meets its error again. -/
def _root_.Tazuna.Ir.Elab.LoadError.same (a b : LoadError) : Bool :=
  a.file == b.file && a.pos == b.pos && a.message == b.message

/-- Whether `a` prints before `b`: by file, line and column, as tsc and rustc order their errors, one without a file
or a position after those with one. -/
def _root_.Tazuna.Ir.Elab.LoadError.before (a b : LoadError) : Bool :=
  let noneLast {α : Type} [Ord α] : Option α → Option α → Ordering
    | some x, some y => compare x y
    | some _, none => .lt
    | none, some _ => .gt
    | none, none => .eq
  (noneLast a.file b.file |>.then (noneLast (a.pos.map (·.line)) (b.pos.map (·.line)))
    |>.then (noneLast (a.pos.map (·.col)) (b.pos.map (·.col)))) != .gt

def LoadState.empty {T : List TypeDecl} : LoadState T Defs.nil := { G := [], defs := .nil, pre := .refl, done := [], content := #[] }

/-- Checks the types, the aliases and the globals of `p`, that no global depends on itself and that
`root` is a global. Every global is elaborated at its own type variables so that unused code is checked too, but a
program holds only its roots and the instances they demand: a copy at type variables never runs, and its kept functions
and handles would give the pending table and the layout types that have no value.

Each global is elaborated on its own, from the state the ones before it left, so an error stops only that global's
elaboration: every global's first error is reported, each once, by file, line and column (`LoadError.before`), as a
compiler reports each definition's errors and goes on to the next. -/
def prepare (p : Surface.Program) (root : String) : Except (List LoadError) Prepared := do
  let fileOf (g : String) := p.sources.lookup (moduleOf g)
  let user ← one <| userTypes fileOf p.types p.aliases
  let T := prelude ++ user
  one <| checkAliases fileOf T p.aliases
  let globals ← one <| globalsOf fileOf p
  let c : LoadContext := { sources := p.sources, globals }
  one <| findCycle c
  unless globals.any (·.name == root) do throw [⟨none, none, s!"root {root} is not defined", none⟩]
  let (_, errors) := globals.foldl (init := ((LoadState.empty : LoadState T Defs.nil), ([] : List LoadError))) fun (st, errors) g =>
    match (demand c g.name (g.sig.tvars.zipIdx.map fun (_, k) => Ty.param k) : LoadM T Defs.nil Unit).run st with
    | .ok ((), st') => (st', errors)
    | .error e => (st, if errors.any e.same then errors else errors ++ [e])
  unless errors.isEmpty do throw (errors.mergeSort LoadError.before)
  return ⟨T, c⟩

/-- Elaborates the global `name`, which must be a function of type `rootTy` without type variables, from the state
`st`: the state it ends in, which keeps `st`'s definitions as its prefix, and the root among its globals. -/
def elabRoot (pr : Prepared) {G0 : List Ty} {base : Defs G0} (st : LoadState pr.T base) (name : String) (rootTy : Ty) :
    Except LoadError ((st' : LoadState pr.T base) × Var st'.G rootTy) := do
  let some root := pr.c.globals.find? (·.name == name) | throw ⟨none, none, s!"root {name} is not defined", none⟩
  unless root.sig.tvars.isEmpty && root.sig.labels.isSome do
    throw ⟨pr.c.file root.name, some root.pos, s!"root {root.name} must be a function without type variables", none⟩
  let ((), st) ← (demand pr.c name [] : LoadM pr.T base Unit).run st
  let some ⟨t, v⟩ := st.glob name [] | throw ⟨none, none, "internal: root not elaborated", none⟩
  match Ty.same t rootTy with
  | some ⟨h⟩ => pure ⟨st, h ▸ v⟩
  | none => throw ⟨pr.c.file root.name, some root.pos,
      s!"root {root.name} has type {showTy pr.T t}; it must be {showTy pr.T rootTy}", none⟩

/-- Loads the program `p` with its root, which must be a function of type `rootTy`. -/
def loadRoot (rootTy : Ty) (p : Surface.Program) : Except (List LoadError) (Program rootTy) := do
  let pr ← prepare p p.root
  let ⟨st, v⟩ ← one <| elabRoot pr LoadState.empty p.root rootTy
  return { types := pr.T, globals := st.G, defs := st.defs, root := v }

/-- The root module's `spec()` as loading leaves it: the checked types and globals, the state its elaboration ended
in, from which a model's elaboration goes on, and the root. -/
structure SpecLoad where
  pr : Prepared
  st : LoadState pr.T Defs.nil
  root : Var st.G (.fn [] Ty.spec)
  module : String

def SpecLoad.program (s : SpecLoad) : Program (.fn [] Ty.spec) :=
  { types := s.pr.T, globals := s.st.G, defs := s.st.defs, root := s.root }

/-- Elaborates the root module's `spec() -> tazuna.Spec` from the IR `j`. -/
def loadSpec (j : Lean.Json) : Except (List LoadError) SpecLoad := do
  let p ← one <| read j
  let module := moduleOf p.root
  let pr ← prepare p (module ++ ".spec")
  let ⟨st, v⟩ ← one <| elabRoot pr LoadState.empty (module ++ ".spec") _
  return ⟨pr, st, v, module⟩

/-- Loads the IR with the root module's `spec() -> tazuna.Spec` as its root. -/
def load (j : Lean.Json) : Except (List LoadError) (Program (.fn [] Ty.spec)) := (loadSpec j).map (·.program)

/-- What a model's program returns: the root module's `spec()` beside the model. -/
abbrev modelRoot : Ty := .fn [] (.tuple [Ty.spec, .dsl .model []])

/-- The root of a model's program: a function that returns the global `s` beside the global `m`, each called. -/
def pairBody {G : List Ty} (s : Var G (.fn [] Ty.spec)) (m : Var G (.fn [] (.dsl .model []))) : Expr G [] modelRoot :=
  .lam (.tuple (.cons (.call (.global s) .nil) (.cons (.call (.global m) .nil) .nil)))

/-- `spec()`'s program `p`, extended by the definitions `d` with the model function `m` among them, and a root that
returns `spec()` beside the model. -/
def withModel (p : Program (.fn [] Ty.spec)) {G : List Ty} {d : Defs G} (pre : Defs.Prefix p.defs d)
    (m : Var G (.fn [] (.dsl .model []))) : Program modelRoot :=
  { types := p.types, globals := modelRoot :: G, defs := .snoc d modelRoot (pairBody (p.root.liftPre pre) m),
    root := .here }

/-- Loads the IR as `spec()`'s program and as the model function `name`'s, whose root returns the root module's
`spec()` beside the model: a model holds no spec of its own, so every model checks the one spec, as a TLA+ spec's
`.cfg` files and an Alloy module's `run` commands do. The model's elaboration goes on from where `spec()`'s ended, so
its program extends `spec()`'s (`loadModel_spec`). -/
def loadModel (j : Lean.Json) (name : String) :
    Except (List LoadError) (Program (.fn [] Ty.spec) × Program modelRoot) := do
  let s ← loadSpec j
  let st0 : LoadState s.pr.T s.st.defs := { G := s.st.G, defs := s.st.defs, pre := .refl, done := s.st.done, content := s.st.content }
  let ⟨st, m⟩ ← one <| elabRoot s.pr st0
    (s.module ++ "." ++ name) (.fn [] (.dsl .model []))
  return (s.program, withModel s.program st.pre m)

end Tazuna.Ir.Load
