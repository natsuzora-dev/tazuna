import Tazuna.Check.Order
import Tazuna.Check.Unify

/-! The names of a spec's modules: what each says where it is written, and what the types are. -/

namespace Tazuna.Check

open Syntax (TypeExpr Module Program Def)
open Core

/-- What the names of a module say. -/
structure Scope where
  modules : Std.HashMap String String := {}
  values : Std.HashMap String Name := {}
  ctors : Std.HashMap String Name := {}
  types : Std.HashMap String Name := {}

/-- One constructor. -/
structure CtorInfo where
  type : Name
  params : List String
  k : Nat
  fields : List (Option String × MTy)
  /-- which field stands at each place in `Core`, where one that a spec cannot name may stand between -/
  order : List (Option Nat)
  deriving Inhabited

structure World where
  modules : Std.HashMap String Module := {}
  scopes : Std.HashMap String Scope := {}
  defs : Std.HashMap Name (Module × Def) := {}
  /-- by the module and the name of the constructor -/
  ctors : Std.HashMap Name CtorInfo := {}
  /-- the constructors of each type, in order -/
  types : Std.HashMap Name (List CtorInfo) := {}
  aliases : Std.HashMap Name (List String × MTy) := {}

def preludeCtors : List (String × CtorInfo) :=
  let plain (name : String) (ctors : List String) : List (String × CtorInfo) :=
    ctors.zipIdx.map fun (c, k) => (c, ⟨⟨"gleam", name⟩, [], k, [], []⟩)
  plain "Bool" ["True", "False"] ++ plain "Nil" ["Nil"] ++
    [("Ok", ⟨⟨"gleam", "Result"⟩, ["a", "e"], 0, [(none, .var "a")], [some 0]⟩),
     ("Error", ⟨⟨"gleam", "Result"⟩, ["a", "e"], 1, [(none, .var "e")], [some 0]⟩)]

private def preludeTypes : List String := ["Int", "Float", "Bool", "String", "BitArray", "UtfCodepoint", "List", "Result", "Nil"]

private def scopeOf (byName : Std.HashMap String Module) (m : Module) : Scope := Id.run do
  let mut s : Scope := {
    types := .ofList (preludeTypes.map fun n => (n, ⟨"gleam", n⟩))
    ctors := .ofList (preludeCtors.map fun (n, _) => (n, ⟨"gleam", n⟩)) }
  for i in m.imports do
    let last := (i.module.splitOn "/").reverse.head?
    if let some alias_ := i.as.or last then s := { s with modules := s.modules.insert alias_ i.module }
    for (n, as) in i.types do s := { s with types := s.types.insert ((as.elim n id)) ⟨i.module, n⟩ }
    for (n, as) in i.values do
      let isCtor := (byName[i.module]?).any fun m => m.types.any fun t => t.ctors.any (·.name == n)
      if isCtor then s := { s with ctors := s.ctors.insert ((as.elim n id)) ⟨i.module, n⟩ }
      else s := { s with values := s.values.insert ((as.elim n id)) ⟨i.module, n⟩ }
  for t in m.types do
    s := { s with types := s.types.insert t.name ⟨m.name, t.name⟩ }
    for c in t.ctors do s := { s with ctors := s.ctors.insert c.name ⟨m.name, c.name⟩ }
  for a in m.aliases do s := { s with types := s.types.insert a.name ⟨m.name, a.name⟩ }
  for d in m.defs do s := { s with values := s.values.insert d.name ⟨m.name, d.name⟩ }
  return s

def Scope.type (s : Scope) (module : Option String) (name : String) : Name :=
  match module with
  | some m => ⟨(s.modules[m]?).elim m id, name⟩
  | none => (s.types[name]?).elim ⟨"?", name⟩ id

mutual

/-- A type as it is written, with a hole for each `_`; `aliases` are put in place. -/
def written (s : Scope) (aliases : Std.HashMap Name (List String × MTy)) : TypeExpr → MTy
  | .named _ m n args =>
    let name := s.type m n
    let args := writtenAll s aliases args
    match aliases[name]? with
    | some (params, t) => t.map .hole fun v => ((params.zip args).lookup v).elim (.var v) id
    | none => .con name args
  | .tuple _ xs => .tuple (writtenAll s aliases xs)
  | .fn _ xs x => .fn (writtenAll s aliases xs) (written s aliases x)
  | .var _ n => .var n
  -- a name of its own, which no author can write
  | .hole a => .var s!"_{a.start}"

def writtenAll (s : Scope) (aliases : Std.HashMap Name (List String × MTy)) : List TypeExpr → List MTy
  | [] => []
  | x :: xs => written s aliases x :: writtenAll s aliases xs

end

mutual

private def named (s : Scope) : TypeExpr → List Name
  | .named _ m n args => s.type m n :: namedAll s args
  | .tuple _ xs => namedAll s xs
  | .fn _ xs x => named s x ++ namedAll s xs
  | .var .. | .hole _ => []

private def namedAll (s : Scope) : List TypeExpr → List Name
  | [] => []
  | x :: xs => named s x ++ namedAll s xs

end

def worldOf (p : Program) : World := Id.run do
  let byName : Std.HashMap String Module := .ofList (p.modules.map fun m => (m.name, m))
  let scopes := .ofList (p.modules.map fun m => (m.name, scopeOf byName m))
  let scope (m : String) : Scope := (scopes[m]?).elim {} id
  let mut w : World := { modules := byName, scopes }
  let aliases : List (Name × Syntax.Alias) := p.modules.flatMap fun m => m.aliases.map fun a => (⟨m.name, a.name⟩, a)
  let byAlias : Std.HashMap Name Syntax.Alias := .ofList aliases
  let names := aliases.map (·.1)
  for n in (orderOf names (fun n => (byAlias[n]?).elim [] fun a => named (scope n.module) a.ty) names).sorted do
    if let some a := byAlias[n]? then
      w := { w with aliases := w.aliases.insert n (a.params, written (scope n.module) w.aliases a.ty) }
  for (n, c) in preludeCtors do
    w := { w with ctors := w.ctors.insert ⟨"gleam", n⟩ c
                  types := w.types.insert c.type (((w.types[c.type]?).elim [] id) ++ [c]) }
  for m in p.modules do
    for d in m.defs do w := { w with defs := w.defs.insert ⟨m.name, d.name⟩ (m, d) }
    for t in m.types do
      let type := ⟨m.name, t.name⟩
      let ctors := t.ctors.zipIdx.map fun (c, k) =>
        let fields := c.fields.map fun f => (f.1, written (scope m.name) w.aliases f.2)
        let order := (List.range fields.length).map some
        -- what was heard stands between the two, and `heard` reads it
        let order := if type == ⟨"tazuna", "OwnPast"⟩ then order.intersperse none else order
        (c.name, ({ type, params := t.params, k, fields, order } : CtorInfo))
      w := { w with types := w.types.insert type (ctors.map (·.2))
                    ctors := w.ctors.insertMany (ctors.map fun (n, c) => (⟨m.name, n⟩, c)) }
  return w

/-! ## Types in `Core` -/

mutual

private def typesIn : MTy → List Name
  | .hole _ | .var _ => []
  | .con n xs => n :: typesInAll xs
  | .fn xs x => typesIn x ++ typesInAll xs

private def typesInAll : List MTy → List Name
  | [] => []
  | x :: xs => typesIn x ++ typesInAll xs

end

/-- What `Types.core` knows without a definition. -/
private def own : Std.HashSet Name := .ofList [⟨"tazuna", "OwnPast"⟩, ⟨"tazuna", "Past"⟩, ⟨"tazuna", "Id"⟩, ⟨"tazuna", "Fresh"⟩]

/-- What each type is. One that holds itself is not there, but for what says so. -/
def World.typesOf (w : World) (topics : Option Topics) : Types := Id.run do
  let names := (w.types.toList.map (·.1)).filter fun n => n.module != "gleam" && !own.contains n
  let uses (n : Name) : List Name := ((w.types[n]?).elim [] id).flatMap fun c => c.fields.flatMap fun f => typesIn f.2
  let o := orderOf names uses names
  let looped := Std.HashSet.ofList o.loops.flatten
  let mut ts : Types := { topics, defined := {} }
  for n in o.sorted do
    let ctors := (w.types[n]?).elim [] id
    if looped.contains n then
      ts := { ts with defined := ts.defined.insert n fun _ => .error ⟨.recursiveType,
        s!"`{n.name}` holds a `{n.name}`, so a value of it can be of any depth, which has no meaning in a spec. Keep the \
          items in a `Table` by id, and let one name another by its id."⟩ }
    -- `Bag`, `Table` and such say nothing of what they hold, and `Types.core` knows those of tazuna
    else if !ctors.isEmpty then
      let known := ts
      let ctorNames := ((w.modules[n.module]?).bind fun m => m.types.find? (·.name == n.name)).elim [] (·.ctors.map (·.name))
      ts := { ts with defined := ts.defined.insert n fun args => do
        let cs ← (ctors.zip ctorNames).foldrM (init := Ctors.nil) fun (c, name) rest => do
          -- the arguments are known already, so each parameter goes into the field's type by a name of its own
          let put : Std.HashMap Name Defined := .ofList ((c.params.zip args).map fun (p, a) => (⟨"", p⟩, fun _ => .ok a))
          let known := { known with defined := known.defined.insertMany put.toList }
          let fields ← c.fields.foldrM (init := Fields.nil) fun (l, t) rest => do
            return Fields.cons l (← known.core (t.map .hole fun v => .con ⟨"", v⟩ [])) rest
          return Ctors.cons name fields rest
        return .data n.name cs }
  return ts

end Tazuna.Check
