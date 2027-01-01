import Tazuna.Check.Library
import Tazuna.Check.Parts

/-! From a spec's Gleam text, read by glance, to a `Core.Spec`, or to all that is wrong with it.

Nothing here is believed: a term is checked against its type when it is written, so a mistake of `Check`
can only be that the term means something else than the text. That is what the comparison with Gleam's
own answers is for (`gleam/dev/meaning.gleam`).

In the order to read:

- `Finding`: what is said of a spec that is not taken.
- `Type`, `Unify`, `Order` and `World`: types while they are being found, what comes first, and the names of all modules.
- `Rough`: a term before it is checked, and `Rough.term`, which checks it. `Value`: what an expression is with its
  helpers put in place.
- `Match`: `case`, one constructor at a time. `Elab`: what each expression is.
- `Library`: what `Core` has a meaning for, and what makes a part of a spec.
- `Answers`: what an input answers with, as a tree.
- `Parts`: the parts of a spec, and what `Meaning.unfit` says of the whole.
- This file: `Walked`, all of it over a program, and what comes out. -/

namespace Tazuna.Check

open Syntax (Program Def Module)
open Core

/-- A program whose functions are walked. -/
structure Walked where
  world : World
  known : Std.HashMap Name (Except Refusal Known) := {}
  findings : Array Finding := #[]
  /-- each function that makes a topic, with what the topic's messages are -/
  topics : List (Name × Option Place × MTy) := []

private def envOf (w : World) (m : Module) (known : Std.HashMap Name (Except Refusal Known)) : Env :=
  { world := w, scope := (w.scopes[m.name]?).elim {} id, own := if m.own then some m.path else none, known }

/-- A built-in with the types that its Gleam text says. -/
private def builtin (w : World) (m : Module) (d : Def) (b : Builtin) : Known :=
  let read (t : Option Syntax.TypeExpr) : MTy := t.elim .nil (written ((w.scopes[m.name]?).elim {} id) w.aliases)
  let takes := d.takes.map fun p => read p.ty
  let gives := read d.gives
  { labels := d.takes.map (·.label), ty := .fn takes gives
    build := fun close at_ => b (takes.map close) (close gives) at_ }

/-- Walks all that these use: first for what each uses, then each after that. -/
def walked (p : Program) (roots : List Name) : Walked := Id.run do
  let world := worldOf p
  let readable (n : Name) : Option (Module × Def) := do
    let (m, d) ← world.defs[n]?
    if builtins.contains n || d.isExternal then none else some (m, d)
  let uses (n : Name) : List Name := match readable n with
    | some (m, d) => (walkDef (envOf world m {}) n d).2.uses.toList.eraseDups
    | none => []
  let o := orderOf (world.defs.toList.map (·.1)) uses roots
  let mut looped : Std.HashMap Name (List Name) := {}
  for l in o.loops do
    for n in l do looped := looped.insert n l
  let mut told : List (List Name) := []
  let mut w : Walked := { world }
  for n in o.sorted do
    let some (m, d) := world.defs[n]? | continue
    match builtins[n]?, looped[n]? with
    | some b, _ => w := { w with known := w.known.insert n (.ok (builtin world m d b)) }
    | none, some l =>
      if m.own then
        if told.contains l then continue
        told := l :: told
        let i := l.idxOf n
        let way := ", which calls ".intercalate ((l.drop (i + 1) ++ l.take (i + 1)).map fun n => s!"`{n.name}`")
        w := { w with findings := w.findings.push ⟨.recursion, some ⟨m.path, d.at_⟩, s!"`{n.name}` calls {way}, so it may go on for ever, and a \
          proof cannot follow it to an end. Ask of all items of a collection at once, with `list.any`, `list.map`, `bag.sum` \
          or `table.filter`."⟩ }
      else w := { w with known := w.known.insert n (.error (refusalOf n false)) }
    | none, none =>
      if d.isExternal then
        let why := if m.own then ⟨.external, s!"`{n.name}` is written in another language, so nothing here says what it gives. \
          Write in Gleam what a proof needs to know of it."⟩ else refusalOf n true
        w := { w with known := w.known.insert n (.error why) }
      else
        let (k, s) := walkDef (envOf world m w.known) n d
        if m.own then
          w := { w with known := w.known.insert n (.ok k), findings := w.findings ++ s.findings }
          if d.takes.isEmpty && s.uses.contains ⟨"tazuna", "topic"⟩ then
            match k.ty with
            | .con ⟨"tazuna", "Topic"⟩ [t] | .fn [] (.con ⟨"tazuna", "Topic"⟩ [t]) =>
              w := { w with topics := w.topics ++ [(n, some ⟨m.path, d.at_⟩, t)] }
            | _ => pure ()
        else w := { w with known := w.known.insert n (if s.findings.isEmpty then .ok k else .error (refusalOf n false)) }
  return w

/-- The value of a function that takes nothing. -/
private def valueOf (w : Walked) (n : Name) : B Any := do
  match w.known[n]? with
  | some (.ok k) => (← k.build id none).call none []
  | _ => failure

/-- What a program says: its spec, and how far to look, by the functions of the root module. -/
structure Checked where
  spec : Spec
  fits : Meaning.unfit spec = []
  models : List Model

/-- The functions of the root module that give a model. -/
private def modelsIn (p : Program) : List Name :=
  let defs := (p.modules.find? (·.name == p.root)).elim [] (·.defs)
  let names := (defs.filter fun d => d.isPublic && d.takes.isEmpty && d.name != "spec").map (⟨p.root, ·.name⟩)
  let w := walked p names
  names.filter fun n => match w.known[n]? with
    | some (.ok k) => match k.ty with
      | .con ⟨"tazuna", "Model"⟩ [] | .fn [] (.con ⟨"tazuna", "Model"⟩ []) => true
      | _ => false
    | _ => false

/-- The spec that a program's `spec` function gives, and the models beside it. -/
def check (p : Program) : Except (Array Finding) Checked :=
  let root : Name := ⟨p.root, "spec"⟩
  let models := modelsIn p
  let w := walked p (root :: models)
  if !w.world.defs.contains root then
    .error #[⟨.noSpec, (p.modules.find? (·.name == p.root)).map fun m => ⟨m.path, ⟨0, 0⟩⟩, s!"The module `{p.root}` has no function `spec`. Write one that returns the whole: \
      `pub fn spec() -> tazuna.Spec`."⟩]
  else
    let plain := w.world.typesOf none
    let topics : Except (Array Finding) Topics := w.topics.foldlM (init := []) fun ts (n, at_, t) => do
      if !t.open_.isEmpty then throw #[⟨.annotationNeeded, at_, s!"Nothing says what the messages of `{n.name}` are. Write the \
        type that the function returns, such as `tazuna.Topic(Order)`."⟩]
      match plain.core t with
      | .ok t => return ts ++ [{ name := n.name, message := t }]
      | .error r => throw #[⟨r.kind, at_, r.message⟩]
    match topics with
    | .error fs => .error (w.findings ++ fs)
    | .ok ts =>
      let values : B (Option Any × List (Name × Option Any)) := do
        let x ← attempt (valueOf w root)
        return (x, ← models.mapM fun n => return (n, ← attempt (valueOf w n)))
      let (x, s) := values.run { types := w.world.typesOf (some ts), topics := w.topics.map (·.1) }
      let (spec, more) : Option Checked × Array Finding := match x with
        | some (some { shape := .data, val := .spec services externals }, ms) => Id.run (OptionT.run (do
          let ⟨spec, fits⟩ ← specOf s.next (w.topics.map fun t => (t.1, t.2.1)) ts services externals
          let models ← every (fun
            | (n, some { shape := .data, val := .model m }) => modelOf s.next spec services n.name m
            | _ => failure) ms
          return { spec, fits, models }) #[])
        | _ => (none, #[])
      let all := (w.findings ++ s.findings ++ more).toList.eraseDups
      let all := if s.lost && all.isEmpty then [⟨.bug, none, "A part of the spec was lost. This is a fault of tazuna; please \
        report it."⟩] else all
      match spec, all with
      | some spec, [] => .ok spec
      | _, [] => .error #[⟨.bug, none, "tazuna could not follow this spec, and cannot say where. This is a fault of tazuna; \
          please report it."⟩]
      | _, all => .error (inOrder p all).toArray
where
  /-- By the file, as the program lists them, and the place in it. -/
  inOrder (p : Program) (fs : List Finding) : List Finding :=
    let key (f : Finding) : Nat × Nat := match f.at_ with
      | some a => ((p.modules.findIdx? fun (m : Module) => m.path == a.path).elim 0 (· + 1), a.at_.start)
      | none => (0, 0)
    fs.mergeSort fun a b => let (x, y) := (key a, key b); x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2)

private def Body.anyTerm (free : Nat) (b : Body) : Found ((ctx : List Ty) × (t : Ty) × Term ctx t) := do
  let e ← (b.body.clean.run free).1.term (b.params.map (·.1)) (b.params.map (·.2))
  return ⟨_, e⟩

private def bodyOf (w : Walked) (n : Name) : B Body := do
  match w.known[n]? with
  | some (.ok k) => (← k.build id none).toBody none (match k.ty with | .fn takes _ => takes | _ => [])
  | _ => failure

/-- Each of these functions as a term over what it takes: what the comparison with Gleam runs. -/
def termsOf (p : Program) (ns : List Name) :
    Except (Array Finding) (List (Name × ((ctx : List Ty) × (t : Ty) × Term ctx t))) := do
  let w := walked p ns
  if !w.findings.isEmpty then throw w.findings
  ns.mapM fun n => do
    let (x, s) := (bodyOf w n).run
        { types := w.world.typesOf (some []) }
    let (t, more) := match x with
      | some b => (b.anyTerm s.next).run #[]
      | none => (none, #[])
    match t, s.findings ++ more with
    | some t, #[] => return (n, t)
    | _, fs => throw fs

/-- All functions that these use, each with a meaning of its own or not. -/
def usedBy (p : Program) (ns : List Name) : List Name := (walked p ns).known.toList.map (·.1)

end Tazuna.Check
