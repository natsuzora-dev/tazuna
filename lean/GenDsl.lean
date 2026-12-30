import Tazuna.Ir.Builtin
import Tazuna.Ir.Literal
import Tazuna.Cli.Explain
import Tazuna.Smt.Solver

open Tazuna Tazuna.Ir

def shortName (n : String) : String := String.ofList (n.toList.reverse.takeWhile (· != '.')).reverse

def Tazuna.Ir.DslModule.path (m : DslModule) : String := m.name ++ ".gleam"

def Tazuna.Ir.DslModule.doc : DslModule → String
  | .tazuna => "The tazuna language: a spec's services and the externals they talk to.\n\nThe repository's `docs/concepts.md` explains the model of a service that a spec describes, such as steps, the cascade and clock lines.\n`docs/commands.md` says what each command does.\n`docs/guarantees.md` says what a verdict claims.\n`explain <kind>` says what one kind of output line means."
  | .bag => "Bags: multisets, whose items have no order."
  | .table => "Tables: finite maps from keys to values."
  | .date => "Dates: days numbered from 1970-01-01. `tazuna/calendar` reads them."
  | .duration => "Durations: lengths of time, each written with its unit."
  | .instant => "Instants: points in time a spec cannot write, only move and compare."
  | .string => "Strings: what a spec reads of one beyond `==` and `<>`."

def Tazuna.Ir.DslModule.head : DslModule → String
  | .tazuna =>
      "import gleam/option\n" ++
      "import tazuna/bag\n" ++
      "import tazuna/date\n" ++
      "import tazuna/duration\n" ++
      "import tazuna/instant\n" ++
      "import tazuna/internal/launch\n\n" ++
      "/// `gleam run -m tazuna -- <command> <root> [...]` runs one command of tazuna on the spec whose root module is `src/<root>.gleam`.\n" ++
      "pub fn main() -> Nil {\n" ++
      "  launch.main()\n" ++
      "}\n\n"
  | .table => "import tazuna/bag\n\n"
  | .instant => "import tazuna/duration\n\n"
  | .bag | .date | .duration | .string => ""

def commentLines (mark text : String) : String :=
  String.join ((text.splitOn "\n").map fun l => if l.isEmpty then mark ++ "\n" else s!"{mark} {l}\n")

def docLines (doc : String) : String := commentLines "///" doc

def moduleHead (m : DslModule) : String :=
  commentLines "////" m.doc ++
  "////\n" ++
  "//// Lean gives a spec its meaning, so the bodies here only let a spec\n" ++
  "//// compile; Gleam never runs them.\n" ++
  "////\n" ++
  "//// Generated from lean/Tazuna/Ir/Builtin.lean by `lake exe gen-dsl --write ..`\n" ++
  "//// in lean/. DO NOT EDIT.\n\n" ++ m.head

/-- A type's name as module `m` writes it: bare when it is the prelude's or `m`'s own, else qualified by the last
segment of its module, as a spec writes every imported name. -/
def gleamName (m : DslModule) (n : String) : String :=
  match n.splitOn "." with
  | [module, name] =>
    if module == m.name then name
    else String.ofList (module.toList.reverse.takeWhile (· != '/')).reverse ++ "." ++ name
  | _ => n

/-- A type as Gleam writes it in module `m`. Fails on a declaration past the prelude or a parameter past `tvars`,
which `Prim.ty_ok` proves no built-in's type has. -/
def gleamTy (m : DslModule) (tvars : List String) (t : Ty) : Except String String :=
  match t with
  | .dsl .closure [t] | .dsl .requestClosure [t] => gleamTy m tvars t
  | t => match _h : t.head with
    | .named n args => return applied (gleamName m n) (← args.attach.mapM fun ⟨u, _⟩ => gleamTy m tvars u)
    | .decl (.declared n) _ => throw s!"gen-dsl writes no Gleam name for the type {n.text}, which no built-in has"
    | .decl (.prelude p) args => return applied (gleamName m p.name) (← args.attach.mapM fun ⟨u, _⟩ => gleamTy m tvars u)
    | .tuple ts => return "#(" ++ ", ".intercalate (← ts.attach.mapM fun ⟨u, _⟩ => gleamTy m tvars u) ++ ")"
    | .fn ps r => return "fn(" ++ ", ".intercalate (← ps.attach.mapM fun ⟨u, _⟩ => gleamTy m tvars u) ++ ") -> " ++
        (← gleamTy m tvars r)
    | .param k => match tvars[k]? with
      | some v => pure v
      | none => throw s!"gen-dsl writes no Gleam name for type parameter {k}, past {tvars}"
termination_by sizeOf t
decreasing_by all_goals first | (simp; omega) | exact Ty.sizeOf_head _ _ (by simp_all [TyHead.parts])

def typeParams (ps : List String) : String := if ps.isEmpty then "" else "(" ++ ", ".intercalate ps ++ ")"

-- A parameter without a label prints no label.
set_option linter.tazuna.silentDefault false in
/-- A function whose body panics, on one line: `gleam format` lays it out. -/
def gleamFn (p : Prim) : Except String String := do
  let s := p.sig
  let params ← s.params.mapM fun q =>
    return (q.label.map (· ++ " ")).getD "" ++ "_" ++ q.name ++ ": " ++ (← gleamTy p.module s.tvars q.ty)
  let ret ← gleamTy p.module s.tvars s.ret
  return docLines s.doc ++ s!"pub fn {s.name}(" ++ ", ".intercalate params ++ s!") -> {ret} \{" ++
    "\n  panic as \"tazuna's built-ins run only in the engine\"\n}\n"

-- A field without a label prints no label, and a type without a doc prints no doc line.
set_option linter.tazuna.silentDefault false in
def gleamSection (m : DslModule) : Except String String := do
  let types := (opaqueTypes.filter (·.module == m)).map fun t =>
    docLines t.doc ++ s!"pub type {t.name}{typeParams t.params}\n"
  let preludeTypes ← (PreludeTy.all.filter (·.name.startsWith (m.name ++ "."))).mapM fun p => do
    let d := p.decl
    let n := shortName p.name
    let variant (v : Alt Ty) : Except String String := do
      if v.fields.isEmpty then return s!"  {v.name}\n"
      let fs ← v.fields.mapM fun f => return (f.label.map (· ++ ": ")).getD "" ++ (← gleamTy m d.params f.ty)
      return s!"  {v.name}(" ++ ", ".intercalate fs ++ ")\n"
    let doc := (p.doc.map docLines).getD ""
    if d.variants.isEmpty then return doc ++ s!"pub type {n}{typeParams d.params}\n"
    return doc ++ s!"pub type {n}{typeParams d.params} \{\n" ++ String.join (← d.variants.mapM variant) ++ "}\n"
  let fns ← (Prim.all.filter (·.module == m)).mapM gleamFn
  return "\n".intercalate (types ++ preludeTypes ++ fns)

def moduleText (m : DslModule) : Except String String := return moduleHead m ++ (← gleamSection m)

def libraryModules : List (String × String) := [("tazuna/calendar", "tazuna/calendar.gleam")]

def embedded (modules : List (DslModule × String)) (texts : List String) : String :=
  "//// The text of the tazuna modules in src/, which the converter reads as\n" ++
  "//// those modules. `lake exe gen-dsl --write ..` in lean/ writes this file.\n\n" ++
  "/// Each module's name, path under src/ and text.\n" ++
  "pub const modules = [\n" ++
  String.join (modules.map fun (m, text) =>
    s!"  #(\n    {Tazuna.Ir.Literal.printStr m.name},\n    {Tazuna.Ir.Literal.printStr m.path},\n" ++
    s!"    {Tazuna.Ir.Literal.printStr text},\n  ),\n") ++ "]\n\n" ++
  "/// Each library's name, path under src/ and text. A library is written in\n" ++
  "/// the spec language, so it converts as a spec's own module.\n" ++
  "pub const libraries = [\n" ++
  String.join ((libraryModules.zip texts).map fun ((name, path), text) =>
    s!"  #(\n    {Tazuna.Ir.Literal.printStr name},\n    {Tazuna.Ir.Literal.printStr path},\n" ++
    s!"    {Tazuna.Ir.Literal.printStr text},\n  ),\n") ++ "]\n\n" ++
  "/// The functions of the modules that are built-ins; a spec calls no other.\n" ++
  "pub const builtins = [\n" ++ String.join (Prim.all.map fun p => s!"  {Tazuna.Ir.Literal.printStr p.global},\n") ++ "]\n"

def converterRestricted : List Restricted := Restricted.all.filter (·.byLauncher)

def launcherGroups : List (String × List Tazuna.Kind) :=
  let printed := Tazuna.Kind.all.filter (·.info.reporter != .engine)
  let group (k : Tazuna.Kind) : String := (k.name.takeWhile (· != '.')).toString
  (printed.map group).eraseDups.map fun g => (g, printed.filter (group · == g))

/-- The kind's variant in the launcher's Gleam: its suffix, after its prefix where another kind the launcher prints
has the same suffix, as `Internal.error` and `System.error` do, since one Gleam module names a variant once. -/
def launcherVariant (k : Tazuna.Kind) : String :=
  let printed := Tazuna.Kind.all.filter (·.info.reporter != .engine)
  if (printed.filter (·.suffix == k.suffix)).length > 1 then k.prefix.name ++ k.suffix.capitalize
  else k.suffix.capitalize

def kindModule : String :=
  let group (g : String × List Tazuna.Kind) : String :=
    s!"pub type {g.1} \{\n" ++ String.join (g.2.map (s!"  {launcherVariant ·}\n")) ++ "}\n\n"
  let arm (g : String) (k : Tazuna.Kind) : String :=
    s!"    {g}({launcherVariant k}) -> {Tazuna.Ir.Literal.printStr k.name}\n"
  let outcome (g : String) (k : Tazuna.Kind) : String :=
    s!"    {g}({launcherVariant k}) -> #({k.info.exit.ctorIdx}, {k.info.exit.code})\n"
  "//// The kinds of the lines the launcher prints itself, named as Lean names\n" ++
  "//// them (lean/Tazuna/Cli/KindInfo.lean, where `explain` reads what each means).\n" ++
  "////\n" ++
  "//// Generated by `lake exe gen-dsl --write ..` in lean/. DO NOT EDIT.\n\n" ++
  "import gleam/list\n\n" ++
  "pub type Kind {\n" ++ String.join (launcherGroups.map fun (g, _) => s!"  {g}({g})\n") ++ "}\n\n" ++
  String.join (launcherGroups.map group) ++
  "/// Every kind the launcher prints.\n" ++
  "pub const all = [\n" ++
  String.join (launcherGroups.flatMap fun (g, ks) => ks.map (s!"  {g}({launcherVariant ·}),\n")) ++ "]\n\n" ++
  "/// Every Restricted kind the converter reports.\n" ++
  "pub const restricted = [\n" ++ String.join (converterRestricted.map fun k => s!"  {launcherVariant (.restricted k)},\n") ++
  "]\n\n" ++
  "/// The name a line of the kind carries as its `kind`.\n" ++
  "pub fn name(kind: Kind) -> String {\n  case kind {\n" ++
  String.join (launcherGroups.flatMap fun (g, ks) => ks.map (arm g)) ++ "  }\n}\n\n" ++
  "/// The exit code of a run that printed lines of these kinds: its worst line's.\n" ++
  "pub fn exit_code(kinds: List(Kind)) -> Int {\n" ++
  "  let #(_, code) =\n" ++
  "    list.fold(kinds, #(0, 0), fn(worst, kind) {\n" ++
  "      let next = outcome(kind)\n" ++
  "      case next.0 > worst.0 {\n        True -> next\n        False -> worst\n      }\n" ++
  "    })\n  code\n}\n\n" ++
  "/// A line's rank among outcomes, and its exit code.\n" ++
  "fn outcome(kind: Kind) -> #(Int, Int) {\n  case kind {\n" ++
  String.join (launcherGroups.flatMap fun (g, ks) => ks.map (outcome g)) ++ "  }\n}\n"

def snake (s : String) : String :=
  String.join (s.toList.map fun c => if c.isUpper then "_" ++ c.toLower.toString else c.toString)

def launcherShape (f : LineField) : Except String (String × String) :=
  match (LineField.spec f).shape with
  | .str => pure ("String", "json.Str")
  | .int => pure ("Int", "json.Int")
  | _ => throw s!"the launcher prints the field {f.toKey}, whose shape gen-dsl writes no Gleam type for"

/-- One constructor of the launcher's lines of `kinds`, which name the same fields: each an argument where a slot of
one of the kinds always gives it, else an `Option`. A field a launcher kind gives by a condition has no Gleam form. -/
def launcherConstructor (which name : String) (param : Option String) (kindExpr : String) (slots : List Slot)
    (kinds : List Tazuna.Kind) : Except String String := do
  let fields ← slots.mapM fun s => do
    let (ty, ctor) ← launcherShape s.field
    let presences := kinds.filterMap fun k => (k.info.slots.find? (·.field == s.field)).map (·.presence)
    let required ← presences.foldlM (init := false) fun acc p => match p with
      | .always => pure true
      | .optional _ => pure acc
      | _ => throw s!"{s.field.toKey} is present on a launcher kind by a condition, which gen-dsl writes no Gleam for"
    pure (s.field.toKey, ty, ctor, required)
  let params := param.toList ++ fields.map fun (key, ty, _, required) =>
    if required then s!"{key}: {ty}" else s!"{key}: Option({ty})"
  let entries := fields.map fun (key, _, ctor, required) =>
    if required then s!"Some(#({Tazuna.Ir.Literal.printStr key}, {ctor}({key})))"
    else s!"option.map({key}, fn(v) \{ #({Tazuna.Ir.Literal.printStr key}, {ctor}(v)) })"
  pure (s!"/// A line of {which}, with the fields its slots give it.\n" ++
    s!"pub fn {name}({", ".intercalate params}) -> Line \{\n" ++
    s!"  encode({kindExpr}, [{", ".intercalate entries}])\n}\n\n")

/-- The launcher's line constructors: one per group of its kinds whose slots name the same fields, taking the
group's kind; one per kind where they differ. -/
def lineModule : Except String String := do
  let fns ← launcherGroups.flatMapM fun (g, ks) => match ks with
    | [] => pure []
    | first :: _ =>
      let fieldsOf (k : Tazuna.Kind) := k.info.slots.map (·.field)
      if ks.all (fieldsOf · == fieldsOf first) then
        return [← launcherConstructor s!"a `{g}` kind" (snake g.decapitalize) (some s!"k: kind.{g}") s!"kind.{g}(k)" first.info.slots ks]
      else ks.mapM fun k =>
        launcherConstructor s!"`{k.name}`" (snake g.decapitalize ++ "_" ++ snake (launcherVariant k).decapitalize) none
          s!"kind.{g}(kind.{launcherVariant k})" k.info.slots [k]
  return "//// The lines the launcher prints itself, one constructor per group of\n" ++
    "//// its kinds, with exactly the fields their slots give them\n" ++
    "//// (lean/Tazuna/Cli/KindInfo.lean, which `explain` prints).\n" ++
    "////\n" ++
    "//// Generated by `lake exe gen-dsl --write ..` in lean/. DO NOT EDIT.\n\n" ++
    "import gleam/option.{type Option, Some}\n" ++
    "import tazuna/internal/json\n" ++
    "import tazuna/internal/kind\n\n" ++
    "/// A line with its kind, which only this module's constructors make, so a\n" ++
    "/// line's text never names another kind than the one its exit code is of.\n" ++
    "pub opaque type Line {\n  Line(kind: kind.Kind, text: String)\n}\n\n" ++
    "pub fn kind(line: Line) -> kind.Kind {\n  line.kind\n}\n\n" ++
    "pub fn text(line: Line) -> String {\n  line.text\n}\n\n" ++
    String.join fns ++
    "fn encode(k: kind.Kind, fields: List(Option(#(String, json.Json)))) -> Line {\n" ++
    "  Line(k, json.encode(json.Object([#(\"kind\", json.Str(kind.name(k))), ..option.values(fields)])))\n}\n"

def exitsByCode : List Exit := (Kind.all.map (·.info.exit)).eraseDups.mergeSort (·.code ≤ ·.code)

def protocolModule : String :=
  "//// What the launcher and the engine agree on, as Lean states it.\n" ++
  "////\n" ++
  "//// Generated by `lake exe gen-dsl --write ..` in lean/. DO NOT EDIT.\n\n" ++
  "/// The flag that asks the engine for its version, which it prints as\n" ++
  "/// plain text.\n" ++
  s!"pub const version_flag = {Tazuna.Ir.Literal.printStr Cli.versionFlag}\n\n" ++
  "/// The flag before a user's command line that asks the engine, before\n" ++
  "/// anything is built, for the root module the line reads, as plain text,\n" ++
  "/// empty for a line that reads none; it exits other than 0 on a line no\n" ++
  "/// command takes.\n" ++
  s!"pub const parse_flag = {Tazuna.Ir.Literal.printStr Cli.parseFlag}\n\n" ++
  "/// The flag before a command line that reads a spec, with the path of the\n" ++
  "/// IR the launcher converted its root module to.\n" ++
  s!"pub const ir_flag = {Tazuna.Ir.Literal.printStr Cli.irFlag}\n\n" ++
  "/// The flag after the IR's path that says the engine's standard input is\n" ++
  "/// a pipe the launcher holds open, so that its end means that the launcher\n" ++
  "/// is gone, and the engine ends with its z3s.\n" ++
  s!"pub const watch_flag = {Tazuna.Ir.Literal.printStr Cli.watchFlag}\n\n" ++
  "/// The codes the engine exits with: each kind's.\n" ++
  s!"pub const exit_codes = [{", ".intercalate (exitsByCode.map (toString ·.code))}]\n\n" ++
  "/// The longest path each platform opens, counted with the working\n" ++
  "/// directory: in UTF-16 units on Windows, in bytes elsewhere.\n" ++
  s!"pub const windows_path_limit = {Dir.limits.windows}\n\n" ++
  s!"pub const macos_path_limit = {Dir.limits.macos}\n\n" ++
  s!"pub const other_path_limit = {Dir.limits.other}\n\n" ++
  "/// The longest name of a file or directory, in bytes of UTF-8, on every\n" ++
  "/// platform.\n" ++
  s!"pub const name_limit = {Dir.limits.name}\n\n" ++
  "/// The hex digits of the root module's digest, which names its IR.\n" ++
  s!"pub const digest_length = {Dir.digestDigits}\n\n" ++
  "/// The hex digits of the random part that names a part file.\n" ++
  s!"pub const claim_length = {Dir.claimLength}\n\n" ++
  s!"pub const ir_suffix = {Tazuna.Ir.Literal.printStr Dir.irSuffix}\n\n" ++
  "/// The line that refuses to write the file `path` names.\n" ++
  "pub fn path_too_long(path: String) -> String {\n" ++
  (match (Dir.pathTooLong "|").splitOn "|" with
    | [before, after] => s!"  {Tazuna.Ir.Literal.printStr before}\n  <> path\n  <> {Tazuna.Ir.Literal.printStr after}\n"
    | _ => "") ++ "}\n"

def lineSamples : List Trace.Line :=
  [.clock 0, .timer "m" (.num 0), .request "r" "n" .null .null, .response "r" (.ok .null),
    .response "r" (.error .null), .event "f" "n" .null, .responded "r" .accepted, .responded "r" (.resolved .null),
    .responded "r" (.rejected .null), .responded "r" .invalidCaller, .responded "r" (.invalid []),
    .applied .null, .sent "r" "x" "n" .null]

def tagKeys : List String := ["in", "out", "outcome", "cause"]

def lineRow (l : Trace.Line) : String :=
  match l.toWire with
  | .obj fs =>
    let tags := tagKeys.filterMap fun k => match fs.lookup k with
      | some (.str v) => some s!"`\"{k}\":\"{v}\"`"
      | _ => none
    let keys := (fs.filter (!tagKeys.contains ·.1)).map fun (k, _) => s!"`{k}`"
    s!"| {", ".intercalate tags} | {", ".intercalate keys} |\n"
  | _ => ""

/-- The doc with `body` between the marker `<!-- gen-dsl: <marker> -->` and the next `<!-- gen-dsl: end -->`; a doc
holds an end marker per table, so those after the next one stay where they are. -/
def between (marker body doc : String) : String :=
  let start := s!"<!-- gen-dsl: {marker} -->\n"
  let stop := "<!-- gen-dsl: end -->\n"
  match doc.splitOn start with
  | [before, rest] => match rest.splitOn stop with
    | _ :: after@(_ :: _) => before ++ start ++ body ++ stop ++ stop.intercalate after
    | _ => doc
  | _ => doc

def tracesDoc : String → String :=
  between "line kinds" ("| Kind | Other keys |\n| --- | --- |\n" ++ String.join (lineSamples.map lineRow))


def skillDoc : String → String :=
  let rows := (Tazuna.Kind.all.map fun k => (k.info.next, k.unit)).eraseDups
  between "next per kind" ("| Kind | About | Next |\n| --- | --- | --- |\n" ++ String.join (rows.map fun (n, u) =>
    let kinds := (Tazuna.Kind.all.filter fun k => k.info.next == n && k.unit == u).map (s!"`{·.name}`")
    s!"| {", ".intercalate kinds} | `{u.ctorName}` | {n} |\n"))

def commandsDoc (doc : String) : String :=
  let exits := between "exit codes" ("| Code | Meaning |\n| --- | --- |\n" ++ String.join
    (exitsByCode.map fun e => s!"| {e.code} | {e.meaning} |\n"))
  let units := between "line units" ("| `unit` | A line is about | Kinds |\n| --- | --- | --- |\n" ++ String.join
    (LineUnit.all.map fun u =>
      let kinds := (Kind.all.filter (·.unit == u)).map (s!"`{·.name}`")
      s!"| `{u.ctorName}` | {u.about} | {", ".intercalate kinds} |\n"))
  units (exits doc)

/-- Every kind's line as `explain` prints it. With the usage line, the DSL modules and the trace table, it is the text
`scripts/check-release` compares with the last release. -/
def linesSurface : String :=
  String.join (Tazuna.Kind.all.map fun k => (Tazuna.Kind.explainKind.line (Tazuna.LineOf.explainKind k)).1.print ++ "\n")

/-- `text` as `gleam format` lays it out, so gen-dsl writes no layout rule of its own. -/
def gleamFormat (text : String) : IO String := do
  let child ← IO.Process.spawn { cmd := "gleam", args := #["format", "--stdin"], stdin := .piped, stdout := .piped }
  let (stdin, child) ← child.takeStdin
  stdin.putStr text
  stdin.flush
  let (_, child) ← child.takeStdin
  let out ← child.stdout.readToEnd
  if (← child.wait) != 0 then throw (IO.userError "gleam format refused a file gen-dsl wrote")
  return out

def main (args : List String) : IO UInt32 := do
  let parsed : Option (Bool × String) := match args with
    | ["--write", root] => some (true, root)
    | [root] => some (false, root)
    | _ => none
  let some (write, root) := parsed
    | do IO.eprintln "usage: gen-dsl [--write] <repository root>"; return 3
  let texts ← libraryModules.mapM fun (_, path) => IO.FS.readFile (root ++ "/gleam/src/" ++ path)
  let traces := root ++ "/docs/traces.md"
  let skill := root ++ "/gleam/priv/skills/tazuna/SKILL.md"
  let commands := root ++ "/docs/commands.md"
  let lineText ← match lineModule with
    | .ok text => pure text
    | .error m => do IO.eprintln m; return 1
  let modules ← match DslModule.all.mapM fun m => return (m, ← moduleText m) with
    | .ok ms => ms.mapM fun (m, text) => return (m, ← gleamFormat text)
    | .error m => do IO.eprintln m; return 1
  let files := (modules.map fun (m, text) => (root ++ "/gleam/src/" ++ m.path, text)) ++
    [(root ++ "/gleam/src/tazuna/internal/dsl_source.gleam", ← gleamFormat (embedded modules texts)),
      (root ++ "/gleam/src/tazuna/internal/kind.gleam", ← gleamFormat kindModule),
      (root ++ "/gleam/src/tazuna/internal/launcher_line.gleam", ← gleamFormat lineText),
      (root ++ "/gleam/src/tazuna/internal/protocol.gleam", ← gleamFormat protocolModule),
      (traces, tracesDoc (← IO.FS.readFile traces)), (skill, skillDoc (← IO.FS.readFile skill)),
      (commands, commandsDoc (← IO.FS.readFile commands)),
      (root ++ "/test/surface/lines.jsonl", linesSurface), (root ++ "/test/surface/usage.txt", Cli.usage ++ "\n")]
  let read (p : String) : IO String := do if ← System.FilePath.pathExists p then IO.FS.readFile p else pure ""
  let stale ← files.filterM fun (path, text) => do pure ((← read path) != text)
  if stale.isEmpty then return 0
  if write then
    for (path, text) in stale do IO.FS.writeFile path text
    return 0
  IO.eprintln s!"{", ".intercalate (stale.map (·.1))} differ from Lean's table. Run `lake exe gen-dsl --write ..` in lean/."
  return 1
