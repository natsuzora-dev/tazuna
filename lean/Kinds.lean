import Tazuna.Cli.Explain

open Tazuna.Trace (Wire)

/-- What is wrong with a line as its kind explains it: nothing for a line the engine prints (`Kind.line_print`), so this
checks the lines the launcher prints and the engine's as read back from its output. -/
def unexplained (text : String) : List String :=
  match Wire.parse text with
  | .error e => [s!"not JSON: {e}"]
  | .ok j =>
    let at_ := match Tazuna.strAt j "kind" with
      | some kind => s!"{kind}: "
      | none => ""
    (Tazuna.Kind.validate j).map (at_ ++ ·)

def targetsWithoutOneFinal (texts : List String) : List String := Id.run do
  let mut named : Array String := #[]
  let mut finals : Array String := #[]
  for text in texts do
    let .ok j := Wire.parse text | continue
    let (some kind, some s, some t) := (Tazuna.strAt j "kind", Tazuna.strAt j "service", Tazuna.Ir.Surface.field? j "target")
      | continue
    let key := s!"service {s}, target {t.print}"
    if kind == "Target.final" then finals := finals.push key
    else if kind.startsWith "Explore." || kind.startsWith "Search." then named := named.push key
  let count (key : String) := (finals.filter (· == key)).size
  return ((named ++ finals).toList.eraseDups.filter (count · != 1)).map
    fun key => s!"{key} ends with {count key} Target.final lines, not one"

/-- The kinds the files must show, and what to do where one shows in none: with `--launcher`, every kind the launcher
prints, which gleam/test/launch_test.gleam writes one line of each. -/
def mustShow : List String → List String × List Tazuna.Kind × (String → String)
  | "--launcher" :: files => (files, Tazuna.Kind.all.filter (·.info.reporter != .engine),
    fun k => s!"gleam/test/launch_test.gleam prints no {k} line. Add a case that builds one as the launcher does.")
  | files => (files, Tazuna.Kind.all.filter (·.info.e2e),
    fun k => s!"No test/e2e case prints a {k} line. Add a case whose stdout shows one.")

def main (args : List String) : IO UInt32 := do
  let (files, kinds, missing) := mustShow args
  let mut ok := true
  let mut shown : Array String := #[]
  for file in files do
    let texts := ((← IO.FS.readFile file).splitOn "\n").filter (!·.isEmpty)
    for text in texts do
      if let .ok j := Wire.parse text then
        if let some kind := Tazuna.strAt j "kind" then shown := shown.push kind
    for problem in texts.flatMap unexplained ++ targetsWithoutOneFinal texts do
      IO.eprintln s!"{file}: {problem}"
      ok := false
  for k in kinds do
    unless shown.contains k.name do
      IO.eprintln (missing k.name)
      ok := false
  return if ok then 0 else 1
