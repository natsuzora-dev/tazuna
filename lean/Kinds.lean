import Tazuna.Cli.Explain

open Tazuna.Trace (Wire)

/-- What is wrong with a line as its kind explains it: the check `Kind.line` makes of every line the engine prints,
which also reaches the lines the launcher prints. -/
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

def main (files : List String) : IO UInt32 := do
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
  for k in Tazuna.Kind.all.filter (·.info.e2e) do
    unless shown.contains k.name do
      IO.eprintln s!"No test/e2e case prints a {k.name} line. Add a case whose stdout shows one."
      ok := false
  return if ok then 0 else 1
