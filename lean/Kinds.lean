import Tazuna.Cli.Explain

open Lean (Json)

/-- The fields of a printed line that `explain` does not name for its kind, or why the line names no kind. -/
def unexplained (text : String) : List String :=
  match Json.parse text with
  | .error e => [s!"not JSON: {e}"]
  | .ok j => match j.getObjValAs? String "kind" with
    | .error _ => ["no kind"]
    | .ok name => match Tazuna.Kind.all.find? (·.name == name) with
      | none => [s!"no kind is named {name}"]
      | some k =>
        let known := k.explanation.fields.map (·.key)
        let keys : List String := match j.getObj? with
          | .ok kvs => kvs.keys
          | .error _ => []
        (keys.filter fun key => key != "kind" && !known.contains key).map (s!"{name} has a field {·} explain does not name")

def targetsWithoutOneFinal (texts : List String) : List String := Id.run do
  let mut named : Array String := #[]
  let mut finals : Array String := #[]
  for text in texts do
    let .ok j := Json.parse text | continue
    let (.ok kind, .ok s, .ok t) := (j.getObjValAs? String "kind", j.getObjValAs? String "service", j.getObjVal? "target")
      | continue
    let key := s!"service {s}, target {t.compress}"
    if kind == "Target.final" then finals := finals.push key
    else if kind.startsWith "Explore." || kind.startsWith "Search." then named := named.push key
  let count (key : String) := (finals.filter (· == key)).size
  return ((named ++ finals).toList.eraseDups.filter (count · != 1)).map
    fun key => s!"{key} ends with {count key} Target.final lines, not one"

/-- Checks the test/e2e goldens it is given: each line names a kind and carries only fields `explain` names for it
(machine-readable output that explain documents); each target an explore or search line names, and any other with a
final line, ends with exactly one `Target.final` (one verdict per target); and every kind test/e2e covers shows on some
line (no kind of output goes untested end to end). -/
def main (files : List String) : IO UInt32 := do
  let mut ok := true
  let mut shown : Array String := #[]
  for file in files do
    let texts := ((← IO.FS.readFile file).splitOn "\n").filter (!·.isEmpty)
    for text in texts do
      if let .ok (j : Json) := Json.parse text then
        if let .ok (kind : String) := j.getObjValAs? String "kind" then shown := shown.push kind
    for problem in texts.flatMap unexplained ++ targetsWithoutOneFinal texts do
      IO.eprintln s!"{file}: {problem}"
      ok := false
  for k in Tazuna.Kind.all.filter (·.e2e) do
    unless shown.contains k.name do
      IO.eprintln s!"No test/e2e case prints a {k.name} line. Add a case whose stdout shows one."
      ok := false
  return if ok then 0 else 1
