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

/-- The targets of a file's lines that do not end with exactly one `Target.final`: each target an explore or search
line names, as explore and search print one line per target they take, and each target with more than one. -/
def unfinal (texts : List String) : List String := Id.run do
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

/-- With no arguments, prints the name of every output kind test/e2e has a case of, one per line. With `--lines` and
files, checks that each line of each file names a kind and carries only fields `explain` names for it, and that each
target an explore or search line names, and any other with a final line, ends with exactly one `Target.final`. -/
def main : List String → IO UInt32
  | [] => do
    (Tazuna.Kind.all.filter (·.e2e)).forM fun k => IO.println k.name
    return 0
  | "--lines" :: files => do
    let mut ok := true
    for file in files do
      let texts := ((← IO.FS.readFile file).splitOn "\n").filter (!·.isEmpty)
      for problem in texts.flatMap unexplained ++ unfinal texts do
        IO.eprintln s!"{file}: {problem}"
        ok := false
    return if ok then 0 else 1
  | _ => do
    IO.eprintln "usage: kinds [--lines <file>...]"
    return 3
