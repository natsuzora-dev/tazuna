import Tazuna.Linter

/-! The engine's only writer: every file it creates, overwrites or deletes is a `Place` under one of its write targets,
and `#check_tazuna_writes` refuses any other compiled code that reaches a function that changes the file system, starts
a process or loads code. No name under a target's root is followed as a symbolic link: each operation refuses a place
one of whose names below the root is a link, so a link inside a target never takes a write or a delete outside it. -/

namespace Tazuna.Dir

/-- Where the engine may create, overwrite and delete files. The working directory is the Gleam project's. -/
inductive Target where
  /-- The test input directory the command names. -/
  | testInputs (root : System.FilePath)
  | snapshots
  /-- `build/tazuna` in the Gleam project, which holds the answer cache and the scripts z3 reads. -/
  | build

def Target.root : Target → System.FilePath
  | .testInputs root => root
  | .snapshots => "snapshots"
  | .build => "build/tazuna"

/-- A file or directory under a write target: the target and the names from its root down. -/
structure Place where
  target : Target
  names : List String := []

/-- The place `rel` names below `p`, its names parted by `/`. -/
instance : HDiv Place String Place where
  hDiv p rel := { p with names := p.names ++ rel.splitOn "/" }

/-- The place `rel` names below the target's root, its names parted by `/`. -/
def Target.at (t : Target) (rel : String) : Place := ({ target := t } : Place) / rel

def Place.path (p : Place) : System.FilePath := p.names.foldl (fun at_ (n : String) => at_ / n) p.target.root

/-- A name that stays where it is: no `..` or `.`, and no separator. -/
def fileName? (n : String) : Bool :=
  !n.isEmpty && n != "." && n != ".." && !n.contains '/' && !n.contains '\\'

#guard (Target.build.at "prove-cache/a.answer").names.all fileName?
#guard !(Target.build.at "a/../../x").names.all fileName?
#guard !(Target.snapshots.at "s//x.jsonl").names.all fileName?

/-- Refuses `p` where a name of it escapes the target or one below the root is a symbolic link. -/
def Place.guard (p : Place) : IO Unit := do
  if let some n := p.names.find? (!fileName? ·) then
    throw (.userError s!"{p.path} names {repr n} below {p.target.root}, which is no file name there, so tazuna writes \
      nothing at it")
  let mut at_ := p.target.root
  for n in p.names do
    at_ := at_ / n
    match ← at_.symlinkMetadata.toBaseIO with
    | .ok m =>
      if m.type == .symlink then
        throw (.userError s!"{at_} is a symbolic link: tazuna creates, overwrites and deletes no file through one")
    | .error _ => return

/-- Creates a file holding `text` in the directory `dir`, named a fresh random `r` then `suffix`, by an exclusive create
that never follows a link there. No name is used twice, by this process or another: on Windows a deleted file keeps its
name while any process still holds it open, as a virus scanner may a file just written, and creating a file of that
name then fails as permission denied. -/
private def claim (dir : System.FilePath) (suffix text : String) : IO System.FilePath := do
  let r := (← IO.getRandomBytes 8).foldl (fun s b => s ++ String.ofList ((Nat.toDigits 16 (b.toNat + 256)).drop 1)) ""
  let file := dir / (r ++ suffix)
  IO.FS.withFile file .writeNew (·.putStr text)
  return file

/-- Writes `text` to `p` whole: to a part file no other writer names, then renamed over `p`, so a killed or concurrent
run never leaves part of a file for the next run to read. The part file's name does not repeat `p`'s: Windows opens no
path longer than 259 characters, and a cache answer's path, two digests deep, leaves a working directory little room. -/
def Place.write (p : Place) (text : String) : IO Unit := do
  p.guard
  let file := p.path
  let dir := ({ p with names := p.names.dropLast } : Place).path
  IO.FS.createDirAll dir
  IO.FS.rename (← claim dir ".part" text) file

/-- Runs `f` on a new file in the directory `p` that holds `text`, its name ending in `suffix`, and deletes it after. -/
def Place.scratch {α : Type} (p : Place) (suffix text : String) (f : System.FilePath → IO α) : IO α := do
  p.guard
  IO.FS.createDirAll p.path
  let file ← claim p.path suffix text
  try f file finally IO.FS.removeFile file

def Place.remove (p : Place) : IO Unit := do
  p.guard
  if (← p.path.symlinkMetadata.toBaseIO) matches .ok _ then IO.FS.removeFile p.path

/-- Removes the `.jsonl` files under `p` and the directories that leaves empty. A symbolic link below it is an entry of
its own and never followed, as `rm -r` does. -/
def Place.clear (p : Place) : IO Unit := do
  p.guard
  let root := p.path
  unless ← root.isDir do return
  let mut todo := [root]
  -- Each directory comes before the one it was found in, so emptying in this order reaches children first.
  let mut found : List System.FilePath := []
  repeat
    match todo with
    | [] => break
    | d :: rest =>
      todo := rest
      found := d :: found
      for e in ← d.readDir do
        let type := (← e.path.symlinkMetadata).type
        if type == .dir then todo := e.path :: todo
        else if type != .symlink && e.path.extension == some "jsonl" then IO.FS.removeFile e.path
  for d in found do
    if d != root && (← d.readDir).isEmpty then IO.FS.removeDir d

/-- Starts `cmd` with no input, its standard output piped to the engine and its standard error dropped, so the engine
hands it no file to write. The engine starts only z3, on a script that names no output file. -/
def spawn (cmd : String) (args : Array String) :
    IO (IO.Process.Child { stdin := .null, stdout := .piped, stderr := .null }) :=
  IO.Process.spawn { cmd, args, stdin := .null, stdout := .piped, stderr := .null }

end Tazuna.Dir
