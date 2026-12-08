import Tazuna.Linter

/-! The engine's only writer: every file it creates, overwrites or deletes is a `Place` under one of its write targets,
and `#check_tazuna_writes` refuses any other compiled code that reaches a function that changes the file system, starts
a process or loads code. No name under a target's root is followed as a symbolic link: each operation refuses a place
one of whose names below the root is a link, so a link inside a target never takes a write or a delete outside it.

What a file system allows is stated here and nowhere else, so every platform takes the same files or refuses them with
the same line:
- A path tazuna creates or opens fits the platform's limit, counted with the working directory: Windows opens no path
  longer than 259 characters, macOS none longer than 1023 bytes, Linux none longer than 4095, and no name may be longer
  than 255. `Place.guard` refuses a longer one before the file system sees it, as no other check does. Below
  `build/tazuna` the names have fixed shapes (`BuildFile`), so its paths are at most `buildLongest` characters below
  the root; below a test input directory or `snapshots` the spec names the files.
- No name is created twice, by this process or another: on Windows a deleted file keeps its name while any process
  still holds it open, as a virus scanner may a file just written, and creating a file of that name then fails as
  permission denied. Each file tazuna writes is first created under a fresh random name (`claim`). -/

namespace Tazuna.Dir

/-- A tree of files the spec names: the traces explore and search write, and the snapshots test keeps. -/
inductive Tree where
  /-- The test input directory the command names. -/
  | testInputs (root : System.FilePath)
  | snapshots

/-- Where the engine may create, overwrite and delete files. The working directory is the Gleam project's. -/
inductive Target where
  | tree (t : Tree)
  /-- `build/tazuna` in the Gleam project, which holds the answer cache and the scripts z3 reads. -/
  | build

def Target.root : Target → System.FilePath
  | .tree (.testInputs root) => root
  | .tree .snapshots => "snapshots"
  | .build => "build/tazuna"

/-- A file or directory under a write target: the target and the names from its root down. Made only here, so a place
below `build/tazuna` is a `BuildFile`'s. -/
structure Place where
  private mk ::
  target : Target
  names : List String

def Place.path (p : Place) : System.FilePath := p.names.foldl (fun at_ (n : String) => at_ / n) p.target.root

/-- The tree's root. -/
def Tree.place (t : Tree) : Place := ⟨.tree t, []⟩

/-- The file `names` names, from the tree's root down. -/
def Tree.file (t : Tree) (names : List String) : Place := ⟨.tree t, names⟩

/-- The place `rel` names below the tree's root, its names parted by `/`. -/
def Tree.at (t : Tree) (rel : String) : Place := t.file (rel.splitOn "/")

/-- A content digest as a file name: 32 hex digits, 128 bits, enough to keep apart every content a cache holds. Its
fixed length bounds the paths below `build/tazuna`. -/
structure Digest where
  chars : List Char
  length : chars.length = 32

/-- The digest whose digits are the first 32 of `hex`, a SHA-256 in hex. -/
def Digest.of (hex : String) : Digest := ⟨(hex.toList ++ List.replicate 32 '0').take 32, by simp⟩

def Digest.name (d : Digest) : String := String.ofList d.chars

theorem Digest.name_length (d : Digest) : d.name.length = 32 := by simp [Digest.name, d.length]

/-- What the engine keeps below `build/tazuna`. -/
inductive BuildFile where
  /-- The directory of the scripts z3 reads, each a scratch file. -/
  | scripts
  /-- The answer of the z3 build `z3` to the script `key`. -/
  | answer (z3 key : Digest)
  /-- The script whose answer is the question `key`'s, for the z3 build `z3`. -/
  | direct (z3 key : Digest)

def BuildFile.names : BuildFile → List String
  | .scripts => ["scripts"]
  | .answer z k => ["prove-cache", z.name, k.name ++ ".answer"]
  | .direct z k => ["prove-cache", z.name, "direct", k.name]

def BuildFile.place (f : BuildFile) : Place := ⟨.build, f.names⟩

/-- The characters `names` add to their root's path, each with the separator before it. -/
def belowRoot (names : List String) : Nat := (names.map (·.length + 1)).sum

/-- The length of `claim`'s random part, so a claimed name is this and its suffix. -/
def claimLength : Nat := 16

/-- The longest path below `build/tazuna`, a cache answer or a direct entry. -/
def buildLongest : Nat := 85

private theorem fixedNames : "scripts".length = 7 ∧ "prove-cache".length = 11 ∧ "direct".length = 6 ∧
    ".answer".length = 7 := by decide

theorem BuildFile.below_le (f : BuildFile) : belowRoot f.names ≤ buildLongest := by
  obtain ⟨h1, h2, h3, h4⟩ := fixedNames
  cases f <;> simp [BuildFile.names, belowRoot, buildLongest, Digest.name_length, h1, h2, h3, h4]

/-- The directory a build file's own claimed files go in: the scripts, or the part file a cache file is written
through. -/
def BuildFile.dir : BuildFile → List String
  | .scripts => ["scripts"]
  | f => f.names.dropLast

/-- A claimed file, its suffix `.part` or `.smt2`, is no longer than the longest build file. -/
theorem BuildFile.claimed_le (f : BuildFile) (name : String) (h : name.length ≤ claimLength + 5) :
    belowRoot (f.dir ++ [name]) ≤ buildLongest := by
  obtain ⟨h1, h2, h3, -⟩ := fixedNames
  cases f <;> simp [BuildFile.dir, BuildFile.names, belowRoot, buildLongest, claimLength, Digest.name_length, h1, h2,
    h3] at h ⊢ <;> omega

/-- A name that stays where it is: no `..` or `.`, and no separator. -/
def fileName? (n : String) : Bool :=
  !n.isEmpty && n != "." && n != ".." && !n.contains '/' && !n.contains '\\'

#guard (BuildFile.answer (.of "") (.of "")).names.all fileName?
#guard !(Tree.snapshots.at "a/../../x").names.all fileName?
#guard !(Tree.snapshots.at "s//x.jsonl").names.all fileName?

/-- A path's length as the platform counts it: UTF-16 units on Windows, bytes elsewhere. -/
def units (s : String) : Nat :=
  if System.Platform.isWindows then s.foldl (fun n c => n + if c.val > 0xFFFF then 2 else 1) 0 else s.utf8ByteSize

/-- The longest path the platform opens. -/
def pathLimit : Nat :=
  if System.Platform.isWindows then 259 else if System.Platform.isOSX then 1023 else 4095

/-- The longest name of one file or directory every platform takes. -/
def nameLimit : Nat := 255

/-- Refuses to create or open the file `names` names below `root`, in the working directory, past the platform's
limits. The line names the file by its names parted by `/` on every platform, and not the working directory, which is
the machine's. -/
private def fits (root : System.FilePath) (names : List String) : IO Unit := do
  let file := names.foldl (fun at_ (n : String) => at_ / n) root
  if (root.components ++ names).any (units · > nameLimit) || units ((← IO.currentDir) / file).toString > pathLimit then
    throw (.userError s!"path too long: {"/".intercalate (root.toString :: names)}, which with the working directory \
      passes this system's limit for a path, or has a name longer than {nameLimit} characters, so tazuna writes \
      nothing there")

/-- Refuses `p` where a name of it escapes the target, its path is too long, or a name below the root is a symbolic
link. -/
def Place.guard (p : Place) : IO Unit := do
  if let some n := p.names.find? (!fileName? ·) then
    throw (.userError s!"{p.path} names {repr n} below {p.target.root}, which is no file name there, so tazuna writes \
      nothing at it")
  fits p.target.root p.names
  let mut at_ := p.target.root
  for n in p.names do
    at_ := at_ / n
    match ← at_.symlinkMetadata.toBaseIO with
    | .ok m =>
      if m.type == .symlink then
        throw (.userError s!"{at_} is a symbolic link: tazuna creates, overwrites and deletes no file through one")
    | .error _ => return

/-- Creates a file holding `text` in the directory `dir`, named a fresh random `r` then `suffix`, by an exclusive create
that never follows a link there. -/
private def claim (dir : Place) (suffix text : String) : IO System.FilePath := do
  let r := (← IO.getRandomBytes (claimLength / 2).toUSize).foldl
    (fun s b => s ++ String.ofList ((Nat.toDigits 16 (b.toNat + 256)).drop 1)) ""
  let file := dir.path / (r ++ suffix)
  fits dir.target.root (dir.names ++ [r ++ suffix])
  IO.FS.withFile file .writeNew (·.putStr text)
  return file

/-- Writes `text` to `p` whole: to a part file no other writer names, then renamed over `p`, so a killed or concurrent
run never leaves part of a file for the next run to read. -/
def Place.write (p : Place) (text : String) : IO Unit := do
  p.guard
  let dir : Place := { p with names := p.names.dropLast }
  IO.FS.createDirAll dir.path
  IO.FS.rename (← claim dir ".part" text) p.path

/-- Runs `f` on a new file in the directory `p` that holds `text`, its name ending in `suffix`, and deletes it after. -/
def Place.scratch {α : Type} (p : Place) (suffix text : String) (f : System.FilePath → IO α) : IO α := do
  p.guard
  IO.FS.createDirAll p.path
  let file ← claim p suffix text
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
