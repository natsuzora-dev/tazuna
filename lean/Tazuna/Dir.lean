import Tazuna.Linter

/-! The engine's only writer: every file it creates, overwrites or deletes is a `Place` under one of its write targets,
and `#check_tazuna_writes` refuses any other compiled code that reaches a function that changes the file system, starts
a process or loads code. No name under a target's root is followed as a symbolic link: each operation refuses a place
one of whose names below the root is a link, so a link inside a target never takes a write or a delete outside it.

What a file system allows is stated here and nowhere else, so every platform takes the same files or refuses them with
the same line:
- A path tazuna creates or opens fits the platform's limit, counted with the working directory (`limits`): Windows opens
  no path longer than 259 UTF-16 units, macOS none longer than 1023 bytes, and every other system, taken to be Linux,
  none longer than 4095. No name may be longer than 255 bytes of UTF-8 on any platform, so a spec's names are taken or
  refused alike everywhere; Windows counts a name in UTF-16 units, and a character never has more of those than of
  bytes. `fits` refuses a longer one before the file system sees it or a directory is created for it, as no other check
  does, and the launcher, which writes the IR below `build/tazuna`, applies the same limits and line from the constants
  gen-dsl writes from these. Below `build/tazuna` the names have fixed shapes (`BuildFile`), so its paths are at most
  `buildLongest` characters below the root; the two directories below `examples` are named by the spec's names.
- No name is created twice, by this process or another: on Windows a deleted file keeps its name while any process
  still holds it open, as a virus scanner may a file just written, and creating a file of that name then fails as
  permission denied. Each file tazuna writes is first created under a fresh random name (`claim`). -/

namespace Tazuna.Dir

/-- Where the engine may create, overwrite and delete files. The working directory is the Gleam project's. -/
inductive WriteTarget where
  /-- `examples/generated` in the Gleam project, which holds the traces explore writes, the spec naming
  the files, and nothing else: tazuna owns all of it. -/
  | generated
  /-- `examples/generated_runs` in the Gleam project, which holds the runs generate writes, a directory a service, and
  nothing else: tazuna owns all of it. -/
  | generatedRuns
  /-- `build/tazuna` in the Gleam project, which holds the answer cache, the scripts z3 reads and what `replace` makes. -/
  | build

def WriteTarget.root : WriteTarget → System.FilePath
  | .generated => "examples/generated"
  | .generatedRuns => "examples/generated_runs"
  | .build => "build/tazuna"

/-- A file or directory under a write target: the target and the names from its root down. Made only here, so a place
below `build/tazuna` is a `BuildFile`'s. -/
structure Place where
  private mk ::
  target : WriteTarget
  names : List String

def Place.path (p : Place) : System.FilePath := p.names.foldl (fun at_ (n : String) => at_ / n) p.target.root

def generatedRuns (names : List String) : Place := ⟨.generatedRuns, names⟩

def generatedFile (names : List String) : Place := ⟨.generated, names⟩

/-- The place `rel` names below `examples/generated`, its names parted by `/`. -/
def generatedAt (rel : String) : Place := generatedFile (rel.splitOn "/")

/-- A content digest as a file name: 32 hex digits, 128 bits, enough to keep apart every content a cache holds. Its
fixed length bounds the paths below `build/tazuna`. -/
abbrev digestDigits : Nat := 32

structure Digest where
  chars : List Char
  length : chars.length = digestDigits

/-- The digest whose digits are the first `digestDigits` of `hex`, a SHA-256 in hex. -/
def Digest.of (hex : String) : Digest :=
  ⟨(hex.toList ++ List.replicate digestDigits '0').take digestDigits, by simp⟩

def Digest.name (d : Digest) : String := String.ofList d.chars

theorem Digest.name_length (d : Digest) : d.name.length = 32 := by simp [Digest.name, d.length]

/-- What tazuna keeps below `build/tazuna`. -/
inductive BuildFile where
  /-- The IR the launcher converts the root module whose name has the digest `root` to, and the engine reads. -/
  | ir (root : Digest)
  /-- The directory of the scripts z3 reads, each a scratch file. -/
  | scripts
  /-- The answer of the z3 build `z3` to the script `key`. -/
  | answer (z3 key : Digest)

def irSuffix : String := ".ir.json"

def BuildFile.names : BuildFile → List String
  | .ir r => [r.name ++ irSuffix]
  | .scripts => ["scripts"]
  | .answer z k => ["prove-cache", z.name, k.name ++ ".answer"]

def BuildFile.place (f : BuildFile) : Place := ⟨.build, f.names⟩

/-- The characters `names` add to their root's path, each with the separator before it. -/
def belowRoot (names : List String) : Nat := (names.map (·.length + 1)).sum

/-- The length of `claim`'s random part, so a claimed name is this and its suffix. -/
def claimLength : Nat := 16

/-- The longest path below `build/tazuna`, a cache answer. -/
def buildLongest : Nat := 85

private theorem fixedNames : "scripts".length = 7 ∧ "prove-cache".length = 11 ∧
    ".answer".length = 7 ∧ irSuffix.length = 8 := by decide

theorem BuildFile.below_le (f : BuildFile) : belowRoot f.names ≤ buildLongest := by
  obtain ⟨h1, h2, h3, h4⟩ := fixedNames
  cases f <;> simp [BuildFile.names, belowRoot, buildLongest, Digest.name_length, h1, h2, h3, h4]

/-- The directory a build file's own claimed files go in: the scripts, or the part file a cache file is written
through. -/
def BuildFile.dir : BuildFile → List String
  | .scripts => ["scripts"]
  | .ir _ => []
  | f => f.names.dropLast

theorem BuildFile.claimed_le (f : BuildFile) (name : String) (h : name.length ≤ claimLength + 5) :
    belowRoot (f.dir ++ [name]) ≤ buildLongest := by
  obtain ⟨h1, h2, -⟩ := fixedNames
  cases f <;> simp [BuildFile.dir, BuildFile.names, belowRoot, buildLongest, claimLength, Digest.name_length, h1, h2] at h ⊢ <;> omega

/-- A name that stays where it is: no `..` or `.`, and no separator. -/
def fileName? (n : String) : Bool :=
  !n.isEmpty && n != "." && n != ".." && !n.contains '/' && !n.contains '\\'

#guard (BuildFile.answer (.of "") (.of "")).names.all fileName?
#guard !(generatedAt "a/../../x").names.all fileName?
#guard !(generatedAt "s//x.jsonl").names.all fileName?

/-- A path's length as the platform counts it: UTF-16 units on Windows, bytes elsewhere. -/
def units (s : String) : Nat :=
  if System.Platform.isWindows then s.foldl (fun n c => n + if c.val > 0xFFFF then 2 else 1) 0 else s.utf8ByteSize

/-- What a file system takes: the longest path each platform opens, and the longest name, in bytes of UTF-8. -/
structure Limits where
  windows : Nat
  macos : Nat
  other : Nat
  name : Nat

def limits : Limits := ⟨259, 1023, 4095, 255⟩

def pathLimit : Nat :=
  if System.Platform.isWindows then limits.windows else if System.Platform.isOSX then limits.macos else limits.other

/-- Whether every platform takes `n` as the name of a file or directory. -/
def nameFits (n : String) : Bool := n.utf8ByteSize ≤ limits.name

#guard !nameFits (String.ofList (List.replicate 100 'あ'))
#guard nameFits (String.ofList (List.replicate 85 'あ'))

def pathTooLong (shown : String) : String :=
  s!"path too long: {shown}, which with the working directory passes this system's limit for a path, or has a name \
    longer than {limits.name} bytes, so tazuna writes nothing there"

/-- Refuses, before the file system sees them, the paths `paths` name below `root` in the working directory where one
passes the platform's limits. The line names `shown` parted by `/` on every platform, and not the working directory,
which is the machine's. -/
private def fits (root : System.FilePath) (paths : List (List String)) (shown : List String) : IO Unit := do
  let cwd ← IO.currentDir
  if paths.any fun names => (root.components ++ names).any (!nameFits ·) ||
      units (cwd / names.foldl (fun at_ (n : String) => at_ / n) root).toString > pathLimit then
    throw (.userError (pathTooLong ("/".intercalate (root.toString :: shown))))

/-- Refuses `p` where a name of it escapes the target or its path is too long. -/
private def Place.named (p : Place) : IO Unit := do
  if let some n := p.names.find? (!fileName? ·) then
    throw (.userError s!"{p.path} names {repr n} below {p.target.root}, which is no file name there, so tazuna writes \
      nothing at it")
  fits p.target.root [p.names] p.names

/-- Refuses `p` where a name of it escapes the target, its path is too long, or a name below the root is a symbolic
link. -/
def Place.guard (p : Place) : IO Unit := do
  p.named
  let mut at_ := p.target.root
  for n in p.names do
    at_ := at_ / n
    match ← at_.symlinkMetadata.toBaseIO with
    | .ok m =>
      if m.type == .symlink then
        throw (.userError s!"{at_} is a symbolic link: tazuna creates, overwrites and deletes no file through one")
    | .error (.noFileOrDirectory ..) => return
    | .error e => throw e

/-- The name `claim` gives a file: a fresh random part of `claimLength` hex digits, then `suffix`. -/
private def claimed (suffix : String) : IO String := do
  let r := (← IO.getRandomBytes (claimLength / 2).toUSize).foldl
    (fun s b => s ++ String.ofList ((Nat.toDigits 16 (b.toNat + 256)).drop 1)) ""
  return r ++ suffix

/-- Refuses a file named by `claimed suffix` in the directory `dir` where its path is too long, naming `shown`. -/
private def claimFits (dir : Place) (suffix : String) (shown : List String) : IO Unit :=
  fits dir.target.root [dir.names ++ [String.ofList (List.replicate claimLength '0') ++ suffix]] shown

/-- Creates a file holding `text` in the directory `dir`, named by `claimed suffix`, by an exclusive create that never
follows a link there. The text is flushed here, since closing a file reports no error: a disk with no room for it fails
the call, and the file goes. -/
private def claim (dir : Place) (suffix text : String) : IO System.FilePath := do
  let file := dir.path / (← claimed suffix)
  let written ← IO.FS.withFile file .writeNew fun h => (do h.putStr text; h.flush).toBaseIO
  if let .error e := written then
    IO.FS.removeFile file
    throw e
  return file

private def Place.dir (p : Place) : Place := { p with names := p.names.dropLast }

/-- Refuses, reading nothing at `p`, a file that `write` would refuse for its name or the length of a path. -/
def Place.fitsWhole (p : Place) : IO Unit := do
  p.named
  claimFits p.dir ".part" p.names

/-- Writes `text` to `p` whole: to a part file no other writer names, then renamed over `p`, so a killed or concurrent
run never leaves part of a file for the next run to read. Both paths are checked before any directory is created. -/
def Place.write (p : Place) (text : String) : IO Unit := do
  p.guard
  p.fitsWhole
  IO.FS.createDirAll p.dir.path
  let part ← claim p.dir ".part" text
  try IO.FS.rename part p.path catch e =>
    IO.FS.removeFile part
    throw e

/-- Runs `f` on a new file in the directory `p` that holds `text`, its name ending in `suffix`, and deletes it after. -/
def Place.scratch {α : Type} (p : Place) (suffix text : String) (f : System.FilePath → IO α) : IO α := do
  p.guard
  claimFits p suffix p.names
  IO.FS.createDirAll p.path
  let file ← claim p suffix text
  try f file finally IO.FS.removeFile file

def Place.remove (p : Place) : IO Unit := do
  p.guard
  if (← p.path.symlinkMetadata.toBaseIO) matches .ok _ then IO.FS.removeFile p.path

/-- Removes every entry under the directory `p`, keeping `p` itself. A symbolic link below it is an entry of its own
and never followed, as `rm -r` does: the link is removed, and not what it names. -/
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
        else IO.FS.removeFile e.path
  for d in found do
    if d != root then IO.FS.removeDir d

/-- Removes the directory `p` with all it holds. -/
private def Place.removeTree (p : Place) : IO Unit := do
  p.clear
  if ← p.path.isDir then IO.FS.removeDir p.path

/-- Makes `t` hold `files` and nothing else, each file by its names below the root and its text. A run that is killed or
fails on the way leaves the directory as it was, or gone, or whole, never some of the files: they are written to a new
directory below `build/tazuna`, which then takes the root's place.
Where the system refuses that move, the files are written in place, and only there can a killed run leave some of them:
where the root is a symbolic link or a mount, or `build` is on another file system, or, on Windows, another program
holds a file or the directory open, or the new directory's paths would be too long.
The old files are deleted only once the new ones are there, and what cannot be deleted stays below `build/tazuna`. -/
def WriteTarget.replace (t : WriteTarget) (files : List (List String × String)) : IO Unit := do
  let there := (← t.root.symlinkMetadata.toBaseIO).toOption.map (·.type)
  if files.isEmpty && there.isNone then return
  for (names, _) in files do Place.fitsWhole ⟨t, names⟩
  let made : Place := ⟨.build, ["staged", ← claimed ".new"]⟩
  let gone : Place := ⟨.build, ["staged", ← claimed ".old"]⟩
  let madeFiles := files.map fun (names, text) => ((⟨.build, made.names ++ names⟩ : Place), text)
  let short := (← (madeFiles.forM (·.1.fitsWhole)).toBaseIO) matches .ok _
  unless short && (there matches none | some .dir) do return ← inPlace
  try
    made.guard
    IO.FS.createDirAll made.path
    for (p, text) in madeFiles do p.write text
    if (← (move there.isSome made gone).toBaseIO) matches .error _ then inPlace
  finally discard made.removeTree.toBaseIO
  discard gone.removeTree.toBaseIO
where
  move (there : Bool) (made gone : Place) : IO Unit := do
    if there then IO.FS.rename t.root gone.path
    if let some above := t.root.parent then IO.FS.createDirAll above
    IO.FS.rename made.path t.root
  inPlace : IO Unit := do
    Place.clear ⟨t, []⟩
    for (names, text) in files do Place.write ⟨t, names⟩ text

/-- Starts `cmd` with no input, its standard output piped to the engine and its standard error dropped, so the engine
hands it no file to write. The engine starts only z3, on a script that names no output file. -/
def spawn (cmd : String) (args : Array String) :
    IO (IO.Process.Child { stdin := .null, stdout := .piped, stderr := .null }) :=
  IO.Process.spawn { cmd, args, stdin := .null, stdout := .piped, stderr := .null }

end Tazuna.Dir
