import Tazuna.Linter

/-! The engine's only writer: every file it creates, overwrites or deletes is a `Place` under one of its write targets,
and `#check_tazuna_writes` refuses a call in any other module that may change the file system. No name under a target's
root is followed as a symbolic link: each operation refuses a place one of whose names below the root is a link, so a
link inside a target never takes a write or a delete outside it.

What a file system allows is stated here and nowhere else, so every platform takes the same files or refuses them with
the same line:
- A path tazuna creates or opens fits the platform's limit, counted with the working directory (`limits`): Windows opens
  no path longer than 259 UTF-16 units, macOS none longer than 1023 bytes, and every other system, taken to be Linux,
  none longer than 4095. No name may be longer than 255 bytes of UTF-8 on any platform, so a spec's names are taken or
  refused alike everywhere; Windows counts a name in UTF-16 units, and a character never has more of those than of
  bytes. `fits` refuses a longer one before the file system sees it or a directory is created for it, as no other check
  does, and the launcher, which writes the spec's program below `build/tazuna`, applies the same limits and line, which
  `tables launcher` gives it.
- No name is created twice, by this process or another: on Windows a deleted file keeps its name while any process
  still holds it open, as a virus scanner may a file just written, and creating a file of that name then fails as
  permission denied. So each file is first created under a fresh random name (`claim`). -/

namespace Tazuna.Dir

/-- Where the engine may create, overwrite and delete files. The working directory is the Gleam project's, and tazuna
owns all that is in these directories. -/
inductive WriteTarget where
  | generated
  | generatedRuns
  | build

def WriteTarget.root : WriteTarget → System.FilePath
  | .generated => "examples/generated"
  | .generatedRuns => "examples/generated_runs"
  | .build => "build/tazuna"

/-- A target and the names from its root down. Made only here, so a place below `build/tazuna` is a `BuildFile`'s. -/
structure Place where
  private mk ::
  target : WriteTarget
  names : List String

def Place.path (p : Place) : System.FilePath := p.names.foldl (fun at_ (n : String) => at_ / n) p.target.root

def generatedRuns (names : List String) : Place := ⟨.generatedRuns, names⟩

def generatedFile (names : List String) : Place := ⟨.generated, names⟩

/-- 128 bits are enough to keep apart every content a cache holds. The fixed length bounds the paths below
`build/tazuna`. -/
abbrev digestDigits : Nat := 32

structure Digest where
  chars : List Char
  length : chars.length = digestDigits

def Digest.of (hex : String) : Digest :=
  ⟨(hex.toList ++ List.replicate digestDigits '0').take digestDigits, by simp⟩

def Digest.name (d : Digest) : String := String.ofList d.chars

theorem Digest.name_length (d : Digest) : d.name.length = 32 := by simp [Digest.name, d.length]

inductive BuildFile where
  /-- the spec in the root module whose name has this digest, as the launcher wrote it -/
  | program (root : Digest)
  | answer (z3 key : Digest)

def programSuffix : String := ".json"

def BuildFile.names : BuildFile → List String
  | .program r => [r.name ++ programSuffix]
  | .answer z k => ["prove-cache", z.name, k.name ++ ".answer"]

def BuildFile.place (f : BuildFile) : Place := ⟨.build, f.names⟩

/-- The characters that `names` add to their root's path, each name with the separator before it. -/
def belowRoot (names : List String) : Nat := (names.map (·.length + 1)).sum

def claimLength : Nat := 16

def buildLongest : Nat := 85

private theorem fixedNames : "prove-cache".length = 11 ∧ ".answer".length = 7 ∧ programSuffix.length = 5 := by decide

theorem BuildFile.below_le (f : BuildFile) : belowRoot f.names ≤ buildLongest := by
  obtain ⟨h1, h2, h3⟩ := fixedNames
  cases f <;> simp [BuildFile.names, belowRoot, buildLongest, Digest.name_length, h1, h2, h3]

def BuildFile.dir (f : BuildFile) : List String := f.names.dropLast

theorem BuildFile.claimed_le (f : BuildFile) (name : String) (h : name.length ≤ claimLength + 5) :
    belowRoot (f.dir ++ [name]) ≤ buildLongest := by
  obtain ⟨h1, -⟩ := fixedNames
  cases f <;> simp [BuildFile.dir, BuildFile.names, belowRoot, buildLongest, claimLength, Digest.name_length, h1] at h ⊢ <;> omega

def fileName? (n : String) : Bool :=
  !n.isEmpty && n != "." && n != ".." && !n.contains '/' && !n.contains '\\'

#guard (BuildFile.answer (.of "") (.of "")).names.all fileName?
#guard !["a", "..", "..", "x"].all fileName?
#guard !["s", "", "x.jsonl"].all fileName?

/-- A path's length as the platform counts it: UTF-16 units on Windows, bytes elsewhere. -/
def units (s : String) : Nat :=
  if System.Platform.isWindows then s.foldl (fun n c => n + if c.val > 0xFFFF then 2 else 1) 0 else s.utf8ByteSize

structure Limits where
  windows : Nat
  macos : Nat
  other : Nat
  name : Nat

def limits : Limits := ⟨259, 1023, 4095, 255⟩

def pathLimit : Nat :=
  if System.Platform.isWindows then limits.windows else if System.Platform.isOSX then limits.macos else limits.other

def nameFits (n : String) : Bool := n.utf8ByteSize ≤ limits.name

#guard !nameFits (String.ofList (List.replicate 100 'あ'))
#guard nameFits (String.ofList (List.replicate 85 'あ'))

def pathTooLong (shown : String) : String :=
  s!"path too long: {shown}, which with the working directory passes this system's limit for a path, or has a name \
    longer than {limits.name} bytes, so tazuna writes nothing there"

/-- Before the file system sees them, it refuses the paths `paths` below `root` of which one passes the platform's
limits. The line names `shown`, and not the working directory, which is the machine's. -/
private def fits (root : System.FilePath) (paths : List (List String)) (shown : List String) : IO Unit := do
  let cwd ← IO.currentDir
  if paths.any fun names => (root.components ++ names).any (!nameFits ·) ||
      units (cwd / names.foldl (fun at_ (n : String) => at_ / n) root).toString > pathLimit then
    throw (.userError (pathTooLong ("/".intercalate (root.toString :: shown))))

private def Place.named (p : Place) : IO Unit := do
  if let some n := p.names.find? (!fileName? ·) then
    throw (.userError s!"{p.path} names {repr n} below {p.target.root}, which is no file name there, so tazuna writes \
      nothing at it")
  fits p.target.root [p.names] p.names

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

private def claimed (suffix : String) : IO String := do
  let r := (← IO.getRandomBytes (claimLength / 2).toUSize).foldl
    (fun s b => s ++ String.ofList ((Nat.toDigits 16 (b.toNat + 256)).drop 1)) ""
  return r ++ suffix

private def claimFits (dir : Place) (suffix : String) (shown : List String) : IO Unit :=
  fits dir.target.root [dir.names ++ [String.ofList (List.replicate claimLength '0') ++ suffix]] shown

/-- An exclusive create, which never follows a link there. The text is flushed here, since closing a file reports no
error: a disk with no room for it fails the call, and the file goes. -/
private def claim (dir : Place) (suffix text : String) : IO System.FilePath := do
  let file := dir.path / (← claimed suffix)
  let written ← IO.FS.withFile file .writeNew fun h => (do h.putStr text; h.flush).toBaseIO
  if let .error e := written then
    IO.FS.removeFile file
    throw e
  return file

private def Place.dir (p : Place) : Place := { p with names := p.names.dropLast }

def Place.fitsWhole (p : Place) : IO Unit := do
  p.named
  claimFits p.dir ".part" p.names

/-- Writes to a file that no other writer names, which then is renamed to `p`, so a killed or concurrent run never
leaves part of a file for the next run to read. Both paths are checked before any directory is created. -/
def Place.write (p : Place) (text : String) : IO Unit := do
  p.guard
  p.fitsWhole
  IO.FS.createDirAll p.dir.path
  let part ← claim p.dir ".part" text
  try IO.FS.rename part p.path catch e =>
    IO.FS.removeFile part
    throw e

def Place.remove (p : Place) : IO Unit := do
  p.guard
  if (← p.path.symlinkMetadata.toBaseIO) matches .ok _ then IO.FS.removeFile p.path

/-- Removes all below `p` and keeps `p`. A symbolic link is removed, and what it names is not touched. -/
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

private def Place.removeTree (p : Place) : IO Unit := do
  p.clear
  if ← p.path.isDir then IO.FS.removeDir p.path

/-- A run that is killed or fails on the way leaves the directory as it was, or gone, or whole, never some of the files:
they are written to a new directory below `build/tazuna`, which then takes the root's place.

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

end Tazuna.Dir
