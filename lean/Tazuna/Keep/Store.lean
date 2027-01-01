import Tazuna.Keep.Kept
import Tazuna.Dir
import Std.Sync.Mutex

/-! The answers that are kept, by the key of their question: those of this run, and those that runs before it left
in `build/tazuna`. A file that does not read counts as none. -/

namespace Tazuna.Keep

open Tazuna.Prove

/-- Who answers a question: whoever asks this, or another who does it or did it before. -/
inductive Turn where
  | mine (answer : IO.Promise (Option Kept))
  /-- none where that one failed -/
  | another (answer : Task (Option Kept))

structure Store where
  /-- the build of z3 that answers, where answers are kept in files -/
  files : Option String
  known : Std.Mutex (Std.HashMap String (IO.Promise (Option Kept)))

namespace Store

def new (files : Option String) : BaseIO Store := return ⟨files, ← Std.Mutex.new ∅⟩

private def place (z3 key : String) : Dir.Place := (Dir.BuildFile.answer (.of z3) (.of key)).place

/-- What a run before this one left. -/
def left (s : Store) (key : String) : IO (Option Kept) := do
  let some z3 := s.files | return none
  let path := (place z3 key).path
  unless ← path.pathExists do return none
  return (String.fromUTF8? (← IO.FS.readBinFile path)).bind Kept.read

/-- Leaves it for the next run. Another run may read or write the same file, and Windows replaces no file that
someone reads: then the answer that is there stays. -/
def leave (s : Store) (key : String) (k : Kept) : IO Unit := do
  let some z3 := s.files | return
  let p := place z3 key
  try p.write k.write catch e => unless ← p.path.pathExists do throw e

/-- Who is told that it is theirs has to answer, with none where they fail. -/
def turn (s : Store) (key : String) : IO Turn := do
  let mine ← IO.Promise.new
  s.known.atomically do
    let m ← get
    match m[key]? with
    | some p => return .another (p.result?.map Option.join)
    | none => set (m.insert key mine); return .mine mine

end Store

end Tazuna.Keep
