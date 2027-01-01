import Tazuna.Sha256
import Tazuna.Toolchain

/-! The one module of the engine that starts a process. It starts one file, the z3 beside the engine, where that is
an official build of the one version that tazuna is checked with, and always with the same arguments: z3 then reads
what it is sent and prints its answers, both through a pipe. Nothing here knows what is said.

`Tazuna.Trust` lists this module and lets no other start or write to a process. -/

namespace Tazuna

/-- A z3 executable whose hash is that of an official build. Only `Z3.beside` makes one. A file that changed after
it was read is outside what the type can say. -/
structure Z3 where
  private mk ::
  path : String
  /-- the SHA-256 of the executable, which says which build answers -/
  digest : String

/-- The z3 beside the engine, and none from anywhere else, so no `PATH` decides which one answers. The path is made
absolute once, so the file that is read here is the one that is started. No message names a directory of the
machine. -/
def Z3.beside : IO Z3 := do
  let path := (← IO.appDir) / (if System.Platform.isWindows then "z3.exe" else "z3")
  unless ← path.pathExists do
    throw (.userError s!"there is no z3 beside the engine: put the official Z3 {z3Version} build there")
  let path ← IO.FS.realPath path
  let digest := Sha256.hex (← IO.FS.readBinFile path)
  unless z3Builds.contains digest do
    throw (.userError s!"the z3 beside the engine is not an official Z3 {z3Version} build that tazuna is checked \
      with: put that build there, or, where tazuna fetched the engine, delete tazuna/<version>/<platform>/ in the \
      user cache directory, and the next run fetches both again")
  return ⟨path.toString, digest⟩

/-- A z3 at work. -/
structure Z3.Running where
  private mk ::
  private child : IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .null }

/-- Runs `f` with this many z3 at work, and ends them after it. They are started one after another: on Windows and
macOS a process that starts takes with it each pipe that is just being made for another, which would then stay open
after its z3 ended. Where the engine is killed, each z3 ends as it has read all that was sent. -/
def Z3.run {α : Type} (z : Z3) (n : Nat) (f : Array Running → IO α) : IO α := go n #[]
where
  go : Nat → Array Running → IO α
    | 0, zs => f zs
    | n + 1, zs => do
      let child ← IO.Process.spawn
        { cmd := z.path, args := #["-in"], stdin := .piped, stdout := .piped, stderr := .null }
      try go n (zs.push ⟨child⟩) finally
        child.kill
        discard child.wait

namespace Z3.Running

def send (z : Running) (text : String) : IO Unit := do
  z.child.stdin.putStr text
  z.child.stdin.flush

/-- What each line that it prints ends with. -/
def lineEnd : String := if System.Platform.isWindows then "\r\n" else "\n"

/-- The next line that it prints, and nothing once it has ended. -/
def line (z : Running) : IO String := z.child.stdout.getLine

/-- Ends it: whoever waits for a line of it is given nothing. -/
def stop (z : Running) : IO Unit := z.child.kill

end Z3.Running

end Tazuna
