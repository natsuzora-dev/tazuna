import EngineCheck.Explore
import EngineCheck.Gleam
import EngineCheck.Prove
import EngineCheck.Solver
import EngineCheck.Verify

/-! What is asked of the engine that no theorem says, each part with what it takes in its own module. `scripts/check`
runs them. -/

def main (args : List String) : IO UInt32 := match args with
  | "gleam" :: args => EngineCheck.Gleam.main args
  | "solver" :: args => EngineCheck.Solver.main args
  | "prove" :: args => EngineCheck.Prove.main args
  | "explore" :: args => EngineCheck.Explore.main args
  | "verify" :: args => EngineCheck.Verify.main args
  | _ => do IO.eprintln "engine-check gleam | solver | prove | explore | verify, each with its own"; return 2
