import Tazuna.Cli.Check
import Tazuna.Explore.Generate

namespace Tazuna.Cli

open Tazuna.Ir Tazuna.Ir.Step Tazuna.Trace Tazuna.Explore

/-- The text is that of a trace of the service that `verify`'s comparison with the spec passes, unless it stops at the
model's try limit first. -/
def PassesVerify {T : Program} (v : ServiceV T) [Runnable v] (text : String) : Prop :=
  ∃ tr : TraceFile, text = tr.text ∧ tr.service = v.name ∧
    ∀ tryLimit, (∀ k, replayAt v tryLimit tr.numbered ≠ .tryLimit k) → replayAt v tryLimit tr.numbered = .passed

/-- The text of the run on `xs`, made by running it again from the start, whatever chose it. -/
def runText {T : Program} {v : ServiceV T} [Runnable v] (chk : Ir.Checked v) (xs : List (Input v)) : Except String String :=
  match foundTrace chk xs with
  | .ok tr => .ok tr.text
  | .error e => .error s!"a run generate chose for {v.name} {e}, so no run is written"

theorem runText_passes {T : Program} {v : ServiceV T} [Runnable v] {chk : Ir.Checked v} (hv : v.Equivariant)
    {xs : List (Input v)} {text : String} (h : runText chk xs = .ok text) : PassesVerify v text := by
  unfold runText at h
  split at h
  · rename_i tr htr
    cases h
    exact ⟨tr, rfl, foundTrace_service htr, fun tryLimit hl => (replayAt_iff chk tryLimit _ hl).2 (foundTrace_reads hv htr)⟩
  · cases h

/-- A service's runs as they are written: each file's name and text, and the line that says what they hold. -/
structure WrittenRuns where
  service : String
  files : List (String × String)
  line : LineOf .generateWritten

def WrittenRuns.place (s : WrittenRuns) (name : String) : Dir.Place := Dir.generatedRuns [s.service, name]

/-- The name of the `i`-th run's file, from 0: every number as long as the last one, so the names sort as the runs. -/
def runFile (i : Nat) : String :=
  let digits (n : Nat) : String := toString n
  "".pushn '0' ((digits runCount).length - (digits (i + 1)).length) ++ digits (i + 1) ++ ".jsonl"

#guard [0, 8, 9, 49].map runFile == ["01.jsonl", "09.jsonl", "10.jsonl", "50.jsonl"]

def writtenRuns {c : CheckedRoot} (cm : CheckedModel c.spec) (seed : UInt64) (sv : CheckedService c.spec.checked) :
    Except String WrittenRuns := do
  let v := sv.v
  let sc := (cm.scope v sv.mem).1
  let tries := triesOf c.spec.load.rooted.root sc v
  let g := Ground.of v sv.L.written tries
  let (runs, shown) := runsOf g seed
  let texts ← runs.mapM (runText (c.spec.checked.checked v sv.mem))
  let taken := groups g.kinds shown (0 < ·)
  let left := groups g.kinds shown (· == 0)
  return {
    service := v.name
    files := texts.zipIdx.map fun (text, i) => (runFile i, text)
    line := LineOf.generateWritten v.name cm.name (advancesOf sc) sv.b (valuesTried tries v) seed texts.length
      (runs.map (·.length)).sum (linePath (Dir.generatedRuns [v.name]).path)
      (taken.map fun (kind, shows, before) => ⟨kind, shows, before.map fun (b, n) => (b, some n)⟩)
      (left.map fun (kind, shows, before) => ⟨kind, shows, before.map fun (b, _) => (b, none)⟩)
      (g.kinds.filter fun k => !taken.any (·.1 == k)) }

/-- Every file generate writes for a service holds a run that `verify` passes. What the line counts and lists of the runs
is computed and not proved. -/
theorem writtenRuns_pass {c : CheckedRoot} {cm : CheckedModel c.spec} {seed : UInt64} {sv : CheckedService c.spec.checked}
    {r : WrittenRuns} (h : writtenRuns cm seed sv = .ok r) : ∀ file ∈ r.files, PassesVerify sv.v file.2 := by
  unfold writtenRuns at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i texts ht
    cases h
    intro file hf
    obtain ⟨⟨text, i⟩, hm, rfl⟩ := List.mem_map.1 hf
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.fst_mem_of_mem_zipIdx hm)
    obtain ⟨_, he⟩ := List.mapM_except_getElem _ ht k (List.mapM_except_length _ ht ▸ hk)
    exact runText_passes sv.sound.equivariant he

/-- Writes the runs of every service, a task each. The runs of an earlier call go only once all of these are made and the
path of each is known to fit. -/
def generate (model : String) (seed : UInt64) (c : CheckedRoot) : CliM Unit := do
  let some cm ← c.model model | return
  let tasks := cm.services.map fun sv => Task.spawn fun _ => writtenRuns cm seed sv
  match tasks.mapM (·.get) with
  | .error e => internal e
  | .ok services =>
    for s in services do
      for (name, _) in s.files do (s.place name).fitsWhole
    (Dir.generatedRuns []).clear
    for s in services do
      for (name, text) in s.files do (s.place name).write text
      emit s.line

end Tazuna.Cli
