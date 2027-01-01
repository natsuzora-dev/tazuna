import Lean.Elab.Command
import Lean.Meta.Tactic.Simp.SimpTheorems
import Main
import Tazuna.Trust
import Tazuna.All

/-! The whole-program checks of the engine, in the one module that reaches all of it, `Main` included: its trusted
base is Lean's kernel, compiler and library, nothing that it declares adds to that, and each theorem has a use. -/

#check_tazuna_axioms
#check_tazuna_links Tazuna.All
#check_tazuna_writes Main

open Lean Elab Command

/-- A theorem that Lean made of a declaration. -/
def generatedTheorem (env : Environment) : Name → Bool
  | n@(.str p s) => s.startsWith "eq_" ||
    s ∈ ["eq", "inj", "injEq", "sizeOf_spec", "congr_simp", "brecOn", "ofNat_ctorIdx"] || n.isInternal ||
    (getStructureInfo? env p).any (·.fieldNames.contains (.mkSimple s))
  | _ => true

/-- The theorems that `explain` names. -/
def explained : List Name := Tazuna.Kinds.all.flatMap fun k => match (Tazuna.Kinds.info k).basis with
  | .theorems names _ => names
  | _ => []

/-- Every theorem is used by the engine, by a theorem that `explain` names, or by one of these, which are there for
the reader: what they say is the reason for what the code beside them does. `simp` uses a lemma proved by `rfl`
without naming it in the proof, so those are not checked. -/
elab "#check_tazuna_reach" : command => do
  let env ← getEnv
  let tops := [
    ``Tazuna.Ask.Ty.key_inj,
    ``Tazuna.Dir.BuildFile.below_le, ``Tazuna.Dir.BuildFile.claimed_le,
    ``Tazuna.Gleam.div_add_mod, ``Tazuna.Gleam.div_zero, ``Tazuna.Gleam.mod_zero,
    ``Tazuna.Keep.Kept.recall_proof,
    ``Tazuna.Kinds.Exit.mem_all, ``Tazuna.Kinds.mem_all,
    ``Tazuna.Meaning.Odd.mute_cannot,
    ``Tazuna.Meaning.Parts.text_inj, ``Tazuna.Meaning.Target.parts_inj,
    ``Tazuna.Meaning.mayWait_iff, ``Tazuna.Meaning.waiting_at_once,
    ``Tazuna.Meaning.Reached.fits, ``Tazuna.Meaning.new_id_is_new,
    ``Tazuna.Prove.proof_of_proved,
    ``Tazuna.Prove.all_alone, ``Tazuna.Prove.holds_alone, ``Tazuna.Prove.word_alone,
    ``Tazuna.Say.anyOf_some,
    ``Tazuna.Sha256.space_not_mem_hex,
    ``Tazuna.Smt.read_text, ``Tazuna.Smt.script_sound,
    ``Tazuna.Trace.Line.read_write, ``Tazuna.Trace.Line.write_obj, ``Tazuna.Trace.numberOf_inj,
    ``Tazuna.Verify.always_logged, ``Tazuna.Verify.done_logged, ``Tazuna.Verify.ownDone_logged,
    ``Tazuna.Verify.promise_logged]
  let explained := explained.eraseDups
  let said := tops ++ explained
  for n in said do
    unless (env.find? n) matches some (.thmInfo _) do throwError "{n} is no theorem"
  let mut used : NameSet := {}
  let mut ofOthers : NameSet := {}
  let mut todo := `main :: said
  repeat
    let n :: rest := todo | break
    todo := rest
    if used.contains n then continue
    used := used.insert n
    let some ci := env.find? n | throwError "{n} is missing"
    -- A theorem of a mutual block uses the others of it, which is no use by another.
    let block := match ci with
      | .thmInfo t => t.all
      | _ => [n]
    let uses := ci.getUsedConstantsAsSet.toList
    ofOthers := uses.foldl (fun acc m => if block.contains m then acc else acc.insert m) ofOthers
    todo := (uses ++ block).filter (!used.contains ·) ++ todo
  let inner := tops.filter fun n => ofOthers.contains n || explained.contains n
  unless inner.isEmpty do throwError "these have a use, so they need not stand in the list: {inner}"
  let mut unused := #[]
  for (n, ci) in env.constants.toList do
    unless (`Tazuna).isPrefixOf n && ci matches .thmInfo _ do continue
    if used.contains n || generatedTheorem env n then continue
    if (← liftCoreM (Meta.isRflTheorem n)) then continue
    unused := unused.push n
  unless unused.isEmpty do
    throwError "nothing uses these theorems; delete them or name their use: {unused.qsort (·.toString < ·.toString)}"

#check_tazuna_reach
