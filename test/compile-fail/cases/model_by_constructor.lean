-- A checked model built from parts check never made of a model function.
import Tazuna.Cli.Check

open Tazuna

variable (s : Cli.SpecParts) (parts : Cli.ModelParts s) (name : String) (root : s.load.program.Global Ir.Load.modelTy)

-- refused Cli.checkModel s s.load.program.uses name root
example : Cli.CheckedModel s := by refine ⟨parts, name, root, ?_⟩
