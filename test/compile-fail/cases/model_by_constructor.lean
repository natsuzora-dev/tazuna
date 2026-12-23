-- A checked model built from parts check never made of a model function.
import Tazuna.Cli.Check

open Tazuna

-- refused Cli.checkModel s s.load.program.uses name root
example (s : Cli.SpecParts) (parts : Cli.ModelParts s) : Cli.CheckedModel s := by
  constructor
  case toModelParts => exact parts
