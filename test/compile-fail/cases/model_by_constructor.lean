-- A checked model built from parts check never made of a model function.
import Tazuna.Cli.Check

open Tazuna

-- refused Cli.checkModel s (Ir.DefsUses.of s.program.defs) name
example (s : Ir.Load.SpecLoad) (parts : Cli.ModelParts s.table s.places.Writes) : Cli.CheckedModel s := by
  constructor
  case toModelParts => exact parts
