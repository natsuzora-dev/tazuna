-- A checked model built from parts check never made of a model function.
import Tazuna.Cli.Check

open Tazuna

-- refused Cli.checkModel s (Ir.DefsUses.of s.program.defs) name
example (T : List Ir.TypeDecl) (parts : Cli.ModelParts T) : Cli.CheckedModel T := by
  constructor
  case toModelParts => exact parts
