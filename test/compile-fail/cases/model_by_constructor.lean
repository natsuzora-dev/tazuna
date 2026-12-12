-- A checked model built from parts check never made of a model function.
import Tazuna.Cli.Check

open Tazuna

-- refused Cli.checkModel j root name
example (parts : Cli.ModelParts) : Cli.CheckedModel := by
  constructor
  case toModelParts => exact parts
