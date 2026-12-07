-- A checked model built from parts check never made of a model function.
import Tazuna.Cli.Model

open Tazuna

-- refused
example (parts : Cli.ModelParts) : Cli.CheckedModel := by
  constructor
  case toModelParts => exact parts
