-- A checked root built field by field from a spec check never saw.
import Tazuna.Cli.Check

open Tazuna

-- refused Cli.checkRoot "m" text
example (parts : Cli.RootParts) : Cli.CheckedRoot := by
  constructor
  case root => exact "m"
  case toRootParts => exact parts
