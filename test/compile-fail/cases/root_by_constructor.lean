-- A checked root built field by field from a spec check never saw.
import Tazuna.Cli.Check

open Tazuna

-- refused Cli.checkRoot "m" text
example (j : Trace.Wire) (T : List Ir.TypeDecl) (c : Ir.CheckedSpec T) : Cli.CheckedRoot := by
  constructor
  case root => exact "m"
  case ir => exact j
  case T => exact T
  case checked => exact c
  case models => exact []
