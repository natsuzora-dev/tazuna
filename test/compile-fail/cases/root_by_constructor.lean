-- A checked root built field by field from a spec check never saw.
import Tazuna.Cli.Check

open Tazuna

-- refused Cli.checkRoot root text
example (j : Trace.Wire) (c : Ir.CheckedSpec) : Cli.CheckedRoot := by
  constructor
  case ir => exact j
  case checked => exact c
  case models => exact []
