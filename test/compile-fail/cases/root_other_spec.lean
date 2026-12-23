-- A checked root with another spec put in place of the one check made of its IR.
import Tazuna.Cli.Check

open Tazuna

-- refused Cli.checkRoot r.root text
example (r : Cli.CheckedRoot) (other : Cli.SpecParts) : Cli.CheckedRoot := { r with spec := other, models := [] }
