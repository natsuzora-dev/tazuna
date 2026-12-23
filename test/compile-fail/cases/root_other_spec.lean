-- A checked root with another spec put in place of the one check made of its IR.
import Tazuna.Cli.Check

open Tazuna

-- refused Cli.checkRoot r.root text
example (r : Cli.CheckedRoot) (c : Ir.CheckedSpec r.load.table r.load.places.Writes) : Cli.CheckedRoot := { r with checked := c }
