-- A checked root with another spec put in place of the one check made of its IR.
import Tazuna.Cli.Model

open Tazuna

-- refused Cli.checkRoot root text
example (r : Cli.CheckedRoot) (c : Ir.CheckedSpec) : Cli.CheckedRoot := { r with checked := c }
