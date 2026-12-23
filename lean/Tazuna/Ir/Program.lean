import Tazuna.Ir.Table
import Tazuna.Ir.ExprWithin

namespace Tazuna.Ir

/-- A loaded program: its definitions, each at a ground type of the table, and the table as loading checked it. -/
structure Program (T : TypeTable) (rootTy : Ty) where
  globals : List Ty
  defs : Defs T globals
  /-- Each global's name, as its sites name their global: the function or constant the user wrote, with its module. -/
  names : GlobalTable String globals
  root : Var globals rootTy
  /-- The types the spec declares, each with the construct that declares it. -/
  declared : List (Declaration × NodeRef)
  declared_eq : declared.map (·.1) = T.declarations
  table : TableOk T
  ok : defs.All (Ty.Ok T true)
  sites : defs.siteNames.Nodup

structure Program.Placed {T : TypeTable} {r : Ty} (W : NodeRef → Prop) (p : Program T r) : Prop where
  defs : p.defs.Placed W
  declared : ∀ d ∈ p.declared, W d.2

theorem Program.within {T : TypeTable} {r : Ty} (p : Program T r) : p.defs.Within T.has :=
  Defs.all_mono (fun _ h => h.within) _ p.ok

end Tazuna.Ir
