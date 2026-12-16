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
  declared : List (TypeDecl × SpecPlace)
  declaredIn : T.toList = prelude ++ declared.map (·.1)
  table : TableOk T
  ok : defs.All (Ty.Ok T true)
  sites : defs.siteNames.Nodup

theorem Program.within {T : TypeTable} {r : Ty} (p : Program T r) : p.defs.Within T.size :=
  Defs.all_mono (fun _ h => h.1) _ p.ok

end Tazuna.Ir
