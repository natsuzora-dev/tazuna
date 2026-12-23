import Tazuna.Ir.Table
import Tazuna.Ir.Content
import Tazuna.Ir.ExprWithin

namespace Tazuna.Ir

/-- A program: what it names, and the code of each name. A value's type rests on the signatures alone; running a value takes
the program, so a value has one meaning. -/
structure Program extends Signatures where
  code : Code toSignatures
  infos : Vector (Option SiteInfo) toSignatures.size
  infos_eq : code.infos = .ok infos

instance : Coe Program Signatures := ⟨Program.toSignatures⟩

/-- The information of a site of the program. -/
def Program.info (T : Program) {n : Nat} {Γ : List Ty} {t : Ty} (s : T.SiteBelow n Γ t) : SiteInfo :=
  (T.infos[s.2.place]'s.2.lt_size.place_lt).get (Code.infos_isSome T.infos_eq s)

/-- The digest of the site named `s`, empty where the program has none. -/
def Program.digest (T : Program) (s : SiteName) : String :=
  match T.places[DefName.site s]?.bind (T.infos[·]?) with
  | some (some i) => i.digest
  | _ => ""

/-- What loading knows of a program: each definition is at ground types of the table, and the table is as loading checked it. -/
structure Loaded (T : Program) where
  /-- The types the spec declares, each with the construct that declares it. -/
  declared : List (Declaration × NodeRef)
  declared_eq : declared.map (·.1) = T.declarations
  table : TableOk T
  ok : T.code.All (Ty.Ok T true)

structure Loaded.Placed {T : Program} (W : NodeRef → Prop) (p : Loaded T) : Prop where
  code : T.code.Placed W
  declared : ∀ d ∈ p.declared, W d.2

theorem Loaded.within {T : Program} (p : Loaded T) : T.code.Within T.has :=
  Code.all_mono (fun _ h => h.within) p.ok

end Tazuna.Ir
