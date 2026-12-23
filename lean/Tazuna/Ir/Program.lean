import Tazuna.Ir.Table
import Tazuna.Ir.Content
import Tazuna.Ir.ExprWithin

namespace Tazuna.Ir

/-- A value's type rests on the signatures alone; running a value takes the program, so a value has one meaning. -/
structure Program extends Signatures where
  code : Code toSignatures
  infos : Vector (Option SiteInfo) toSignatures.size
  infos_eq : code.infos = .ok infos

instance : Coe Program Signatures := ⟨Program.toSignatures⟩

def Program.info (T : Program) {n : Nat} {Γ : List Ty} {t : Ty} (s : T.SiteBelow n Γ t) : SiteInfo :=
  (T.infos[s.2.place]'s.2.lt_size.place_lt).get (Code.infos_isSome T.infos_eq s)

/-- Empty where the program has no site `s`. -/
def Program.digest (T : Program) (s : SiteName) : String :=
  match T.places[DefName.site s]?.bind (T.infos[·]?) with
  | some (some i) => i.digest
  | _ => ""

structure Loaded (T : Program) where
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
