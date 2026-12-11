import Tazuna.Ir.Core

namespace Tazuna.Ir

structure SiteKey where
  site : SiteId
  Γ : List Ty
deriving DecidableEq

/-- One kind of request that runs a command or query of the service's own: its name, the types of its caller and
input, its rejection (a command) or output (a query), and the site of its `on_response`, from the event type `event`.
A request of the kind is coded by its variant of the request datatype, after the external kinds' variants; its fields
are the input and the values the site captured (the origin is always `Own`). -/
inductive OwnKey where
  | command (event : Ty) (name : HandleName) (caller input rejection : Ty) (response : SiteKey)
  | query (event : Ty) (name : HandleName) (caller input output : Ty) (response : SiteKey)
deriving DecidableEq

def OwnKey.event : OwnKey → Ty
  | .command e .. | .query e .. => e

def OwnKey.name : OwnKey → HandleName
  | .command _ n .. | .query _ n .. => n

def OwnKey.response : OwnKey → SiteKey
  | .command _ _ _ _ _ a | .query _ _ _ _ _ a => a

def OwnKey.fields : OwnKey → List Ty
  | .command _ _ _ i _ a | .query _ _ _ i _ a => [i, .tuple a.Γ]

def OwnKey.input : OwnKey → Ty
  | .command _ _ _ i _ _ | .query _ _ _ i _ _ => i

end Tazuna.Ir
