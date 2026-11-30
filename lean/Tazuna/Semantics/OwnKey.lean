import Tazuna.Ir.Core

/-! The kinds of own effect a program writes, which prove's commute targets and explore's commute check name. -/

namespace Tazuna.Ir

/-- What a kept function's code says of it: where it is written and the types of the values it captured. -/
structure SiteKey where
  site : SiteId
  Γ : List Ty

/-- One kind of effect that runs a command or query of the service's own: its name, the types of its caller and
input, its rejection (a command) or output (a query), and the site of its `on_answer`, from the event type `event`.
An effect of the kind is coded by its variant of the effect datatype, after the request kinds' variants; its fields
are the input and the values the site captured (the origin is always `Own`). -/
inductive OwnKey where
  | command (event : Ty) (name : String) (caller input rejection : Ty) (answer : SiteKey)
  | query (event : Ty) (name : String) (caller input output : Ty) (answer : SiteKey)

def OwnKey.event : OwnKey → Ty
  | .command e .. | .query e .. => e

def OwnKey.name : OwnKey → String
  | .command _ n .. | .query _ n .. => n

def OwnKey.answer : OwnKey → SiteKey
  | .command _ _ _ _ _ a | .query _ _ _ _ _ a => a

/-- The types of what varies among the effects of a kind. -/
def OwnKey.fields : OwnKey → List Ty
  | .command _ _ _ i _ a | .query _ _ _ i _ a => [i, .tuple a.Γ]

def SiteKey.same (a b : SiteKey) : Bool := a.site == b.site && (Ty.sames a.Γ b.Γ).isSome

def OwnKey.same : OwnKey → OwnKey → Bool
  | .command e n c i j a, .command e' n' c' i' j' a' | .query e n c i j a, .query e' n' c' i' j' a' =>
    (Ty.same e e').isSome && n == n' && (Ty.same c c').isSome && (Ty.same i i').isSome && (Ty.same j j').isSome &&
      a.same a'
  | _, _ => false

theorem SiteKey.same_self (a : SiteKey) : a.same a = true := by
  simp [SiteKey.same, Ty_sames_self]

theorem OwnKey.same_self (a : OwnKey) : a.same a = true := by
  cases a <;> simp [OwnKey.same, Ty_same_self, SiteKey.same_self]

/-- The type of an own kind's `on_answer`: it takes the command's result or the query's output. -/
def OwnKey.answerFn (e : Ty) : OwnKey → Ty
  | .command _ _ _ _ rj _ => Ty.fn [Ty.result Ty.nil rj] (.list e)
  | .query _ _ _ _ o _ => Ty.fn [o] (.list e)

/-- The input type of an own kind. -/
def OwnKey.input : OwnKey → Ty
  | .command _ _ _ i _ _ | .query _ _ _ i _ _ => i

end Tazuna.Ir
