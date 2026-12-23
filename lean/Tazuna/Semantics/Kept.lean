import Tazuna.Semantics.Front
import Tazuna.Semantics.Checked
import Tazuna.Semantics.KeysInv
import Tazuna.Semantics.After

namespace Tazuna.Ir.Step

variable {T : Program} {v : ServiceV T}

/-- What every state of a run keeps: its ids are below its counters, its instances are at the keys its data gives, its
pending requests have the service's shapes, and its invariants hold. -/
structure Kept (s : State v) : Prop where
  below : StateBelowCounter s
  keys : KeysOk s
  pending : PendingInv s
  held : invariants s = []

theorem Kept.init (chk : Checked v) (he : v.Equivariant) (hinit : invariants (State.init v) = []) : Kept (State.init v) :=
  ⟨init_supp he, init_keys (fun m hm => chk.keyComparable m hm) chk.idle, init_inv, hinit⟩

theorem Kept.step [Runnable v] (he : v.Equivariant) {s : State v} (h : Kept s) {x : Input v} (hx : x.Valid s) : Kept (Ir.step v s x).state :=
  ⟨step_supp he h.below x hx, step_keys s h.keys x, step_inv s h.pending x, step_invariants s x h.held⟩

theorem Kept.run [Runnable v] (he : v.Equivariant) : {s : State v} → Kept s → (is : List (Input v)) → ValidRun s is → Kept (Ir.run v s is).1
  | _, h, [], _ => h
  | _, h, _ :: is, ⟨hx, hxs⟩ => Kept.run he (h.step he hx) is hxs

theorem Kept.front {s : State v} (h : Kept s) (x : Input v) : Kept (s.front x) :=
  ⟨front_supp h.below x, KeysOk.congr h.keys rfl rfl, fun p hp => h.pending p (front_mem hp),
    by rw [front_invariants]; exact h.held⟩

end Tazuna.Ir.Step
