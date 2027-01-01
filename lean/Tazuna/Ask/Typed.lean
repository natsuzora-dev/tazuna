import Tazuna.Ask.Laid

/-! The keys of a table are told apart by what they are to the solver. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

/-- Two keys are equal where they are one value to the solver. -/
theorem eqvAt_key {k : Ty} {a b : Val} (hk : k.simple = true) (ha : Val.Has k a)
    (hb : Val.Has k b) : Val.eqvAt k a b = true ↔ toSVal k a = toSVal k b := by
  rw [eqv_toSVal hk ha hb, SVal.eqv_iff]

theorem toSVal_inj {k : Ty} {a b : Val} (hk : k.simple = true) (ha : Val.Has k a)
    (hb : Val.Has k b) : toSVal k a = toSVal k b ↔ a = b := by
  rw [← eqvAt_key hk ha hb, eqvAt_iff hk ha hb]

/-- What each row's key is to the solver. -/
def keysOf (k : Ty) (rows : List (Val × Val)) : List SVal := rows.map fun e => toSVal k e.1

theorem _root_.Tazuna.Core.Rows.nodup {k v : Ty} {rows : List (Val × Val)} (h : Rows k v rows) :
    (keysOf k rows).Nodup := by
  have := h.apart
  unfold keysOf List.Nodup at *
  rw [List.pairwise_map] at this ⊢
  exact (List.Pairwise.iff_of_mem fun ha hb =>
    not_congr (toSVal_inj h.simple (h.key _ ha) (h.key _ hb))).2 this

end Tazuna.Ask
