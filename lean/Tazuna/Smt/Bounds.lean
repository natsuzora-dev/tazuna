import Tazuna.Smt.EncodeExact
import Tazuna.Semantics.Sites

/-! The bounds a script checks within. `table_bound(table:, at_most:)` bounds the records in one table of the records at any
time, so a table type gets as many slots as the largest `at_most` among the table bounds of that type (`boundSlots`): every
table a table bound covers fits, and one sort serves every table of the type, which the type-generic built-in encodings
need. Where table bounds of one type differ, the smaller ones are terms: `tableBoundsT` says, of a records term, that each
table bound's table has at most `at_most` occupied slots. `tableBoundsT_encode` proves the term exact: in every model where the
codes' condition holds it holds exactly when the records it denotes are within every table bound (`within`), and the codes'
condition is exact too. So a script asserts it of the state before a step, and its negation of the state after one is
the bound-reached condition (`boundReachedT`): a model of it is a step that leaves the bounds. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- The bound of the spec a type's slots come from, as a bounds line names it. -/
inductive SlotSource where
  | tables
  | othersAtMost
  | longestLiteral
  | longestCapture

def SlotSource.name : SlotSource → String
  | .tables => "tables"
  | .othersAtMost => "othersAtMost"
  | .longestLiteral => "longestLiteral"
  | .longestCapture => "longestCapture"

/-- The larger of two slot counts with the bound it comes from, the first on a tie. -/
def SlotSource.max (a b : Nat × SlotSource) : Nat × SlotSource := if a.1 < b.1 then b else a

theorem SlotSource.max_fst (a b : Nat × SlotSource) : (SlotSource.max a b).1 = Max.max a.1 b.1 := by
  simp only [SlotSource.max]; split <;> omega

section
variable {r : Ty}

/-- Whether a table bound bounds tables of type `t`. -/
def _root_.Tazuna.Ir.TableBoundV.bounds (c : TableBoundV r) (t : Ty) : Bool := (Ty.same (.table c.key c.value) t).isSome

/-- The slots of each bag and table type with the bound they come from: a table type the largest `at_most` among its
table bounds, and a bag, or a table no table bound covers, `others_at_most`. Literals can give a collection more
(`listSlots`). -/
def boundSlots (b : BoundsV r) : Ty → Nat × SlotSource
  | .table k v => match b.tables.filter (·.bounds (.table k v)) with
    | [] => (b.othersAtMostNat, .othersAtMost)
    | cs => (cs.foldl (fun m c => max m c.atMostNat) 0, .tables)
  | .bag _ => (b.othersAtMostNat, .othersAtMost)
  | _ => (0, .othersAtMost)

/-- The records are within every table bound: each one's table holds at most `at_most` records. -/
def within (cs : List (TableBoundV r)) (x : r.den0) : Bool :=
  cs.all fun c => decide (((c.table.fn (x, ())).1.length : Int) ≤ c.atMost)

end

theorem foldl_max_ge {α : Type} (g : α → Nat) : (xs : List α) → (m : Nat) →
    m ≤ xs.foldl (fun m c => max m (g c)) m ∧ ∀ c ∈ xs, g c ≤ xs.foldl (fun m c => max m (g c)) m
  | [], m => ⟨Nat.le_refl m, by simp⟩
  | c :: xs, m => by
    obtain ⟨h1, h2⟩ := foldl_max_ge g xs (max m (g c))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, ?_⟩
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 c' hc'

/-- Every table a table bound covers fits its type's slots. -/
theorem atMost_le_slots {r : Ty} (b : BoundsV r) (c : TableBoundV r) (hc : c ∈ b.tables) :
    c.atMostNat ≤ (boundSlots b (.table c.key c.value)).1 := by
  have hm : c ∈ b.tables.filter (·.bounds (.table c.key c.value)) :=
    List.mem_filter.2 ⟨hc, by simp [TableBoundV.bounds, Ty_same_self]⟩
  simp only [boundSlots]
  split
  · rename_i h; rw [h] at hm; nomatch hm
  · exact (foldl_max_ge (fun c : TableBoundV r => c.atMostNat) _ 0).2 c hm

section
variable (L : Layout) {r : Ty}

/-- One table bound's limit at the records term `records`, with its condition. -/
def tableBoundT (hr : r.termCoded = true) (c : TableBoundV r) (records : Term) : Except EncodeGap (Term × Term) := do
  let (f, c1) ← c.table.code L
  let rc := Code.ofTerm r records hr
  let (t, c2) ← f (rc, ())
  let (d, n, dt) ← collD L (.table c.key c.value) [c.key, c.value]
  pure (.le (sizeT (slotsOf d dt n 2 t)) (.int c.atMost), andT c1 c2)

/-- Every table bound's limit at the records term, with the codes' condition. -/
def tableBoundsT (hr : r.termCoded = true) (records : Term) : List (TableBoundV r) → Except EncodeGap (Term × Term)
  | [] => pure (tt, tt)
  | c :: cs => do
    let (l, k) ← tableBoundT L hr c records
    let (ls, ks) ← tableBoundsT hr records cs
    pure (.and l ls, andT k ks)

/-- The bound-reached condition of a step whose condition is `cond` and whose records after are `records`: the
step outgrew a collection's slots, or its records leave a table bound's bound. -/
def boundReachedT (hr : r.termCoded = true) (cs : List (TableBoundV r)) (cond records : Term) :
    Except EncodeGap (Term × Term) := do
  let (l, k) ← tableBoundsT L hr records cs
  pure (.or (.not cond) (.not l), k)

end

theorem cast_table_length (K K' V V' : Carrier) (hk : K = K') (hv : V = V') (e : (Carrier.table K V).1 = (Carrier.table K' V').1)
    (x : (Carrier.table K V).1) : (cast e x).1.length = x.1.length := by
  subst hk; subst hv; rfl

/-- Reading a table at the structure level keeps its records. -/
theorem Ty.up_table_length (k w : Ty) (h : (Ty.table k w).isData = true) (x : (Ty.table k w).den0) :
    (Ty.up (.table k w) h x).1.length = x.1.length := by
  simp only [Ty.isData, Bool.and_eq_true] at h
  exact cast_table_length _ _ _ _ (Ty.semWith_data Dsl.val_fresh k h.1).symm
    (Ty.semWith_data Dsl.val_fresh w h.2).symm _ x

section
variable {M : Model} {L : Layout} {r : Ty}

/-- One table bound's limit: its codes' condition holds exactly when the table function's source and its application to
the records fit, and where it holds the limit holds exactly when the table has at most `at_most` records. -/
theorem tableBoundT_encode (hr : r.isData = true) (hc : r.termCoded = true) (c : TableBoundV r) {records l k : Term}
    (x : r.den0) (hx : RelV L r (Ty.up r hr x) (records.denote M)) (h : tableBoundT L hc c records = .ok (l, k)) :
    (Holds M k ↔ (c.table.fits L.count).1 ∧ c.table.appFits L.count (x, ())) ∧
    (Holds M k → (Holds M l ↔ ((c.table.fn (x, ())).1.length : Int) ≤ c.atMost)) := by
  obtain ⟨⟨f, c1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨t, c2⟩, h3, h⟩ := bind_ok.1 h
  obtain ⟨⟨d, n, dt⟩, h4, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  generalize hrc : Code.ofTerm r records hc = rc at h3
  have h2 : Code.ofTerm? r records = some rc := hrc ▸ Code.ofTerm?_eq
  have ht := c.table.ht
  have hkw : (Ty.table c.key c.value).isData = true := by simp only [Ty.isData, Bool.and_eq_true] at ht ⊢; exact ht.2
  have hargs1 : (Ty.tuple [r]).isData = true := by simp [Ty.isData, Ty.isDatas, hr]
  have hrc : Smt.Rel M L r (Ty.up r hr x) rc := (rel_ofTerm h2 _).2 hx
  have hargs : Smt.Rels M L [r] (Ty.up (.tuple [r]) hargs1 (x, ())) (rc, ()) := by
    show Smt.Rel M L _ (Ty.up (.tuple [r]) hargs1 (x, ())).1 rc ∧ True
    erw [Ty.up_tuple _ _ _ hr rfl]; exact ⟨hrc, trivial⟩
  have e1 := (c.table.code_exact (M := M) h1).1
  have hnf : ∀ t ∈ [r], t.isFn = false := by simpa using ofTerm_notFn h2
  rw [holds_andT, e1]
  refine ⟨⟨fun ⟨p1, p2⟩ => ⟨p1, (c.table.app_exact h1 (e1.2 p1) hnf _ _ hargs h3).1 p2⟩,
    fun ⟨p1, p2⟩ => ⟨p1, (c.table.app_exact h1 (e1.2 p1) hnf _ _ hargs h3).2 p2⟩⟩, fun ⟨p1, p2⟩ => ?_⟩
  have hf := c.table.code_fn h1 (e1.2 p1)
  have htab := hf _ _ hargs t c2 h3 p2
  erw [Ty.up_fn _ _ _ hargs1 hkw] at htab
  obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := table_view htab h4
  have hsize := sizeT_den hS
  rw [← holds2_length hh, hperm.length_eq, Ty.up_table_length _ _ hkw] at hsize
  simp [Holds, Term.denote, hsize, Val.toBool, Val.toInt]

/-- Every table bound's limit: the codes' condition holds exactly when each table bound's table function and its application
to the records fit, and where it holds the limits hold exactly when the records are within every table bound. -/
theorem tableBoundsT_encode (hr : r.isData = true) (hc : r.termCoded = true) {records : Term} (x : r.den0)
    (hx : RelV L r (Ty.up r hr x) (records.denote M)) :
    (cs : List (TableBoundV r)) → {l k : Term} → tableBoundsT L hc records cs = .ok (l, k) →
      (Holds M k ↔ ∀ c ∈ cs, (c.table.fits L.count).1 ∧ c.table.appFits L.count (x, ())) ∧
      (Holds M k → (Holds M l ↔ within cs x = true))
  | [], _, _, h => by
    cases pure_ok.1 h; simp [Holds, tt, Term.denote, Val.toBool, within]
  | c :: cs, _, _, h => by
    obtain ⟨⟨l1, k1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨ls, ks⟩, h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    have e1 := tableBoundT_encode hr hc c x hx h1
    have e2 := tableBoundsT_encode hr hc x hx cs h2
    rw [holds_andT, e1.1, e2.1]
    refine ⟨by simp, fun hk => ?_⟩
    have l1e := e1.2 (e1.1.2 hk.1)
    have l2e := e2.2 (e2.1.2 hk.2)
    simp only [within, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at l2e ⊢
    rw [← l1e, ← l2e]
    simp [Holds, Term.denote, Val.toBool]

/-- The bound-reached condition is exact: where the step's condition holds, it holds exactly when the records after
leave a table bound's bound; where it does not, it holds. -/
theorem boundReached_iff (hr : r.isData = true) (hrc : r.termCoded = true) (cs : List (TableBoundV r))
    {cond records b k : Term} (h : boundReachedT L hrc cs cond records = .ok (b, k)) (hk : Holds M k) :
    (¬ Holds M cond → Holds M b) ∧
      (Holds M cond → ∀ x : r.den0, RelV L r (Ty.up r hr x) (records.denote M) → (Holds M b ↔ within cs x = false)) := by
  obtain ⟨⟨l, k'⟩, h1, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  have hb : Holds M (.or (.not cond) (.not l)) ↔ ¬ Holds M cond ∨ ¬ Holds M l := by
    simp [Holds, Term.denote, Val.toBool]
  refine ⟨fun hc => hb.2 (.inl hc), fun hc x hx => ?_⟩
  rw [hb, ((tableBoundsT_encode hr hrc x hx cs h1).2 hk)]
  simp [hc]

end

end Tazuna.Smt
