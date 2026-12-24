import Tazuna.Semantics.StepShift
import Tazuna.Semantics.Bounded

/-! Related values and states of two programs are within the same written bounds. -/

namespace Tazuna.Ir

variable {T T' : Signatures}

/-- Related tuples read alike by checks that read each pair of related values alike. -/
theorem Dens.all_rel {D D' : Dsl → List Ty → Carrier} : {ts : List Ty} → {p : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → Bool} →
    {q : (t : Ty) → t ∈ ts → (Ty.semWith D' T' t).1 → Bool} →
    {r : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → (Ty.semWith D' T' t).1 → Prop} → (∀ t m a b, r t m a b → p t m a = q t m b) →
    {x : (Ty.semsWith D T ts).1} → {y : (Ty.semsWith D' T' ts).1} → Dens.Rel2 ts r x y → Dens.all ts x p = Dens.all ts y q
  | [], _, _, _, _, (), (), _ => rfl
  | _ :: _, _, _, _, h, (x, xs), (y, ys), hr => by
    simp only [Dens.all]
    rw [h _ _ x y hr.1, all_rel (fun t m => h t (List.mem_cons_of_mem _ m)) hr.2]

theorem Ty.maxItemsOkAlts_cast (n : Option Nat) {vs ws : List (Alt Ty)} (h : vs = ws) (x : (Ty.semAltsWith Dsl.base T vs).1) :
    Ty.maxItemsOkAlts n ws (cast (congrArg (fun vs => (Ty.semAltsWith Dsl.base T vs).1) h) x) = Ty.maxItemsOkAlts n vs x := by
  subst h; rfl

theorem Written.alts_cast (w : Written) {vs ws : List (Alt Ty)} (h : vs = ws) (x : (Ty.semAltsWith Dsl.base T vs).1) :
    w.alts ws (cast (congrArg (fun vs => (Ty.semAltsWith Dsl.base T vs).1) h) x) = w.alts vs x := by
  subst h; rfl

variable {P : ValRen} (n : Option Nat)

theorem and_eq_and {a b c d : Bool} (h1 : a = b) (h2 : c = d) : (a && c) = (b && d) := by rw [h1, h2]

theorem Ty.maxItemsOk_rel : (t : Ty) → {x : t.den0 T} → {y : t.den0 T'} → Ty.rel0 P t x y → Ty.maxItemsOk n t x = Ty.maxItemsOk n t y
  | .list t, xs, ys, h => by
    have h' : Forall2 (Ty.rel0 P t) (xs : List (t.den0 T)) (ys : List (t.den0 T')) := Ty.relWith_list.1 h
    simp only [Ty.maxItemsOk, forall2_length h', forall2_all_eq (fun _ _ he => Ty.maxItemsOk_rel t he) h']
  | .bag t, xs, ys, h => by
    have h' : Multi (Ty.rel0 P t) (xs : List (t.den0 T)) (ys : List (t.den0 T')) := Ty.relWith_bag.1 h
    simp only [Ty.maxItemsOk, Multi.length_eq h', Multi.all_eq (fun _ _ he => Ty.maxItemsOk_rel t he) h']
  | .table k w, x, y, h => by
    have h' : Multi (fun e e' => Ty.rel0 P k e.1 e'.1 ∧ Ty.rel0 P w e.2 e'.2) x.1 y.1 := Ty.relWith_table.1 h
    have ha : (x.1.all fun e => Ty.maxItemsOk n k e.1 && Ty.maxItemsOk n w e.2) =
        y.1.all fun e => Ty.maxItemsOk n k e.1 && Ty.maxItemsOk n w e.2 :=
      Multi.all_eq (fun _ _ he => by rw [Ty.maxItemsOk_rel k he.1, Ty.maxItemsOk_rel w he.2]) h'
    simp only [Ty.maxItemsOk, Multi.length_eq h', ha]
  | .tuple ts, _, _, h => by
    rw [Ty.maxItemsOk_tuple, Ty.maxItemsOk_tuple]
    exact Dens.all_rel (fun t _ a b hab => Ty.maxItemsOk_rel t hab) (Ty.relWith_tuple.1 h)
  | .adt i a, _, y, h => by
    obtain ⟨e, h⟩ := (Ty.relWith.eq_def ..).mp h
    rw [Ty.maxItemsOk_adt, Ty.maxItemsOk_adt, ← Ty.maxItemsOkAlts_cast n e (Adt.toAlts y)]
    exact Alts.rel2_view (S := Eq) (F := fun _ z => Ty.maxItemsOks n _ z) (G := fun _ z => Ty.maxItemsOks n _ z)
      (fun v a b hab => Dens.all_rel (fun t _ a b hab => Ty.maxItemsOk_rel t hab) hab) _ _ h
  | .int, _, _, _ | .str, _, _, _ | .bool, _, _, _ | .span, _, _, _ | .fn .., _, _, _ | .param _, _, _, _
  | .point _, _, _, _ | .id, _, _, _ | .dsl .., _, _, _ => by simp only [Ty.maxItemsOk]
termination_by t => t.size T

theorem Ty.named_rel (m : Nat) : (t : Ty) → {x : t.den0 T} → {y : t.den0 T'} → Ty.rel0 P t x y → Ty.named n m t x = Ty.named n m t y
  | .list t, xs, ys, h => by
    have h' : Forall2 (Ty.rel0 P t) (xs : List (t.den0 T)) (ys : List (t.den0 T')) := Ty.relWith_list.1 h
    simp only [Ty.named, forall2_length h', forall2_all_eq (fun _ _ he => Ty.maxItemsOk_rel n t he) h']
  | .bag t, xs, ys, h => by
    have h' : Multi (Ty.rel0 P t) (xs : List (t.den0 T)) (ys : List (t.den0 T')) := Ty.relWith_bag.1 h
    simp only [Ty.named, Multi.length_eq h', Multi.all_eq (fun _ _ he => Ty.maxItemsOk_rel n t he) h']
  | .table k w, x, y, h => by
    have h' : Multi (fun e e' => Ty.rel0 P k e.1 e'.1 ∧ Ty.rel0 P w e.2 e'.2) x.1 y.1 := Ty.relWith_table.1 h
    have ha : (x.1.all fun e => Ty.maxItemsOk n k e.1 && Ty.maxItemsOk n w e.2) =
        y.1.all fun e => Ty.maxItemsOk n k e.1 && Ty.maxItemsOk n w e.2 :=
      Multi.all_eq (fun _ _ he => by rw [Ty.maxItemsOk_rel n k he.1, Ty.maxItemsOk_rel n w he.2]) h'
    simp only [Ty.named, Multi.length_eq h', ha]
  | .tuple _, _, _, h | .adt .., _, _, h | .int, _, _, h | .str, _, _, h | .bool, _, _, h | .span, _, _, h
  | .fn .., _, _, h | .param _, _, _, h | .point _, _, _, h | .id, _, _, h | .dsl .., _, _, h => Ty.maxItemsOk_rel n _ h

theorem Written.fieldsFrom_rel (w : Written) : (j : Nat) → (ts : List Ty) → {x : (Ty.semsWith Dsl.base T ts).1} → {y : (Ty.semsWith Dsl.base T' ts).1} →
    Ty.relsWith (Dsl.rel0 P) P ts x y → w.fieldsFrom j ts x = w.fieldsFrom j ts y
  | _, [], _, _, _ => rfl
  | j, t :: ts, x, y, h => by
    have hf : w.field j t x.1 = w.field j t y.1 := by
      unfold Written.field
      split
      · exact Ty.named_rel _ _ t h.1
      · exact Ty.maxItemsOk_rel _ t h.1
    exact and_eq_and hf (Written.fieldsFrom_rel w (j + 1) ts h.2)

theorem Written.alts_rel (w : Written) : (vs : List (Alt Ty)) → {x : (Ty.semAltsWith Dsl.base T vs).1} → {y : (Ty.semAltsWith Dsl.base T' vs).1} →
    Alts.Rel2 (fun _ a b => Ty.relsWith (Dsl.rel0 P) P _ a b) x y → w.alts vs x = w.alts vs y
  | [], x, _, _ => nomatch x
  | _ :: _, .inl _, .inl _, h => Written.fieldsFrom_rel w 0 _ h
  | _ :: vs, .inr _, .inr _, h => Written.alts_rel w vs h
  | _ :: _, .inl _, .inr _, h | _ :: _, .inr _, .inl _, h => h.elim

theorem Written.data_rel (w : Written) : (t : Ty) → {x : t.den0 T} → {y : t.den0 T'} → Ty.rel0 P t x y →
    w.data t x = w.data t y
  | .adt _ _, _, y, h => by
    obtain ⟨e, h⟩ := (Ty.relWith.eq_def ..).mp h
    exact (Written.alts_rel w _ h).trans (Written.alts_cast w e (Adt.toAlts y))
  | .list _, _, _, h | .bag _, _, _, h | .table .., _, _, h | .tuple _, _, _, h | .int, _, _, h | .str, _, _, h
  | .bool, _, _, h | .span, _, _, h | .fn .., _, _, h | .param _, _, _, h | .point _, _, _, h | .id, _, _, h
  | .dsl .., _, _, h => Ty.maxItemsOk_rel w.maxItems _ h

theorem Written.instances_rel {T T' : Program} (w : Written) {d e : Ty} {ms : List (MachineV T d e)} {ms' : List (MachineV T' d e)}
    (hms : Forall2 (MachineV.Rel P) ms ms') {l : Step.Machines ms} {l' : Step.Machines ms'} (h : Step.Machines.Renaming P l l') :
    w.instances ms l = w.instances ms' l' := by
  induction h with
  | nil => rfl
  | @cons μ _ _ _ _ l l' _ _ hl _ ih =>
    have ha : (l.1.all fun i => Ty.maxItemsOk w.maxItems μ.key i.key && Ty.maxItemsOk w.maxItems μ.state i.state) =
        l'.1.all fun i => Ty.maxItemsOk w.maxItems μ.key i.key && Ty.maxItemsOk w.maxItems μ.state i.state :=
      forall2_all_eq (fun _ _ hi => by rw [Ty.maxItemsOk_rel w.maxItems μ.key hi.1, Ty.maxItemsOk_rel w.maxItems μ.state hi.2]) hl
    simp only [Written.instances, forall2_length hl, ih hms.2, ha, ((MachineV.rel_iff P).1 hms.1).name]

theorem Written.state_rel {T T' : Program} (w : Written) {τ : ServiceTys} {b : ServiceBody T (SubscriptionV T String) Nat τ}
    {b' : ServiceBody T' (SubscriptionV T' String) Nat τ} {ds : List (String × ExternalHandle)}
    {R : Renaming} (hms : Forall2 (MachineV.Rel R.ctr) b.machines b'.machines)
    {out : List Nat} {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (h : Step.StateBut R out s s') : w.state s = w.state s' :=
  and_eq_and (Written.data_rel w _ h.data) (Written.instances_rel w hms h.machines)

end Tazuna.Ir
