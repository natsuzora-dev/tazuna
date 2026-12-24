import Tazuna.Smt.Within
import Tazuna.Smt.StepFitsRel

/-! Related states of two programs are within the same item counts. -/

namespace Tazuna.Smt

open Tazuna.Ir Step

section
variable {T T' : Signatures} {P : ValRen} (S : Ty → Nat)

theorem Dens.All_rel {D D' : Dsl → List Ty → Carrier} : {ts : List Ty} → {p : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → Prop} →
    {q : (t : Ty) → t ∈ ts → (Ty.semWith D' T' t).1 → Prop} →
    {r : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → (Ty.semWith D' T' t).1 → Prop} → (∀ t m a b, r t m a b → (p t m a ↔ q t m b)) →
    {x : (Ty.semsWith D T ts).1} → {y : (Ty.semsWith D' T' ts).1} → Dens.Rel2 ts r x y → (Dens.All ts p x ↔ Dens.All ts q y)
  | [], _, _, _, _, (), (), _ => .rfl
  | _ :: _, _, _, _, h, (x, xs), (y, ys), hr => by
    simp only [Dens.All]
    exact and_congr (h _ _ x y hr.1) (All_rel (fun t m => h t (List.mem_cons_of_mem _ m)) hr.2)

theorem Alts.All_cast {vs ws : List (Alt Ty)} (h : vs = ws) (x : (Ty.semAltsWith Dsl.base T vs).1) :
    Alts.All (fun _ y => FitsVs S _ y) (cast (congrArg (fun vs => (Ty.semAltsWith Dsl.base T vs).1) h) x) ↔ Alts.All (fun _ y => FitsVs S _ y) x := by
  subst h; exact .rfl

theorem FitsV_rel : (t : Ty) → {x : t.den0 T} → {y : t.den0 T'} → Ty.rel0 P t x y → (FitsV S t x ↔ FitsV S t y)
  | .list t, xs, ys, h => by
    have h' : Forall2 (Ty.rel0 P t) (xs : List (t.den0 T)) (ys : List (t.den0 T')) := Ty.relWith_list.1 h
    exact FitsV_list.trans ((and_congr (le_iff_of_eq (forall2_length h')) (allFit_iff (fun _ _ he => FitsV_rel t he) (Multi.of_forall2 h'))).trans FitsV_list.symm)
  | .bag t, xs, ys, h => by
    have h' : Multi (Ty.rel0 P t) (xs : List (t.den0 T)) (ys : List (t.den0 T')) := Ty.relWith_bag.1 h
    exact FitsV_bag.trans ((and_congr (le_iff_of_eq (Multi.length_eq h')) (allFit_iff (fun _ _ he => FitsV_rel t he) h')).trans FitsV_bag.symm)
  | .table k w, x, y, h => by
    have h' : Multi (fun e e' => Ty.rel0 P k e.1 e'.1 ∧ Ty.rel0 P w e.2 e'.2) x.1 y.1 := Ty.relWith_table.1 h
    exact FitsV_table.trans ((and_congr (le_iff_of_eq (Multi.length_eq h'))
      (allFit_iff (fun _ _ he => and_congr (FitsV_rel k he.1) (FitsV_rel w he.2)) h')).trans FitsV_table.symm)
  | .tuple ts, _, _, h =>
    FitsV_tuple.trans ((Dens.All_rel (fun t _ _ _ hab => FitsV_rel t hab) (Ty.relWith_tuple.1 h)).trans FitsV_tuple.symm)
  | .adt i a, _, y, h => by
    obtain ⟨e, h⟩ := (Ty.relWith.eq_def ..).mp h
    refine FitsV_adt.trans (.trans ?_ ((Alts.All_cast S e (Adt.toAlts y)).trans FitsV_adt.symm))
    exact (Alts.all_iff_view _ _).trans (.trans (Alts.rel2_view (S := Iff) (F := fun _ z => FitsVs S _ z) (G := fun _ z => FitsVs S _ z)
      (fun v a b hab => Dens.All_rel (fun t _ _ _ hab => FitsV_rel t hab) hab) _ _ h) (Alts.all_iff_view (fun _ z => FitsVs S _ z) _).symm)
  | .int, _, _, _ | .str, _, _, _ | .bool, _, _, _ | .span, _, _, _ | .fn .., _, _, _ | .param _, _, _, _
  | .point _, _, _, _ | .id, _, _, _ | .dsl .., _, _, _ => by simp only [FitsV]
termination_by t => t.size T

end

variable {T T' : Program} {R : ValRen} (S : Ty → Nat)

theorem MachinesFit_rel {d e : Ty} {ms : List (MachineV T d e)} {ms' : List (MachineV T' d e)} {l : Machines ms} {l' : Machines ms'}
    (h : Machines.Renaming R l l') : MachinesFit S l ↔ MachinesFit S l' := by
  induction h with
  | nil => exact .rfl
  | @cons μ _ _ _ _ _ _ _ _ hl _ ih =>
    refine and_congr (FitsV_table.trans (.trans (and_congr (le_iff_of_eq ?_) ?_) FitsV_table.symm)) ih
    · simp only [MachineV.tableOf, instEntries, List.length_map]; exact forall2_length hl
    · exact allFit_iff (r := fun (e : μ.key.den0 T × μ.state.den0 T) (e' : μ.key.den0 T' × μ.state.den0 T') => Ty.rel0 R μ.key e.1 e'.1 ∧ Ty.rel0 R μ.state e.2 e'.2)
        (fun _ _ he => and_congr (FitsV_rel S _ he.1) (FitsV_rel S _ he.2)) (Multi.of_forall2 (forall2_map2 (r := Instance.Rel R) (f := fun i => (i.key, i.state)) (g := fun i => (i.key, i.state)) (fun _ _ h => h) hl))

theorem Pending.fits_rel {R : Renaming} {e : Ty} {p : Pending T e} {q : Pending T' e} (h : Pending.Rel R p q) : p.Fits S ↔ q.Fits S := by
  obtain ⟨_, snd, _, req⟩ := p
  obtain ⟨_, snd', _, req'⟩ := q
  obtain ⟨-, hs, -, hr⟩ := h
  have env : ∀ {t : Ty} {f : Fun T t} {g : Fun T' t}, Fun.Rel R.ctr f g → (FitsV S (.tuple f.Γ) f.env ↔ FitsV S (.tuple g.Γ) g.env) := by
    intro t f g h
    obtain ⟨⟨Γ, s, env⟩, _⟩ := f
    obtain ⟨⟨Γ', s', env'⟩, _⟩ := g
    cases h with
    | mk _ he => exact FitsV_rel S _ he
  cases hr with
  | mk _ _ _ _ h1 h2 h3 =>
    refine and_congr ?_ (and_congr (FitsV_rel S _ h1) (and_congr ?_ (env h3)))
    · cases hs with
      | machine _ h => cases h with | mk h => exact FitsV_rel S _ h
      | reaction => exact .rfl
    · cases h2 with
      | command => exact .rfl
      | query h => exact env h

/-- A state is within the counts where a related one of another service is. -/
theorem Within.rel {τ : ServiceTys} {b : ServiceBody T (SubscriptionV T String) Nat τ} {b' : ServiceBody T' (SubscriptionV T' String) Nat τ}
    {ds : List (String × ExternalHandle)} {R : Renaming} {w : Written} (hms : Forall2 (MachineV.Rel R.ctr) b.machines b'.machines)
    {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (h : StateRen R s s') : Within S w s ↔ Within S w s' := by
  have hp := h.pending
  have hr := allFit_iff (r := Pending.Rel R) (fun _ _ h => Pending.fits_rel S h) (Multi.of_forall2 hp)
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨(FitsV_rel S _ h.data).1 h1, (MachinesFit_rel S h.machines).1 h2, hr.1 h3, forall2_length hp ▸ h4, (w.state_rel hms h).symm.trans h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨(FitsV_rel S _ h.data).2 h1, (MachinesFit_rel S h.machines).2 h2, hr.2 h3, forall2_length hp ▸ h4, (w.state_rel hms h).trans h5⟩⟩

end Tazuna.Smt
