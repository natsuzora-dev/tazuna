import Tazuna.Smt.Encode.PrimsThm
import Tazuna.Smt.Encode.Arith

/-! Constructors of variants, requests, and the item with the best key. -/

namespace Tazuna.Smt

open Tazuna.Ir BuildE G
variable {T : Signatures} {M : SolverModel} {L : Layout T} {t : TermTable}

theorem adt_keeps (M : SolverModel) {n : TypeName} {args : List Ty} {hs : L.sort (.adt n args) = .dt (L.dtOf (.adt n args))}
    (v : Fin (TypeDecl.altsAt T n args).length) {fs : ArgsIn t} :
    KeepsOk (variant T (.adt n args) v.val fs hs) fun X x => ∀ y : Ty.dens T ((TypeDecl.altsAt T n args).get v).tys,
      RelVs L ((TypeDecl.altsAt T n args).get v).tys y (X.dens M fs.val) →
        RelV L (.adt n args) (Adt.ofAlts (Alts.inj v y)) (X.den M x.id) :=
  (variant_keeps (M := M)).mono fun X _ x ⟨F, e⟩ y hy => (RelWith_adt L).2 ⟨F.d, F.n, F.h, by
    rw [Adt.toAlts_ofAlts, e]; simpa [RelAlts] using relAlts_inj (L := L) F.d 0 v y _ hy⟩

theorem requestT_keeps {e : Ty} {k : RequestKind T e} {fields : BuildE t ArgsIn} {P : TermTable → (Ty.tuple k.fields).den0 T → Prop}
    (hf : KeepsOk fields fun X xs => ∀ x, P X x → RelStructureFrees L k.fields x (X.dens M xs.val)) :
    KeepsOk (requestT (L := L) k fields) fun X r => ∀ x, P X x → RequestRel L (k.request x) (X.den M r.id) :=
  .look fun F _ => .look fun i hi => .bind hf fun h1 xs hxs => .ofG <| .bind (ctor_keeps _ _ _) fun h2 r hr X hX x hx => by
    obtain ⟨hik, hsame, -⟩ := List.findIdx?_eq_some_iff_getElem.1 (needLazy_ok.1 hi)
    exact ⟨F.d, F.n, i, k, _, F.h, by rw [List.getElem?_eq_getElem hik, eq_of_beq hsame], hr X hX M, x, rfl,
      hxs X (by le_chain) x hx⟩

theorem captured_keeps {Γ : List Ty} {env : ArgsIn t} :
    KeepsOk (variant (L := L) T (.tuple Γ) 0 env) fun X r => ∀ x : (Ty.tuple Γ).den0 T, RelStructureFrees L Γ x (X.dens M env.val) →
      RelStructureFree L (.tuple Γ) x (X.den M r.id) :=
  (variant_keeps (M := M)).mono fun _ _ _ ⟨F, e⟩ _ hx => (RelWith_tuple _).2 ⟨F.d, F.n, _, F.h, e, hx⟩

theorem externalT_keeps {e : Ty} {k : ExternalKind T e} {it : TmIn t (L.sort k.payload)} {ens ans : ArgsIn t} :
    KeepsOk (externalT (L := L) k it ens ans) fun X r => ∀ x : (Ty.tuple k.fields).den0 T, RelStructureFree L k.payload x.1 (X.den M it.id) ∧
      RelStructureFrees L k.ensuresΓ x.2.1 (X.dens M ens.val) ∧ RelStructureFrees L k.responseΓ x.2.2.1 (X.dens M ans.val) →
      RequestRel L (.external (k.request x)) (X.den M r.id) :=
  requestT_keeps (k := .external k) (.bind captured_keeps fun h1 e he => .bind captured_keeps fun h2 a ha =>
    .ok fun X hX x ⟨hx, hx1, hx2⟩ => ⟨_, _, rfl, hx, _, _, rfl, he X (by le_chain) x.2.1 hx1, _, _, rfl, ha X (by le_chain) x.2.2.1 hx2, rfl⟩)

theorem ownT_keeps {e : Ty} {k : OwnKind T e} {it : TmIn t (L.sort k.payload)} {ans : ArgsIn t} :
    KeepsOk (ownT (L := L) k it ans) fun X r => ∀ x : (Ty.tuple k.fields).den0 T, RelStructureFree L k.payload x.1 (X.den M it.id) ∧
      RelStructureFrees L k.onResponse.1 x.2.1 (X.dens M ans.val) → RequestRel L (.own (k.request x)) (X.den M r.id) :=
  requestT_keeps (k := .own k) (.bind captured_keeps fun h1 a ha =>
    .ok fun X hX x ⟨hx, hx1⟩ => ⟨_, _, rfl, hx, _, _, rfl, ha X (by le_chain) x.2.1 hx1, rfl⟩)

section
variable {ss : List SmtSort} {α : Type} {E : α → List Val → Prop} (wins : Int → Int → Bool) (key : α → Int)

theorem winsT_keeps {lt : {u : TermTable} → TmIn u .int → TmIn u .int → Build u (TmIn · .bool)}
    (hlt : ∀ {u} (a b : TmIn u .int), (lt a b).Keeps fun X r => ∀ M, X.den M r.id = .bool (wins (X.den M a.id).toInt (X.den M b.id).toInt))
    (S : SlotsIn t ss) (k : TmIn t .int) (ks : TmsIn .int t) :
    (pickCode.winsT S lt k ks).Keeps fun X w => ∀ kv sv ys, X.den M k.id = .int kv →
      AlignedV X M E (fun y v => v = .int (key y)) S.val ks.val sv ys →
      X.den M w.id = .bool ((ys.filter fun z => !wins kv (key z)).length == 1) :=
  .bind (mapT_keeps (R := fun k' X q => ∀ M, X.den M q.id = .bool (!wins (X.den M k.id).toInt (X.den M k'.id).toInt)) _ _
      fun k' hk _ h => .bind (hlt _ _) fun h1 c hc X hX M => by
        refine (not_keeps _ X hX M).trans ?_
        rw [hc X ((Build.le _).trans hX) M]; rfl) fun h1 qs hqs =>
    .bind (countT_keeps _) fun h2 n hn => .bind (int_keeps 1) fun h3 o ho X hX kv sv ys ek hA => by
      have hX' := (Build.le _).trans hX
      rw [eq_keeps _ _ X hX M, TmIn.lift_id, ho X hX' M,
        hn X (by le_chain) (P := fun z => !wins kv (key z)) M sv ys (alignedV_forall2q _ (fun y _ _ hG hv => by
          rw [hG M, ek, hv]; rfl) (hqs X (by le_chain)) hA)]
      show Val.bool (Val.beq _ _) = _
      simp only [Val.beq]
      congr 1
      (cases e : (List.filter (fun z => !wins kv (key z)) ys).length == 1 <;> simp_all); omega
end

theorem pickCode_keeps {lt : {u : TermTable} → TmIn u .int → TmIn u .int → Build u (TmIn · .bool)} (wins : Int → Int → Bool)
    (hlt : ∀ {u} (a b : TmIn u .int), (lt a b).Keeps fun X r => ∀ M, X.den M r.id = .bool (wins (X.den M a.id).toInt (X.den M b.id).toInt))
    (hirr : ∀ a, wins a a = false) (htrans : ∀ a b c, wins a b = true → wins b c = true → wins a c = true)
    (htot : ∀ a b, a ≠ b → wins a b = true ∨ wins b a = true)
    {a : Ty} {b : TmIn t (L.sort (.bag a))} {xs : (Ty.bag a).den T} (hb : RelV L (.bag a) xs (t.den M b.id))
    {sf : CodeIn L (.fn [a] .int) t} {f : (Ty.fn [a] .int).den T} (hf : Rel M L t (.fn [a] .int) f sf.val) :
    KeepsOk (pickCode T lt a b sf) fun X o =>
      (X.Holds M o.2.tm → Rel M L X (Ty.result a Ty.pickError) (Ty.ofPick (Builtin.pick wins (fun x => f (x, ())) xs)) o.1.val) ∧
      ∀ φ, FRel M L t (.fn [a] .int) f φ sf.val → (X.Holds M o.2.tm ↔ allFit xs fun x => (φ (x, ()) (Fitting.dflt _, ())).1) := by
  let key : a.den T → Int := fun x => f (x, ())
  refine onBag_keeps hb fun h0 d dt S hc hS =>
    .bind (slotTerms_at (T := T) (ps := [a]) (r := .int) (α := a.den T) (fun y => (y, ())) (Fitting.dflt _, ()) eBag_rels (hf.le h0) hS) fun h1 R hR =>
    .bind (.ofG (mapT_keeps (R := fun k X w => ∀ kv sv ys, X.den M k.id = .int kv →
        AlignedV X M (EBag L a) (fun y v => v = .int (key y)) S.val R.terms.val sv ys →
        X.den M w.id = .bool ((ys.filter fun z => !wins kv (key z)).length == 1)) _ _
      fun k hk _ h => winsT_keeps wins key hlt _ _ _)) fun h2 ws hws =>
    .bind .trivial fun h3 dv _ => .bind (.ofG (Q := fun X x => ∀ sv ys, Aligned X M (EBag L a) (winsAll wins key ys) S.val ws.val sv ys →
        ∀ y, ys.find? (winsAll wins key ys) = some y → RelV L a y (X.den M x.id))
      fun X hX sv ys => pickT_keeps (E := EBag L a) (P := winsAll wins key ys) (V := RelV L a)
        (fun hle sl h y ⟨z, e, hz⟩ => by obtain ⟨e', -⟩ := List.cons.inj e; exact e' ▸ hz) _ _ _ _ _ X hX sv ys) fun h4 x hx =>
    .bind (adt_keeps M ⟨0, by simp⟩) fun h5 found hfound => .bind (adt_keeps M (T := T) (n := .prelude .pickError) (args := []) ⟨1, by simp⟩) fun h6 e1 he1 =>
    .bind (adt_keeps M ⟨1, by simp⟩) fun h7 tie htie => .bind (adt_keeps M (T := T) (n := .prelude .pickError) (args := []) ⟨0, by simp⟩) fun h8 e0 he0 =>
    .bind (adt_keeps M ⟨1, by simp⟩) fun h9 em hem => .ofG <| .bind (lit_keeps true) fun h10 tr htr =>
    .bind (anySlotT_keeps _) fun h11 best hbest => .bind (anySlotT_keeps _) fun h12 some hsome =>
    .bind (ite_keeps _ _ _) fun h13 none hnone => .bind (ite_keeps _ _ _) fun h14 r hr => .bind (allSlotT_holds _ _) fun h15 c hc' X hX => ?_
  obtain ⟨sv, ys, hSd, hw, hp, hh, ha, hex⟩ := hR X (by le_chain)
  have hc' := hc' X hX M
  refine ⟨fun hcx => (rel_ofTerm (h := rfl) hX).2 ?_, fun φ hφ => hc'.trans (hex φ (hφ.le h0))⟩
  have hk : AlignedV X M (EBag L a) (fun y v => v = .int (key y)) S.val R.terms.val sv ys :=
    alignedV_mono (fun _ _ h => (RelWith_int L).1 h) (ha (hc'.1 hcx))
  have hwsA : Aligned X M (EBag L a) (winsAll wins key ys) S.val ws.val sv ys :=
    alignedV_forall2q _ (fun y _ _ hG hv => hG (key y) sv ys hv hk) (hws X (by le_chain)) hk
  have hany := hbest X (by le_chain) M sv ys hwsA
  have hne := hsome X (by le_chain) M sv ys (aligned_map (V := fun _ v => v = .bool true) (fun _ => tr.tm)
    (fun _ _ _ => htr X (by le_chain) M) hSd hh)
  have hpick := hx X (by le_chain) sv ys hwsA
  have hW : winsAll wins key xs = winsAll wins key ys := funext fun y => by
    simp only [winsAll, (hp.filter _).length_eq]
  have hfind : xs.find? (winsAll wins key ys) = ys.find? (winsAll wins key ys) := by
    refine find_perm hp.symm ?_
    have := winners_unique wins key hirr htrans xs
    rwa [hW] at this
  show RelV L _ (Ty.ofPick (Builtin.pick wins key xs)) _
  refine Eq.mpr (congrArg (RelV L _ _) (hr X (by le_chain) M)) ?_
  rw [pick_eq wins key hirr htrans htot xs, hW, hfind]
  simp only [TmIn.lift_id, hany]
  cases hy : ys.find? (winsAll wins key ys) with
  | some y =>
    have : ys.any (winsAll wins key ys) = true :=
      List.any_eq_true.2 ⟨y, List.mem_of_find?_eq_some hy, List.find?_some hy⟩
    simp only [this, Val.toBool, ite_true]
    exact hfound X (by le_chain) (y, ()) ⟨_, _, rfl, hpick y hy, rfl⟩
  | none =>
    have : ys.any (winsAll wins key ys) = false := by
      cases e : ys.any (winsAll wins key ys)
      · rfl
      · obtain ⟨y, hy', hw⟩ := List.any_eq_true.1 e
        exact absurd hw (by simp [List.find?_eq_none.1 hy y hy'])
    simp only [this, Val.toBool, Bool.false_eq_true, ite_false, hnone X (by le_chain) M, TmIn.lift_id, hne]
    have hemp : xs.isEmpty = ys.isEmpty := by
      have := hp.length_eq
      cases xs <;> cases ys <;> simp_all
    rw [hemp]
    cases ys with
    | nil =>
      simp only [List.any_nil, Bool.false_eq_true, ite_false, List.isEmpty_nil]
      exact hem X (by le_chain) (Adt.ofAlts (D := Dsl.val T) (n := .prelude .pickError) (args := []) (Alts.inj ⟨0, by simp⟩ ()), ())
        ⟨_, _, rfl, he0 X (by le_chain) () rfl, rfl⟩
    | cons y ys =>
      simp only [List.any_cons, Bool.true_or, ite_true, List.isEmpty_cons]
      exact htie X (by le_chain) (Adt.ofAlts (D := Dsl.val T) (n := .prelude .pickError) (args := []) (Alts.inj ⟨1, by simp⟩ ()), ())
        ⟨_, _, rfl, he1 X (by le_chain) () rfl, rfl⟩
end Tazuna.Smt
