import Tazuna.Smt.Encode.PrimsThm
import Tazuna.Smt.Encode.Arith

/-! Constructors of variants, requests, and the item with the best key. -/

namespace Tazuna.Smt

open Tazuna.Ir BuildE G
variable {T : Signatures} {M : SolverModel} {L : Layout} {t : TermTable}

theorem adt_keeps (M : SolverModel) {n : TypeName} {args : List Ty} {hs : L.sort (.adt n args) = .dt (L.dtOf (.adt n args))}
    (v : Fin (TypeDecl.altsAt T n args).length) {fs : ArgsIn t} :
    KeepsOk (variant T (.adt n args) v.val fs hs) fun X x => ∀ y : Ty.dens T ((TypeDecl.altsAt T n args).get v).tys,
      RelVs L ((TypeDecl.altsAt T n args).get v).tys y (X.dens M fs.val) →
        RelV L (.adt n args) (Adt.ofAlts (Alts.inj v y)) (X.den M x.id) :=
  (variant_keeps (M := M)).mono fun X _ x ⟨F, e⟩ y hy => (RelWith_adt L).2 ⟨F.d, F.n, F.h, by
    rw [Adt.toAlts_ofAlts, e]; simpa [RelAlts] using relAlts_inj (L := L) F.d 0 v y _ hy⟩

theorem externalT_keeps {key : ExternalKey} {it : TmIn t (L.sort key.payload)} {ens ans : ArgsIn t} :
    KeepsOk (externalT T key it ens ans) fun X x => ∃ d n k de da,
      L.find? (.dsl .request [key.event]) = some (d, n) ∧ (L.externalsOf key.event)[k]? = some key ∧
      (∃ m, L.find? (.tuple key.ensures.keyΓ) = some (de, m)) ∧ (∃ m, L.find? (.tuple key.response.Γ) = some (da, m)) ∧
      X.den M x.id = .ctor d k [X.den M it.id, .ctor de 0 (X.dens M ens.val), .ctor da 0 (X.dens M ans.val)] :=
  .look fun F _ => .look fun k hk => .look fun de hde => .look fun da hda => .ofG <|
    .bind (ctor_keeps _ _ _) fun h1 e he => .bind (ctor_keeps _ _ _) fun h2 a ha => .bind (ctor_keeps _ _ _) fun h3 x hx X hX => by
      obtain ⟨hkk, hsame, -⟩ := List.findIdx?_eq_some_iff_getElem.1 (needLazy_ok.1 hk)
      refine ⟨F.d, F.n, k, de, da, F.h, by rw [List.getElem?_eq_getElem hkk, eq_of_beq hsame], tupleD_ok hde, tupleD_ok hda, ?_⟩
      refine (hx X hX M).trans ?_
      simp only [TermTable.dens, List.map_cons, List.map_nil, ArgsIn.cons, ArgsIn.one, ArgsIn.nil]
      rw [show X.den M (e.lift h2).tm.id = _ from he X (by le_chain) M, show X.den M a.tm.id = _ from ha X (by le_chain) M]
      rfl

theorem ownT_keeps {key : OwnKey} {it : TmIn t (L.sort key.payload)} {ans : ArgsIn t} :
    KeepsOk (ownT T key it ans) fun X x => ∃ d n k da,
      L.find? (.dsl .request [key.event]) = some (d, n) ∧ (L.ownsOf key.event)[k]? = some key ∧
      (∃ m, L.find? (.tuple key.response.Γ) = some (da, m)) ∧
      X.den M x.id = .ctor d ((L.externalsOf key.event).length + k) [X.den M it.id, .ctor da 0 (X.dens M ans.val)] :=
  .look fun F _ => .look fun k hk => .look fun da hda => .ofG <|
    .bind (ctor_keeps _ _ _) fun h1 a ha => .bind (ctor_keeps _ _ _) fun h2 x hx X hX => by
      obtain ⟨hkk, hsame, -⟩ := List.findIdx?_eq_some_iff_getElem.1 (needLazy_ok.1 hk)
      refine ⟨F.d, F.n, k, da, F.h, by rw [List.getElem?_eq_getElem hkk, eq_of_beq hsame], tupleD_ok hda, ?_⟩
      refine (hx X hX M).trans ?_
      simp only [TermTable.dens, List.map_cons, List.map_nil, ArgsIn.cons, ArgsIn.one, ArgsIn.nil]
      exact congrArg (fun a => Val.ctor F.d _ [_, a]) (ha X (by le_chain) M)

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
