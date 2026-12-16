import Tazuna.Trace.LineTree
import Tazuna.Trace.WireThm
import Tazuna.Semantics.StepSame

namespace Tazuna.Ir

variable {T : List TypeDecl}

theorem ValRen.refl_inv : ValRen.refl.inv = ValRen.refl := by
  simp only [ValRen.inv, ValRen.refl, PartialBijection.toValRen, PartialBijection.inv, PartialBijection.refl,
    ValRen.mk.injEq, PartialBijection.mk.injEq, Int.neg_zero, and_true]
  funext a b; exact propext eq_comm

theorem Ty.same_symm {t : Ty} {x y : t.den0 T} (h : Ty.Same t x y) : Ty.Same t y x := by
  have := Ty.rel0_inv.1 h; rwa [ValRen.refl_inv] at this

end Tazuna.Ir

namespace Tazuna.Trace

open Tazuna.Ir

variable {T : List TypeDecl}

section Lists
variable {α β γ δ : Type}

theorem keysUnique_forall2 {κ κ' ν ν' : Type} {f : κ → κ → Bool} {g : κ' → κ' → Bool} {r : κ × ν → κ' × ν' → Prop}
    (hfg : ∀ a b a' b', r a a' → r b b' → f a.1 b.1 = g a'.1 b'.1) :
    {l : List (κ × ν)} → {l' : List (κ' × ν')} → Forall2 r l l' → KeysUnique f l → KeysUnique g l'
  | [], [], _, _ => List.Pairwise.nil
  | a :: l, a' :: l', ⟨h, hs⟩, hu => by
    unfold KeysUnique at hu ⊢
    rw [List.pairwise_cons] at hu ⊢
    refine ⟨fun b' hb' => ?_, keysUnique_forall2 hfg hs hu.2⟩
    obtain ⟨b, hb, hbb⟩ := forall2_mem_right hs b' hb'
    have := hu.1 b hb
    rw [← hfg a b a' b' h hbb, ← hfg b a b' a' hbb h]; exact this
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

end Lists

section Trees

theorem encNil_null {vs : List (Alt Ty)} {x : (Ty.semAltsWith Dsl.base T vs).1} {w : Wire}
    (h : encNil vs x = some w) : w = .null := by
  match vs, x with
  | [], x => exact nomatch x
  | ⟨_, []⟩ :: _, .inl () => have h : some Wire.null = some w := h; cases h; rfl
  | ⟨_, _ :: _⟩ :: _, .inl _ => have h : none = some w := h; cases h
  | ⟨_, fs⟩ :: _, .inr _ => cases fs <;> (have h : none = some w := h; cases h)

theorem encNil_rel : {vs : List (Alt Ty)} →
    {r : (v : Fin vs.length) → (Ty.semsWith Dsl.base T (vs.get v).tys).1 → (Ty.semsWith Dsl.base T (vs.get v).tys).1 → Prop} →
    {x y : (Ty.semAltsWith Dsl.base T vs).1} → Alts.Rel2 r x y → encNil vs x = encNil vs y
  | [], _, x, _, _ => nomatch x
  | ⟨_, []⟩ :: _, _, .inl (), .inl (), _ => rfl
  | ⟨_, _ :: _⟩ :: _, _, .inl _, .inl _, _ => rfl
  | ⟨_, fs⟩ :: _, _, .inr _, .inr _, _ => by cases fs <;> rfl
  | _ :: _, _, .inl _, .inr _, h | _ :: _, _, .inr _, .inl _, h => h.elim

theorem valAlts_inl {a : Alt Ty} {vs : List (Alt Ty)}
    {F : (v : Fin (a :: vs).length) → (Ty.semsWith Dsl.base T ((a :: vs).get v).tys).1 → Option (List (Tree Key))}
    (x : (Ty.semsWith Dsl.base T a.tys).1) :
    valAlts (a :: vs) (.inl (Fields.ofDens x)) F =
      (do let _ ← a.keys?; let ts ← F ⟨0, by simp⟩ x; pure (.seq (.atom (.bin a.name) :: ts))) := rfl

/-- `encsBy` on related tuples, given that each value's image relates. -/
theorem encsBy_rel2 {β : Type} {S : β → β → Prop} : {ts : List Ty} →
    {r : (t : Ty) → t ∈ ts → t.den0 T → t.den0 T → Prop} → {f : (t : Ty) → t ∈ ts → t.den0 T → Option β} →
    (∀ t m a b, r t m a b → ∀ e, f t m a = some e → ∃ e', f t m b = some e' ∧ S e e') →
    {x y : (Ty.semsWith Dsl.base T ts).1} → Dens.Rel2 ts r x y → ∀ es, encsBy ts x f = some es →
    ∃ es', encsBy ts y f = some es' ∧ Forall2 S es es'
  | [], _, _, _, (), (), _, es, h => by simp only [encsBy, Option.some.injEq] at h; subst h; exact ⟨[], rfl, trivial⟩
  | _ :: _, _, _, hf, (x, xs), (y, ys), ⟨h, hs⟩, es, he => by
    simp only [encsBy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨e, h1, es0, h2, rfl⟩ := he
    obtain ⟨e', h1', s1⟩ := hf _ _ x y h e h1
    obtain ⟨es', h2', s2⟩ := encsBy_rel2 (fun t m => hf t (List.mem_cons_of_mem _ m)) hs es0 h2
    exact ⟨e' :: es', by simp [encsBy, h1', h2'], s1, s2⟩

/-- `valAlts` on related variants, given that each variant's fields' trees relate. -/
theorem valAlts_same : {vs : List (Alt Ty)} →
    {r : (v : Fin vs.length) → (Ty.semsWith Dsl.base T (vs.get v).tys).1 → (Ty.semsWith Dsl.base T (vs.get v).tys).1 → Prop} →
    {F : (v : Fin vs.length) → (Ty.semsWith Dsl.base T (vs.get v).tys).1 → Option (List (Tree Key))} →
    (∀ v a b, r v a b → ∀ ts, F v a = some ts → ∃ ts', F v b = some ts' ∧ Forall2 Tree.Same ts ts') →
    {x y : (Ty.semAltsWith Dsl.base T vs).1} → Alts.Rel2 r x y → ∀ te, valAlts vs x F = some te →
    ∃ te', valAlts vs y F = some te' ∧ Tree.Same te te'
  | [], _, _, _, x, _, _, _, _ => nomatch x
  | a :: vs, _, F, hf, .inl x, .inl y, h, te, hx => by
    rw [← Fields.ofDens_toDens x, valAlts_inl] at hx
    rw [← Fields.ofDens_toDens y, valAlts_inl]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨keys, hk, ts, hts, rfl⟩ := hx
    obtain ⟨ts', hts', hs⟩ := hf _ _ _ h ts hts
    exact ⟨.seq (.atom (.bin a.name) :: ts'), by simp only [hk, hts', Option.bind_eq_bind, Option.bind_some, Option.pure_def],
      Tree.same_seq.2 ⟨rfl, hs⟩⟩
  | _ :: _, _, _, hf, .inr _, .inr _, h, te, hx => valAlts_same (fun v => hf v.succ) h te hx
  | _ :: _, _, _, _, .inl _, .inr _, h, _, _ | _ :: _, _, _, _, .inr _, .inl _, h, _, _ => h.elim

theorem valTree_same : (t : Ty) → (x y : t.den0 T) → Ty.Same t x y → (te : Tree Key) → valTree t x = some te →
    ∃ te', valTree t y = some te' ∧ Tree.Same te te'
  | .int, x, y, h, te, hx => by cases Ty.relWith_int.1 h; exact ⟨te, hx, rfl⟩
  | .str, x, y, h, te, hx => by cases Ty.relWith_str.1 h; exact ⟨te, hx, rfl⟩
  | .span, x, y, h, te, hx => by cases Ty.relWith_span.1 h; exact ⟨te, hx, rfl⟩
  | .bool, x, y, h, te, hx => by cases Ty.relWith_bool.1 h; exact ⟨te, hx, rfl⟩
  | .point _, x, y, h, te, hx => by
    have h : x = y := PartialBijection.point_eq (Ty.relWith_point.1 h); subst h; exact ⟨te, hx, rfl⟩
  | .id, x, y, h, te, hx => by
    have h : IdV.Rel ValRen.refl x y := Ty.relWith_id.1 h
    rcases h with ⟨s, rfl, rfl⟩ | ⟨c, c', i, hc, rfl, rfl⟩
    · exact ⟨te, hx, rfl⟩
    · have hc : c = c' := hc
      subst hc; exact ⟨te, hx, rfl⟩
  | .list t, xs, ys, h, te, hx => by
    simp only [valTree, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    obtain ⟨tes', h1, h2⟩ := mapM_rel2 (S := Tree.Same) (fun a c hac b hb => valTree_same t a c hac b hb)
      (show Forall2 (Ty.Same t) xs ys from Ty.relWith_list.1 h) htes
    exact ⟨.seq tes', by simp [valTree, h1], Tree.same_seq.2 h2⟩
  | .bag t, xs, ys, h, te, hx => by
    simp only [valTree, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    obtain ⟨tes', h1, h2⟩ := mapM_multi (S := Tree.Same) (fun a c hac b hb => valTree_same t a c hac b hb)
      (show Multi (Ty.Same t) xs ys from Ty.relWith_bag.1 h) htes
    exact ⟨.bag tes', by simp [valTree, h1], Tree.same_bag.2 h2⟩
  | .tuple ts, x, y, h, te, hx => by
    rw [valTree_tuple, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    obtain ⟨tes', h1, h2⟩ := encsBy_rel2 (S := Tree.Same) (fun t _ a b hab e he => valTree_same t a b hab e he)
      (Ty.relWith_tuple.1 h) tes htes
    exact ⟨.seq tes', by rw [valTree_tuple, show valTrees ts y = some tes' from h1]; rfl, Tree.same_seq.2 h2⟩
  | .adt i a, x, y, h, te, hx => by
    by_cases hi : i = PreludeTy.nil.index
    · subst hi
      rw [valTree_nil] at hx ⊢
      rw [← encNil_rel (Ty.relWith_adt.1 h)]
      exact ⟨te, hx, rfl⟩
    rw [valTree_adt hi] at hx ⊢
    split at hx
    · rename_i hnd
      rw [ite_eq_left hnd]
      exact valAlts_same (F := fun _ y => valTrees _ y) (fun v a b hab ts hts => encsBy_rel2 (S := Tree.Same)
        (fun t _ a b hab e he => valTree_same t a b hab e he) hab ts hts) (Ty.relWith_adt.1 h) te hx
    · cases hx
  | .table k v, x, y, h, te, hx => by
    simp only [valTree, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    obtain ⟨tes', h1, h2⟩ := mapM_multi (S := Tree.Same)
      (g := fun (e : k.den0 T × v.den0 T) => do pure (Tree.seq [← valTree k e.1, ← valTree v e.2]))
      (fun a c ⟨hk, hv⟩ b hb => by
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
        obtain ⟨ta, ha, tb, hb', rfl⟩ := hb
        obtain ⟨ta', ha', hsa⟩ := valTree_same k a.1 c.1 hk ta ha
        obtain ⟨tb', hb'', hsb⟩ := valTree_same v a.2 c.2 hv tb hb'
        exact ⟨.seq [ta', tb'], by simp [ha', hb''], Tree.same_seq.2 ⟨hsa, hsb, trivial⟩⟩)
      (show Multi (fun e e' => Ty.Same k e.1 e'.1 ∧ Ty.Same v e.2 e'.2) x.1 y.1 from Ty.relWith_table.1 h) htes
    exact ⟨.bag tes', by simp only [valTree]; erw [h1]; rfl, Tree.same_bag.2 h2⟩
  | .fn .., _, _, _, _, hx | .param _, _, _, _, _, hx | .dsl .., _, _, _, _, hx => by simp [valTree] at hx
termination_by t => t.size T

theorem encNil_decNil (vs : List (Alt Ty)) (w : Wire) (y : (Ty.semAltsWith Dsl.base T vs).1)
    (h : decNil vs w = some y) : encNil vs y = some w := by
  match vs, w with
  | ⟨_, []⟩ :: _, .null => simp only [decNil] at h; cases h; rfl
  | [], _ | ⟨_, _ :: _⟩ :: _, _ | ⟨_, []⟩ :: _, .bool _ | ⟨_, []⟩ :: _, .num _ | ⟨_, []⟩ :: _, .str _ | ⟨_, []⟩ :: _, .arr _
  | ⟨_, []⟩ :: _, .obj _ => simp [decNil] at h

theorem litTree_same {α γ : Type} [Leaf γ] {f : α → γ} {w w' : Wire} {t : Tree α} {t' : Tree γ}
    (h : litTree w = some t) (h' : litTree w' = some t') (hs : Tree.Same (t.map f) t') : w = w' := by
  cases w <;> simp only [litTree, reduceCtorEq] at h <;> cases w' <;> simp only [litTree, reduceCtorEq] at h' <;>
    cases h <;> cases h' <;> simp only [Tree.map, Tree.same_atom, ErlangTerm.atom.injEq] at hs
  all_goals first
    | rfl
    | (rename_i b b'; cases b <;> cases b' <;> simp_all)

theorem head_name {α γ : Type} [Leaf γ] {f : α → γ} {a b : String} {ts : List (Tree α)} {ts' : List (Tree γ)}
    (h : Tree.Same ((Tree.seq (.atom (.bin a) :: ts)).map f) (.seq (.atom (.bin b) :: ts'))) : a = b := by
  simp only [Tree.map, Tree.maps, Tree.same_seq] at h
  simpa [Tree.map, Tree.same_atom] using h.1

/- `valTree` unfolds only on values typed by its own carrier, so these take a scalar typed so. -/
theorem valTree_int (n : Ty.den0 T .int) : valTree .int n = some (.atom (.int n)) := by rw [valTree]
theorem valTree_span (n : Ty.den0 T .span) : valTree .span n = some (.atom (.int n)) := by rw [valTree]
theorem valTree_point (u : TimeUnit) (n : Ty.den0 T (.point u)) : valTree (.point u) n = some (.atom (.int n)) := by
  rw [valTree]
theorem valTree_str (s : Ty.den0 T .str) : valTree .str s = some (.atom (.bin s.1)) := by rw [valTree]
theorem valTree_table {k v : Ty} (x : Ty.den0 T (.table k v)) :
    valTree (.table k v) x =
      (x.1.mapM fun (e : Ty.den0 T k × Ty.den0 T v) => do pure (Tree.seq [← valTree k e.1, ← valTree v e.2])).map .bag := by
  rw [valTree]
theorem valTree_bool (b : Ty.den0 T .bool) : valTree .bool b = litTree (.bool b) := by rw [valTree]
theorem valTree_id (x : Ty.den0 T .id) : valTree .id x = match x with
    | .fresh a b => some (.leaf (.id (.fresh a b)))
    | .named s => some (.atom (.bin s.1)) := by
  rw [valTree.eq_def]; cases x <;> rfl

theorem valAlts_head {vs : List (Alt Ty)}
    {F : (v : Fin vs.length) → (Ty.semsWith Dsl.base T (vs.get v).tys).1 → Option (List (Tree Key))}
    (x : (Ty.semAltsWith Dsl.base T vs).1) (te : Tree Key) (h : valAlts vs x F = some te) :
    ∃ a ∈ vs, ∃ ts, te = .seq (.atom (.bin a.name) :: ts) := by
  simp only [valAlts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨-, -, ts, -, rfl⟩ := h
  exact ⟨_, List.get_mem _ _, ts, rfl⟩

theorem wireAlts_head (kvs : List (String × Wire)) (tag : String) : {vs : List (Alt Ty)} →
    {G : (v : Fin vs.length) → List String → Option (List (Tree Name))} → (tl : Tree Name) →
    wireAlts kvs tag vs G = some tl → ∃ ts, tl = .seq (.atom (.bin tag) :: ts)
  | [], _, _, h => by simp [wireAlts] at h
  | ⟨n, fs⟩ :: vs, G, tl, h => by
    simp only [wireAlts] at h
    split at h
    · rename_i hn
      subst hn
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨keys, -, h⟩ := h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨ts, -, h⟩ := h
        exact ⟨ts, h.symm⟩
      · cases h
    · exact wireAlts_head kvs tag tl h

theorem wireTree_tuple_inv {ts : List Ty} {w : Wire} {tl : Tree Name} (h : wireTree (T := T) (.tuple ts) w = some tl) :
    ∃ ws tls, w = .arr ws ∧ wireTrees (T := T) ts ws = some tls ∧ tl = .seq tls := by
  cases w with
  | arr ws =>
    rw [wireTree_tuple, Option.map_eq_some_iff] at h
    obtain ⟨tls, h, rfl⟩ := h
    exact ⟨ws, tls, rfl, h, rfl⟩
  | _ => rw [wireTree.eq_def] at h; cases h

theorem pairOf_eq_some {α γ : Type} {f : Wire → Option α} {g : Wire → Option γ} {w : Wire} {p : α × γ}
    (h : pairOf f g w = some p) : ∃ wa wb, w = .arr [wa, wb] ∧ f wa = some p.1 ∧ g wb = some p.2 := by
  unfold pairOf at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨_, _, rfl, ha, hb⟩
  · cases h

theorem wireTree_id {w : Wire} {tl : Tree Name} (h : wireTree (T := T) .id w = some tl) :
    (∃ s, w = .str s ∧ tl = .atom (.bin s)) ∨ ∃ s, w = freshWire s ∧ tl = .leaf (.id s) := by
  rw [wireTree.eq_def] at h
  rcases w with _ | _ | _ | s | _ | kvs
  · exact absurd (h : none = some tl) (by simp)
  · exact absurd (h : none = some tl) (by simp)
  · exact absurd (h : none = some tl) (by simp)
  · exact .inl ⟨s, rfl, (Option.some.inj (h : some _ = some tl)).symm⟩
  · exact absurd (h : none = some tl) (by simp)
  · have h : (freshName? kvs).map (fun s => (Tree.leaf (Name.id s) : Tree Name)) = some tl := h
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨s, by rw [freshName?_eq.1 hs]; rfl, rfl⟩

theorem freshOf_eq {i y : IdV} (h : freshOf (some i) = some y) : y = i ∧ ∃ a b, i = .fresh a b := by
  rcases i with ⟨a, b⟩ | s
  · cases h; exact ⟨rfl, a, b, rfl⟩
  · cases h

def Undoes (lookup : String → Option IdV) (β : Key → Name) (ks : List Key) : Prop :=
  ∀ i s, Key.id i ∈ ks → β (.id i) = .id s → lookup s = some i

theorem Undoes.mono {lookup : String → Option IdV} {β : Key → Name} {ks ks' : List Key} (h : Undoes lookup β ks)
    (hs : ∀ k ∈ ks', k ∈ ks) : Undoes lookup β ks' := fun i s hi he => h i s (hs _ hi) he

section
variable {lookup : String → Option IdV} {β : Key → Name}

/-- Reading a tuple back from wire values whose trees match its trees, given it value by value. -/
theorem decsBy_of_trees : {ts : List Ty} → {r : (t : Ty) → t ∈ ts → t.den0 T → t.den0 T → Prop} →
    {f : (t : Ty) → t ∈ ts → t.den0 T → Option (Tree Key)} → {g : (t : Ty) → t ∈ ts → Wire → Option (Tree Name)} →
    {d : (t : Ty) → t ∈ ts → Wire → Option (t.den0 T)} →
    (∀ t m x w te tl, f t m x = some te → g t m w = some tl → Tree.Same (te.map β) tl → Undoes lookup β te.leaves →
      ∃ y, d t m w = some y ∧ r t m x y) →
    (x : (Ty.semsWith Dsl.base T ts).1) → (ws : List Wire) → (tes : List (Tree Key)) → (tls : List (Tree Name)) →
    encsBy ts x f = some tes → wireTreesBy ts ws g = some tls →
    Forall2 (fun a c => Tree.Same (a.map β) c) tes tls → Undoes lookup β (Tree.leavess tes) →
    ∃ y, decsBy ts ws d = some y ∧ Dens.Rel2 ts r x y
  | [], _, _, _, _, _, (), ws, tes, tls, hx, hw, _, _ => by
    simp only [encsBy, Option.some.injEq] at hx; subst hx
    cases ws with
    | nil => exact ⟨(), rfl, trivial⟩
    | cons => simp [wireTreesBy] at hw
  | _ :: _, _, _, _, _, hd, (x, xs), ws, tes, tls, hx, hw, hs, hu => by
    simp only [encsBy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨te, h1, tes', h2, rfl⟩ := hx
    cases ws with
    | nil => simp [wireTreesBy] at hw
    | cons w ws =>
      simp only [wireTreesBy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hw
      obtain ⟨tl, h3, tls', h4, rfl⟩ := hw
      obtain ⟨y, hy, hr⟩ := hd _ _ x w te tl h1 h3 hs.1 (hu.mono fun _ hk => by simp [Tree.leavess, hk])
      obtain ⟨ys, hys, hrs⟩ := decsBy_of_trees (fun t m => hd t (List.mem_cons_of_mem _ m)) xs ws tes' tls' h2 h4 hs.2
        (hu.mono fun _ hk => by simp [Tree.leavess, hk])
      exact ⟨(y, ys), by simp [decsBy, hy, hys], hr, hrs⟩

/-- `decsBy_of_trees` for values read from an object by keys. -/
theorem decFieldsBy_of_trees (kvs : List (String × Wire)) : {ts : List Ty} →
    {r : (t : Ty) → t ∈ ts → t.den0 T → t.den0 T → Prop} →
    {f : (t : Ty) → t ∈ ts → t.den0 T → Option (Tree Key)} → {g : (t : Ty) → t ∈ ts → Wire → Option (Tree Name)} →
    {d : (t : Ty) → t ∈ ts → Wire → Option (t.den0 T)} →
    (∀ t m x w te tl, f t m x = some te → g t m w = some tl → Tree.Same (te.map β) tl → Undoes lookup β te.leaves →
      ∃ y, d t m w = some y ∧ r t m x y) →
    (keys : List String) → (x : (Ty.semsWith Dsl.base T ts).1) → (tes : List (Tree Key)) → (tls : List (Tree Name)) →
    encsBy ts x f = some tes → wireFieldsBy kvs ts keys g = some tls →
    Forall2 (fun a c => Tree.Same (a.map β) c) tes tls → Undoes lookup β (Tree.leavess tes) →
    ∃ y, decFieldsBy kvs ts keys d = some y ∧ Dens.Rel2 ts r x y
  | [], _, _, _, _, _, keys, (), tes, tls, hx, hw, _, _ => by
    simp only [encsBy, Option.some.injEq] at hx; subst hx
    cases keys with
    | nil => exact ⟨(), rfl, trivial⟩
    | cons => simp [wireFieldsBy] at hw
  | _ :: _, _, _, _, _, hd, keys, (x, xs), tes, tls, hx, hw, hs, hu => by
    simp only [encsBy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨te, h1, tes', h2, rfl⟩ := hx
    cases keys with
    | nil => simp [wireFieldsBy] at hw
    | cons key keys =>
      simp only [wireFieldsBy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hw
      obtain ⟨w, hkw, tl, h3, tls', h4, rfl⟩ := hw
      obtain ⟨y, hy, hr⟩ := hd _ _ x w te tl h1 h3 hs.1 (hu.mono fun _ hk => by simp [Tree.leavess, hk])
      obtain ⟨ys, hys, hrs⟩ := decFieldsBy_of_trees kvs (fun t m => hd t (List.mem_cons_of_mem _ m)) keys xs tes' tls'
        h2 h4 hs.2 (hu.mono fun _ hk => by simp [Tree.leavess, hk])
      exact ⟨(y, ys), by simp [decFieldsBy, hkw, hy, hys], hr, hrs⟩

/-- Reading a value of variants back from a wire object whose tree matches its tree, given it variant by variant. -/
theorem decAlts_of_trees (tag : String) (kvs : List (String × Wire)) : {vs : List (Alt Ty)} → (vs.map (·.name)).Nodup →
    {r : (v : Fin vs.length) → (Ty.semsWith Dsl.base T (vs.get v).tys).1 → (Ty.semsWith Dsl.base T (vs.get v).tys).1 → Prop} →
    {F : (v : Fin vs.length) → (Ty.semsWith Dsl.base T (vs.get v).tys).1 → Option (List (Tree Key))} →
    {G : (v : Fin vs.length) → List String → Option (List (Tree Name))} →
    {H : (v : Fin vs.length) → List String → Option (Ty.semsWith Dsl.base T (vs.get v).tys).1} →
    (∀ v x keys tes tls, F v x = some tes → G v keys = some tls → Forall2 (fun a c => Tree.Same (a.map β) c) tes tls →
      Undoes lookup β (Tree.leavess tes) → ∃ y, H v keys = some y ∧ r v x y) →
    (x : (Ty.semAltsWith Dsl.base T vs).1) → (te : Tree Key) → (tl : Tree Name) →
    valAlts vs x F = some te → wireAlts kvs tag vs G = some tl → Tree.Same (te.map β) tl → Undoes lookup β te.leaves →
    ∃ y, decAlts kvs tag vs H = some y ∧ Alts.Rel2 r x y
  | [], _, _, _, _, _, _, x, _, _, _, _, _, _ => nomatch x
  | ⟨n, fs⟩ :: vs, _, _, F, G, H, hf, .inl x, te, tl, hx, hw, hs, hu => by
    rw [← Fields.ofDens_toDens x, valAlts_inl] at hx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨keys0, hk0, ts, hts, rfl⟩ := hx
    by_cases hn : n = tag
    · subst hn
      simp only [wireAlts, ↓reduceIte, hk0, Option.bind_eq_bind, Option.bind_some] at hw
      split at hw
      · rename_i hlen
        simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hw
        obtain ⟨tls, htls, rfl⟩ := hw
        simp only [Tree.map, Tree.maps, Tree.same_seq, Forall2] at hs
        rw [Tree.maps_eq] at hs
        obtain ⟨y, hy, hr⟩ := hf _ _ _ ts tls hts htls (forall2_map_left_iff.1 hs.2)
          (hu.mono fun _ hk => by simp [Tree.leaves, Tree.leavess, hk])
        refine ⟨.inl (Fields.ofDens y), ?_, hr⟩
        rw [decAlts, ite_eq_left rfl, hk0]
        simp only [Option.bind_eq_bind, Option.bind_some, hlen, beq_self_eq_true, ↓reduceIte, hy, Option.pure_def]
      · cases hw
    · simp only [wireAlts, hn, ↓reduceIte] at hw
      obtain ⟨ts', rfl⟩ := wireAlts_head kvs tag tl hw
      exact absurd (head_name hs) hn
  | ⟨n, fs⟩ :: vs, hnd, _, F, _, _, hf, .inr x, te, tl, hx, hw, hs, hu => by
    have hx : valAlts vs x (fun v => F v.succ) = some te := hx
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hn : n = tag
    · subst hn
      obtain ⟨a, ha, ts, rfl⟩ := valAlts_head x te hx
      obtain ⟨ts', rfl⟩ := wireAlts_head kvs n tl hw
      exact absurd (List.mem_map.2 ⟨a, ha, head_name hs⟩) hnd.1
    · simp only [wireAlts, hn, ↓reduceIte] at hw
      obtain ⟨y, hy, hr⟩ := decAlts_of_trees tag kvs hnd.2 (fun v => hf v.succ) x te tl hx hw hs hu
      exact ⟨.inr y, by simp only [decAlts, hn, ↓reduceIte, hy]; rfl, hr⟩

end

section
variable (lookup : String → Option IdV) (β : Key → Name)

theorem tree_dec : (t : Ty) → t.comparable T = true → (x : t.den0 T) → (w : Wire) → (te : Tree Key) → (tl : Tree Name) →
    valTree t x = some te → wireTree (T := T) t w = some tl → Tree.Same (te.map β) tl → Undoes lookup β te.leaves →
    ∃ y, dec lookup t w = some y ∧ Ty.Same t x y
  | .int, _, x, w, te, tl, hx, hw, hs, _ | .span, _, x, w, te, tl, hx, hw, hs, _ => by
    cases w <;> simp only [wireTree, reduceCtorEq] at hw
    simp only [valTree, Option.some.injEq] at hx hw; subst hx hw
    simp only [Tree.map, Tree.same_atom] at hs
    cases ErlangTerm.int.inj hs
    exact ⟨_, by rw [dec.eq_def], Ty.rel0_refl _ rfl _⟩
  | .str, _, x, w, te, tl, hx, hw, hs, _ => by
    cases w <;> simp only [wireTree, reduceCtorEq] at hw
    simp only [valTree, Option.some.injEq] at hx hw; subst hx hw
    simp only [Tree.map, Tree.same_atom] at hs
    cases ErlangTerm.bin.inj hs
    exact ⟨_, by rw [dec.eq_def]; exact Str.of?_val x, Ty.rel0_refl _ rfl _⟩
  | .point u, _, x, w, te, tl, hx, hw, hs, _ => by
    cases w <;> simp only [wireTree, reduceCtorEq] at hw
    simp only [valTree, Option.some.injEq] at hx hw; subst hx hw
    simp only [Tree.map, Tree.same_atom] at hs
    cases ErlangTerm.int.inj hs
    exact ⟨_, by rw [dec.eq_def], Ty.rel0_refl _ rfl _⟩
  | .id, _, .fresh a b, w, te, tl, hx, hw, hs, hu => by
    simp only [valTree, Option.some.injEq] at hx; subst hx
    rcases wireTree_id hw with ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩
    · exact absurd (Tree.Same.tag hs) (by simp [Tree.map, Tree.tag])
    · simp only [Tree.map] at hs
      refine ⟨_, ?_, Ty.rel0_refl .id rfl _⟩
      rw [dec.eq_def]
      show (freshName? [("fresh", .str s)]).bind (fun s => freshOf (lookup s)) = _
      simp only [freshName?, Option.bind_some, hu _ s (by simp [Tree.leaves]) (Tree.same_leaf.1 hs)]; rfl
  | .id, _, .named n, w, te, tl, hx, hw, hs, _ => by
    simp only [valTree, Option.some.injEq] at hx; subst hx
    rcases wireTree_id hw with ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩
    · simp only [Tree.map, Tree.same_atom] at hs
      cases ErlangTerm.bin.inj hs
      refine ⟨_, ?_, Ty.rel0_refl .id rfl _⟩
      rw [dec.eq_def]
      show (Str.of? n.1).map IdV.named = _
      rw [Str.of?_val]; rfl
    · exact absurd (Tree.Same.tag hs) (by simp [Tree.map, Tree.tag])
  | .list t, hc, xs, w, te, tl, hx, hw, hs, hu => by
    simp only [valTree, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    cases w <;> simp only [wireTree, reduceCtorEq, Option.map_eq_some_iff] at hw
    obtain ⟨tls, htls, rfl⟩ := hw
    simp only [Tree.map, Tree.maps_eq, Tree.same_seq, forall2_map_left_iff] at hs
    obtain ⟨ys, hys, hr⟩ := mapM_back (R := fun a c => Tree.Same (a.map β) c ∧ Undoes lookup β a.leaves)
      (fun x w a c ha hc' h => tree_dec t hc x w a c ha hc' h.1 h.2) htes htls
      (forall2_and_mem hs fun a ha => hu.mono fun _ hk => Tree.mem_leavess ha hk)
    exact ⟨ys, by rw [dec_list]; exact hys, Ty.relWith_list.2 hr⟩
  | .bag t, hc, xs, w, te, tl, hx, hw, hs, hu => by
    simp only [valTree, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    cases w <;> simp only [wireTree, reduceCtorEq, Option.map_eq_some_iff] at hw
    obtain ⟨tls, htls, rfl⟩ := hw
    simp only [Tree.map, Tree.maps_eq, Tree.same_bag, multi_map_left_iff] at hs
    obtain ⟨zs, hz, hp⟩ := hs
    obtain ⟨ws', hws', hf⟩ := forall2_perm hp.symm (mapM_forall2 htls)
    obtain ⟨ys', hys', hr⟩ := mapM_back (R := fun a c => Tree.Same (a.map β) c ∧ Undoes lookup β a.leaves)
      (fun x w a c ha hc' h => tree_dec t hc x w a c ha hc' h.1 h.2) htes (mapM_of_forall2 hf)
      (forall2_and_mem hz fun a ha => hu.mono fun _ hk => Tree.mem_leavess ha hk)
    obtain ⟨ys, hys, hp'⟩ := mapM_perm hws' hys'
    exact ⟨ys, by rw [dec_bag]; exact hys, Ty.relWith_bag.2 ⟨ys', hr, hp'⟩⟩
  | .tuple ts, hc, x, w, te, tl, hx, hw, hs, hu => by
    rw [valTree_tuple, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    obtain ⟨ws, tls, rfl, htls, rfl⟩ := wireTree_tuple_inv hw
    simp only [Tree.map, Tree.maps_eq, Tree.same_seq, forall2_map_left_iff] at hs
    obtain ⟨y, hy, hr⟩ := decsBy_of_trees (d := fun t _ w => dec lookup t w)
      (fun t m x w te tl h1 h2 h3 h4 => tree_dec t (Ty.comparables_iff.1 hc t m) x w te tl h1 h2 h3 h4)
      x ws tes tls htes htls hs hu
    exact ⟨y, by rw [dec_tuple]; exact hy, Ty.relWith_tuple.2 hr⟩
  | .bool, _, x, w, te, tl, hx, hw, hs, _ => by
    simp only [valTree] at hx
    cases w <;> simp only [wireTree, reduceCtorEq] at hw
    cases litTree_same hx hw hs
    exact ⟨x, by rw [dec.eq_def], Ty.rel0_refl _ rfl _⟩
  | .adt i a, hc, x, w, te, tl, hx, hw, hs, hu => by
    by_cases hi : i = PreludeTy.nil.index
    · subst hi
      rw [valTree_nil, Option.bind_eq_some_iff] at hx
      obtain ⟨w0, h0, hl0⟩ := hx
      rw [wireTree_nil] at hw
      split at hw
      · rw [← litTree_same hl0 hw hs]
        refine ⟨x, ?_, Ty.rel0_refl _ hc x⟩
        rw [dec_nil, decNil_encNil _ _ w0 h0, Option.map_some, Adt.ofAlts_toAlts]
      · cases hw
    rw [valTree_adt hi] at hx
    rw [wireTree_adt hi] at hw
    split at hx
    case isFalse => cases hx
    case isTrue hnd =>
    rw [ite_eq_left hnd] at hw
    have hca := Ty.comparable_adt_iff.1 hc
    cases hv : variantOf? w with
    | none => simp [hv] at hw
    | some p =>
      obtain ⟨tag, kvs⟩ := p
      simp only [hv, Option.bind_some] at hw
      obtain ⟨y, hy, hr⟩ := decAlts_of_trees tag kvs hnd
        (r := fun _ a b => Ty.relsWith Dsl.base (Dsl.rel0 ValRen.refl) ValRen.refl _ a b)
        (H := fun _ keys => decFields lookup kvs _ keys)
        (fun v a keys tes tls h1 h2 h3 h4 => decFieldsBy_of_trees kvs (d := fun t _ w => dec lookup t w)
          (fun t m x w te tl h1 h2 h3 h4 => tree_dec t (hca _ (List.get_mem _ _) t m) x w te tl h1 h2 h3 h4)
          keys a tes tls h1 h2 h3 h4)
        (Adt.toAlts x) te tl hx hw hs hu
      refine ⟨Adt.ofAlts y, ?_, ?_⟩
      · rw [dec_adt lookup hi, ite_eq_left hnd]
        simp only [hv, Option.bind_some, hy, Option.map_some]
      · exact Ty.relWith_adt.2 (by rw [Adt.toAlts_ofAlts]; exact hr)
  | .table k v, hc, x, w, te, tl, hx, hw, hs, hu => by
    simp only [Ty.comparable_table, Bool.and_eq_true] at hc
    simp only [valTree, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    cases w <;> simp only [wireTree, reduceCtorEq, Option.map_eq_some_iff] at hw
    obtain ⟨tls, htls, rfl⟩ := hw
    rename_i ws
    simp only [Tree.map, Tree.maps_eq, Tree.same_bag, multi_map_left_iff] at hs
    obtain ⟨zs, hz, hp⟩ := hs
    obtain ⟨ws', hws', hf⟩ := forall2_perm hp.symm (mapM_forall2 htls)
    obtain ⟨ps', hps', hr⟩ := mapM_back (R := fun a c => Tree.Same (a.map β) c ∧ Undoes lookup β a.leaves)
      (S := fun (e e' : k.den0 T × v.den0 T) => Ty.Same k e.1 e'.1 ∧ Ty.Same v e.2 e'.2)
      (d := pairOf (dec lookup k) (dec lookup v))
      (fun p w a c ha hc' h => by
        obtain ⟨pa, pb⟩ := p
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ha
        obtain ⟨ta, hta, tb, htb, rfl⟩ := ha
        obtain ⟨⟨la, lb⟩, hp, rfl⟩ := Option.map_eq_some_iff.1 hc'
        obtain ⟨wa, wb, rfl, hla, hlb⟩ := pairOf_eq_some hp
        obtain ⟨h1, h2⟩ := h
        simp only [Tree.map, Tree.maps, Tree.same_seq, Forall2] at h1
        have hl : Undoes lookup β ta.leaves ∧ Undoes lookup β tb.leaves :=
          ⟨h2.mono fun _ hk => by simp [Tree.leaves, Tree.leavess, hk],
            h2.mono fun _ hk => by simp [Tree.leaves, Tree.leavess, hk]⟩
        obtain ⟨a', ha', hsa⟩ := tree_dec k hc.1 pa wa ta la hta hla h1.1 hl.1
        obtain ⟨b', hb', hsb⟩ := tree_dec v hc.2 pb wb tb lb htb hlb h1.2.1 hl.2
        exact ⟨(a', b'), by simp [pairOf, ha', hb'], hsa, hsb⟩) htes (mapM_of_forall2 hf)
      (forall2_and_mem hz fun a ha => hu.mono fun _ hk => Tree.mem_leavess ha hk)
    obtain ⟨ps, hps, hpp⟩ := mapM_perm hws' hps'
    have hu' : KeysUnique (Ty.semWith Dsl.base T k).2 ps :=
      keysUnique_perm hpp (keysUnique_forall2 (fun _ _ _ _ ha hb => Ty.rel0_deq k hc.1 ha.1 hb.1) hr x.2)
    refine ⟨⟨ps, hu'⟩, ?_, Ty.relWith_table.2 ⟨ps', hr, hpp⟩⟩
    rw [dec_table, hps]
    simp [hu']
  | .fn .., _, _, _, _, _, hx, _, _, _ | .param _, _, _, _, _, _, hx, _, _, _ | .dsl .., _, _, _, _, _, hx, _, _, _ => by
    simp [valTree] at hx
termination_by t => t.size T

end

section
variable {β : Key → Name}

/-- What `decsBy` reads has trees matching the wire values' trees, given it value by value. -/
theorem decsBy_trees : {ts : List Ty} →
    {f : (t : Ty) → t ∈ ts → t.den0 T → Option (Tree Key)} → {g : (t : Ty) → t ∈ ts → Wire → Option (Tree Name)} →
    {d : (t : Ty) → t ∈ ts → Wire → Option (t.den0 T)} →
    (∀ t m w y, d t m w = some y → ∃ te tl, f t m y = some te ∧ g t m w = some tl ∧ Tree.Same (te.map β) tl) →
    (ws : List Wire) → (y : (Ty.semsWith Dsl.base T ts).1) → decsBy ts ws d = some y →
    ∃ tes tls, encsBy ts y f = some tes ∧ wireTreesBy ts ws g = some tls ∧
      Forall2 (fun a c => Tree.Same (a.map β) c) tes tls
  | [], _, _, _, _, [], (), _ => ⟨[], [], rfl, rfl, trivial⟩
  | _ :: _, _, _, _, hd, w :: ws, _, h => by
    simp only [decsBy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨y, hy, ys, hys, he⟩ := h
    obtain rfl := Option.some.inj he
    obtain ⟨te, tl, h1, h2, h3⟩ := hd _ _ w y hy
    obtain ⟨tes, tls, h4, h5, h6⟩ := decsBy_trees (fun t m => hd t (List.mem_cons_of_mem _ m)) ws ys hys
    exact ⟨te :: tes, tl :: tls, by simp [encsBy, h1, h4], by simp [wireTreesBy, h2, h5], h3, h6⟩
  | [], _, _, _, _, _ :: _, _, h | _ :: _, _, _, _, _, [], _, h => by simp [decsBy] at h

/-- `decsBy_trees` for values read from an object by keys. -/
theorem decFieldsBy_trees (kvs : List (String × Wire)) : {ts : List Ty} →
    {f : (t : Ty) → t ∈ ts → t.den0 T → Option (Tree Key)} → {g : (t : Ty) → t ∈ ts → Wire → Option (Tree Name)} →
    {d : (t : Ty) → t ∈ ts → Wire → Option (t.den0 T)} →
    (∀ t m w y, d t m w = some y → ∃ te tl, f t m y = some te ∧ g t m w = some tl ∧ Tree.Same (te.map β) tl) →
    (keys : List String) → (y : (Ty.semsWith Dsl.base T ts).1) → decFieldsBy kvs ts keys d = some y →
    ∃ tes tls, encsBy ts y f = some tes ∧ wireFieldsBy kvs ts keys g = some tls ∧
      Forall2 (fun a c => Tree.Same (a.map β) c) tes tls
  | [], _, _, _, _, [], (), _ => ⟨[], [], rfl, rfl, trivial⟩
  | _ :: _, _, _, _, hd, key :: keys, _, h => by
    simp only [decFieldsBy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨w, hw, y, hy, ys, hys, he⟩ := h
    obtain rfl := Option.some.inj he
    obtain ⟨te, tl, h1, h2, h3⟩ := hd _ _ w y hy
    obtain ⟨tes, tls, h4, h5, h6⟩ := decFieldsBy_trees kvs (fun t m => hd t (List.mem_cons_of_mem _ m)) keys ys hys
    exact ⟨te :: tes, tl :: tls, by simp [encsBy, h1, h4], by simp [wireFieldsBy, hw, h2, h5], h3, h6⟩
  | [], _, _, _, _, _ :: _, _, h | _ :: _, _, _, _, _, [], _, h => by simp [decFieldsBy] at h

/-- What `decAlts` reads has a tree matching the wire object's tree, given it variant by variant. -/
theorem decAlts_trees (kvs : List (String × Wire)) (tag : String) : {vs : List (Alt Ty)} →
    {F : (v : Fin vs.length) → (Ty.semsWith Dsl.base T (vs.get v).tys).1 → Option (List (Tree Key))} →
    {G : (v : Fin vs.length) → List String → Option (List (Tree Name))} →
    {H : (v : Fin vs.length) → List String → Option (Ty.semsWith Dsl.base T (vs.get v).tys).1} →
    (∀ v keys z, H v keys = some z → ∃ tes tls, F v z = some tes ∧ G v keys = some tls ∧
      Forall2 (fun a c => Tree.Same (a.map β) c) tes tls) →
    (y : (Ty.semAltsWith Dsl.base T vs).1) → decAlts kvs tag vs H = some y →
    ∃ te tl, valAlts vs y F = some te ∧ wireAlts kvs tag vs G = some tl ∧ Tree.Same (te.map β) tl
  | [], _, _, _, _, _, h => by simp [decAlts] at h
  | ⟨n, fs⟩ :: vs, F, G, H, hH, y, h => by
    by_cases hn : n = tag
    · subst hn
      simp only [decAlts, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨keys, hk, h⟩ := h
      split at h
      · rename_i hc
        simp only [beq_iff_eq] at hc
        simp only [Option.bind_eq_some_iff, Option.pure_def] at h
        obtain ⟨ys, hys, he⟩ := h
        cases Option.some.inj he
        obtain ⟨tes, tls, h1, h2, h3⟩ := hH _ _ ys hys
        refine ⟨.seq (.atom (.bin n) :: tes), .seq (.atom (.bin n) :: tls), ?_, ?_, ?_⟩
        · rw [valAlts_inl, hk]
          simp only [Option.bind_eq_bind, Option.bind_some, h1, Option.pure_def]
        · rw [wireAlts, ite_eq_left rfl, hk]
          simp only [Option.bind_eq_bind, Option.bind_some]
          rw [ite_eq_left hc, h2]; rfl
        · simp only [Tree.map, Tree.maps, Tree.same_seq]
          refine ⟨rfl, ?_⟩
          rw [Tree.maps_eq]; exact forall2_map_left_iff.2 h3
      · cases h
    · simp only [decAlts, hn, ↓reduceIte] at h
      obtain ⟨y', hy, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨te, tl, h1, h2, h3⟩ := decAlts_trees kvs tag (fun v => hH v.succ) y' hy
      exact ⟨te, tl, h1, by simpa [wireAlts, hn] using h2, h3⟩

end

section
variable (lookup : String → Option IdV) (β : Key → Name) (hβ : ∀ s i, lookup s = some i → β (.id i) = .id s)
include hβ

theorem dec_tree : (t : Ty) → (w : Wire) → (y : t.den0 T) → dec lookup t w = some y →
    ∃ te tl, valTree t y = some te ∧ wireTree (T := T) t w = some tl ∧ Tree.Same (te.map β) tl
  | .int, .num n, y, h => by
    rw [dec.eq_def] at h
    cases Option.some.inj (show some n = some y from h)
    exact ⟨_, _, valTree_int _, by rw [wireTree.eq_def]; rfl, rfl⟩
  | .span, .num n, y, h => by
    rw [dec.eq_def] at h
    cases Option.some.inj (show some n = some y from h)
    exact ⟨_, _, valTree_span _, by rw [wireTree.eq_def]; rfl, rfl⟩
  | .str, .str s, y, h => by
    obtain ⟨y, hy⟩ := y
    rw [dec.eq_def] at h
    have h : Str.of? s = some ⟨y, hy⟩ := h
    simp only [Str.of?] at h
    split at h
    · cases h; exact ⟨_, _, valTree_str _, by rw [wireTree.eq_def]; rfl, rfl⟩
    · cases h
  | .point u, .num n, y, h => by
    rw [dec.eq_def] at h
    cases Option.some.inj (show some n = some y from h)
    exact ⟨_, _, valTree_point u _, by rw [wireTree.eq_def]; rfl, rfl⟩
  | .id, .str s, y, h => by
    rw [dec.eq_def] at h
    have h : (Str.of? s).map IdV.named = some y := h
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    have : n.1 = s := by
      simp only [Str.of?] at hn; split at hn
      · cases hn; rfl
      · cases hn
    subst this
    exact ⟨_, _, valTree_id _, by rw [wireTree.eq_def]; rfl, rfl⟩
  | .id, .obj kvs, y, h => by
    rw [dec.eq_def] at h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 (show (freshName? kvs).bind _ = some y from h)
    cases hl : lookup s with
    | none => rw [hl] at h; cases h
    | some i =>
      rw [hl] at h
      obtain ⟨rfl, a, b, rfl⟩ := freshOf_eq h
      refine ⟨_, _, valTree_id _, by rw [wireTree.eq_def]; show (freshName? kvs).map _ = _; rw [hs]; rfl, ?_⟩
      simp only [Tree.map, hβ s _ hl]; rfl
  | .list t, .arr ws, ys, h => by
    rw [dec_list] at h
    obtain ⟨tls, tes, h1, h2, h3⟩ := mapM_two (S := fun (c : Tree Name) (d : Tree Key) => Tree.Same (d.map β) c)
      (fun w y hy => by
        obtain ⟨te, tl, h1, h2, h3⟩ := dec_tree t w y hy
        exact ⟨tl, te, h2, h1, h3⟩) _ ys h
    refine ⟨.seq tes, .seq tls, by rw [valTree, h2]; rfl, by rw [wireTree.eq_def]; simp only []; rw [h1]; rfl, ?_⟩
    simp only [Tree.map, Tree.maps_eq]
    exact Tree.same_seq.2 (forall2_map_left_iff.2 (forall2_flip h3))
  | .bag t, .arr ws, ys, h => by
    rw [dec_bag] at h
    obtain ⟨tls, tes, h1, h2, h3⟩ := mapM_two (S := fun (c : Tree Name) (d : Tree Key) => Tree.Same (d.map β) c)
      (fun w y hy => by
        obtain ⟨te, tl, h1, h2, h3⟩ := dec_tree t w y hy
        exact ⟨tl, te, h2, h1, h3⟩) _ ys h
    refine ⟨.bag tes, .bag tls, by rw [valTree, h2]; rfl, by rw [wireTree.eq_def]; simp only []; rw [h1]; rfl, ?_⟩
    simp only [Tree.map, Tree.maps_eq]
    exact Tree.same_bag.2 (Multi.of_forall2 (forall2_map_left_iff.2 (forall2_flip h3)))
  | .tuple ts, .arr ws, y, h => by
    rw [dec_tuple] at h
    obtain ⟨tes, tls, h1, h2, h3⟩ := decsBy_trees (β := β) (f := fun t _ z => valTree t z) (g := fun t _ w => wireTree t w)
      (fun t m w y hy => dec_tree t w y hy) ws y h
    refine ⟨.seq tes, .seq tls, by rw [valTree_tuple, show valTrees ts y = some tes from h1]; rfl,
      by rw [wireTree_tuple, show wireTrees (T := T) ts ws = some tls from h2]; rfl, ?_⟩
    simp only [Tree.map, Tree.maps_eq]
    exact Tree.same_seq.2 (forall2_map_left_iff.2 h3)
  | .bool, .bool b, y, h => by
    rw [dec.eq_def] at h
    cases Option.some.inj (show some b = some y from h)
    exact ⟨_, _, valTree_bool _, by rw [wireTree.eq_def]; rfl, rfl⟩
  | .adt i a, w, y, h => by
    by_cases hi : i = PreludeTy.nil.index
    · subst hi
      rw [dec_nil, Option.map_eq_some_iff] at h
      obtain ⟨z, hz, rfl⟩ := h
      have hw := encNil_null (encNil_decNil _ w z hz)
      subst hw
      refine ⟨.atom (.atom "nil"), .atom (.atom "nil"), ?_, ?_, rfl⟩
      · rw [valTree_nil, Adt.toAlts_ofAlts, encNil_decNil _ _ z hz]; rfl
      · rw [wireTree_nil, hz]; rfl
    rw [dec_adt lookup hi] at h
    split at h
    case isFalse => cases h
    case isTrue hnd =>
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    cases hv : variantOf? w with
    | none => simp [hv] at hz
    | some p =>
      obtain ⟨tag, kvs⟩ := p
      simp only [hv, Option.bind_some] at hz
      obtain ⟨te, tl, h1, h2, h3⟩ := decAlts_trees (β := β) kvs tag
        (F := fun _ y => valTrees _ y) (G := fun v keys => wireFields (T := T) kvs _ keys)
        (fun v keys z hz => decFieldsBy_trees kvs (f := fun t _ z => valTree t z) (g := fun t _ w => wireTree t w)
          (fun t m w y hy => dec_tree t w y hy) keys z hz) z hz
      refine ⟨te, tl, ?_, ?_, h3⟩
      · rw [valTree_adt hi, ite_eq_left hnd, Adt.toAlts_ofAlts]; exact h1
      · rw [wireTree_adt hi, ite_eq_left hnd, hv, Option.bind_some]; exact h2
  | .table k v, .arr ws, y, h => by
    rw [dec_table, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ps, hps, h⟩ := h
    split at h
    · cases h
      obtain ⟨tls, tes, h1, h2, h3⟩ := mapM_two (S := fun (c : Tree Name) (d : Tree Key) => Tree.Same (d.map β) c)
        (g := fun w => (pairOf (wireTree (T := T) k) (wireTree (T := T) v) w).map fun (a, b) => Tree.seq [a, b])
        (k := fun (e : k.den0 T × v.den0 T) => do pure (Tree.seq [← valTree k e.1, ← valTree v e.2]))
        (fun w p hp => by
          obtain ⟨wa, wb, rfl, ha, hb⟩ := pairOf_eq_some hp
          obtain ⟨ta, la, ha1, ha2, ha3⟩ := dec_tree k wa _ ha
          obtain ⟨tb, lb, hb1, hb2, hb3⟩ := dec_tree v wb _ hb
          refine ⟨.seq [la, lb], .seq [ta, tb], by simp [pairOf, ha2, hb2], by simp [ha1, hb1], ?_⟩
          simp only [Tree.map, Tree.maps_eq]
          exact Tree.same_seq.2 ⟨ha3, hb3, trivial⟩) ws ps hps
      refine ⟨.bag tes, .bag tls, ?_, by rw [wireTree.eq_def]; simp only []; erw [h1]; rfl, ?_⟩
      · refine (valTree_table _).trans ?_
        erw [h2]; rfl
      · simp only [Tree.map, Tree.maps_eq]
        exact Tree.same_bag.2 (Multi.of_forall2 (forall2_map_left_iff.2 (forall2_flip h3)))
    · cases h
  | .span, .null, _, h | .span, .bool _, _, h | .span, .str _, _, h | .span, .arr _, _, h | .span, .obj _, _, h
  | .int, .null, _, h | .int, .bool _, _, h | .int, .str _, _, h | .int, .arr _, _, h | .int, .obj _, _, h
  | .str, .null, _, h | .str, .bool _, _, h | .str, .num _, _, h | .str, .arr _, _, h | .str, .obj _, _, h
  | .point _, .null, _, h | .point _, .bool _, _, h | .point _, .str _, _, h | .point _, .arr _, _, h
  | .point _, .obj _, _, h
  | .id, .null, _, h | .id, .bool _, _, h | .id, .num _, _, h | .id, .arr _, _, h
  | .list _, .null, _, h | .list _, .bool _, _, h | .list _, .num _, _, h | .list _, .str _, _, h
  | .list _, .obj _, _, h | .bag _, .null, _, h | .bag _, .bool _, _, h | .bag _, .num _, _, h
  | .bag _, .str _, _, h | .bag _, .obj _, _, h | .tuple _, .null, _, h | .tuple _, .bool _, _, h
  | .tuple _, .num _, _, h | .tuple _, .str _, _, h | .tuple _, .obj _, _, h
  | .table _ _, .null, _, h | .table _ _, .bool _, _, h | .table _ _, .num _, _, h | .table _ _, .str _, _, h
  | .table _ _, .obj _, _, h | .bool, .null, _, h | .bool, .num _, _, h | .bool, .str _, _, h | .bool, .arr _, _, h
  | .bool, .obj _, _, h | .fn .., _, _, h | .param _, _, _, h | .dsl .., _, _, h => by
    rw [dec.eq_def] at h; cases h
termination_by t => t.size T

end

end Trees

end Tazuna.Trace
