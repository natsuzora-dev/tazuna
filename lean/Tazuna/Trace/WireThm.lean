import Tazuna.Trace.Wire
import Tazuna.Wire.Thm
import Tazuna.Semantics.Lists

namespace Tazuna.Trace

open Tazuna.Ir

variable {T : TypeTable}

theorem mapM_rel {α β γ : Type} {f : α → Option β} {g : β → Option α} {e : α → γ}
    (h : ∀ x w, f x = some w → ∃ y, g w = some y ∧ e y = e x) :
    ∀ (xs : List α) (ws : List β), xs.mapM f = some ws → ∃ ys, ws.mapM g = some ys ∧ ys.map e = xs.map e
  | [], ws, hx => by simp at hx; subst hx; exact ⟨[], rfl, rfl⟩
  | x :: xs, ws, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨w, hw, ws', hws', rfl⟩ := hx
    obtain ⟨y, hy, he⟩ := h x w hw
    obtain ⟨ys, hys, hes⟩ := mapM_rel h xs ws' hws'
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys], by simp [he, hes]⟩

theorem lookup_zip : (keys : List String) → (ws : List Wire) → keys.Nodup →
    ∀ k w, (k, w) ∈ keys.zip ws → (keys.zip ws).lookup k = some w
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | key :: keys, w0 :: ws, hnd, k, w, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    simp only [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.lookup_cons]
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · have hk' : k ≠ key := fun e => hnd.1 (e ▸ (List.of_mem_zip h).1)
      have hk : (k == key) = false := by simp [hk']
      simp only [hk]; exact lookup_zip keys ws hnd.2 k w h

theorem keys_lookup {a : Alt Ty} {keys : List String} (h : a.keys? = some keys) (ws : List Wire)
    (hlen : keys.length = ws.length) :
    ∀ k w, (k, w) ∈ keys.zip ws → (sortKeys (keys.zip ws)).lookup k = some w := by
  intro k w hm
  obtain ⟨-, -, hnd⟩ := Alt.keys?_eq.1 h
  rw [lookup_sortKeys (by rw [List.map_fst_zip (Nat.le_of_eq hlen)]; exact hnd)]
  exact lookup_zip _ ws hnd k w hm

-- `encNil` has overlapping patterns, so each case unfolds it by definition.
theorem decNil_encNil (vs : List (Alt Ty)) (x : (Ty.semAltsWith Dsl.base T vs).1) (w : Wire)
    (h : encNil vs x = some w) : decNil vs w = some x := by
  match vs, x with
  | [], x => exact nomatch x
  | ⟨_, []⟩ :: _, .inl () => have h : some Wire.null = some w := h; cases h; rfl
  | ⟨_, _ :: _⟩ :: _, .inl _ => have h : none = some w := h; cases h
  | ⟨_, fs⟩ :: _, .inr _ => cases fs <;> (have h : none = some w := h; cases h)

section Tuple

theorem encsBy_length : {ts : List Ty} → {f : (t : Ty) → t ∈ ts → t.den0 T → Option Wire} →
    (x : (Ty.semsWith Dsl.base T ts).1) → (ws : List Wire) → encsBy ts x f = some ws → ws.length = ts.length
  | [], _, (), ws, h => by simp only [encsBy, Option.some.injEq] at h; subst h; rfl
  | _ :: _, _, (_, ys), ws, h => by
    simp only [encsBy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, -, ws', hws', rfl⟩ := h
    simp only [List.length_cons, encsBy_length ys ws' hws']

/-- Reading back what `encsBy` wrote gives a tuple with the same images under `e`, given it value by value. -/
theorem decsBy_encsBy {β : Type} : {ts : List Ty} → {f : (t : Ty) → t ∈ ts → t.den0 T → Option Wire} →
    {g : (t : Ty) → t ∈ ts → Wire → Option (t.den0 T)} → {e : (t : Ty) → t ∈ ts → t.den0 T → β} →
    (∀ t m x w, f t m x = some w → ∃ y, g t m w = some y ∧ e t m y = e t m x) →
    (x : (Ty.semsWith Dsl.base T ts).1) → (ws : List Wire) → encsBy ts x f = some ws →
    ∃ y, decsBy ts ws g = some y ∧ Dens.mapMem ts y e = Dens.mapMem ts x e
  | [], _, _, _, _, (), ws, h => by simp only [encsBy, Option.some.injEq] at h; subst h; exact ⟨(), rfl, rfl⟩
  | _ :: _, _, _, _, hfg, (x, xs), ws, h => by
    simp only [encsBy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, hw, ws', hws', rfl⟩ := h
    obtain ⟨y, hy, e1⟩ := hfg _ List.mem_cons_self x w hw
    obtain ⟨ys, hys, es⟩ := decsBy_encsBy (fun t' m => hfg t' (List.mem_cons_of_mem _ m)) xs ws' hws'
    exact ⟨(y, ys), by simp [decsBy, hy, hys], by simp [Dens.mapMem_cons, e1, es]⟩

/-- `decsBy_encsBy` for values read from an object by keys. -/
theorem decFieldsBy_encsBy {β : Type} : {ts : List Ty} → {f : (t : Ty) → t ∈ ts → t.den0 T → Option Wire} →
    {g : (t : Ty) → t ∈ ts → Wire → Option (t.den0 T)} → {e : (t : Ty) → t ∈ ts → t.den0 T → β} →
    (∀ t m x w, f t m x = some w → ∃ y, g t m w = some y ∧ e t m y = e t m x) →
    (x : (Ty.semsWith Dsl.base T ts).1) → (ws : List Wire) → encsBy ts x f = some ws →
    ∀ (keys : List String) (kvs : List (String × Wire)), keys.length = ws.length →
    (∀ k w, (k, w) ∈ keys.zip ws → kvs.lookup k = some w) →
    ∃ y, decFieldsBy kvs ts keys g = some y ∧ Dens.mapMem ts y e = Dens.mapMem ts x e
  | [], _, _, _, _, (), ws, h, keys, kvs, hlen, _ => by
    simp only [encsBy, Option.some.injEq] at h; subst h
    cases keys with
    | nil => exact ⟨(), rfl, rfl⟩
    | cons _ _ => simp at hlen
  | _ :: _, _, _, _, hfg, (x, xs), ws, h, keys, kvs, hlen, hkv => by
    simp only [encsBy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, hw, ws', hws', rfl⟩ := h
    cases keys with
    | nil => simp at hlen
    | cons key keys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hhead := hkv key w (by simp)
      have hrest : ∀ k w, (k, w) ∈ keys.zip ws' → kvs.lookup k = some w := fun k w hm =>
        hkv k w (by simp [hm])
      obtain ⟨y, hy, e1⟩ := hfg _ List.mem_cons_self x w hw
      obtain ⟨ys, hys, es⟩ :=
        decFieldsBy_encsBy (fun t' m => hfg t' (List.mem_cons_of_mem _ m)) xs ws' hws' keys kvs hlen hrest
      exact ⟨(y, ys), by simp [decFieldsBy, hhead, hy, hys], by simp [Dens.mapMem_cons, e1, es]⟩

theorem encsBy_canonical : {ts : List Ty} → {f : (t : Ty) → t ∈ ts → t.den0 T → Option Wire} →
    (∀ t m x w, f t m x = some w → w.Canonical) →
    (x : (Ty.semsWith Dsl.base T ts).1) → (ws : List Wire) → encsBy ts x f = some ws → ∀ w ∈ ws, w.Canonical
  | [], _, _, (), ws, h => by simp only [encsBy, Option.some.injEq] at h; subst h; simp
  | _ :: _, _, hf, (x, xs), ws, h => by
    simp only [encsBy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, hw, ws', hws', rfl⟩ := h
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hf _ _ x v hw
    · exact encsBy_canonical (fun t' m => hf t' (List.mem_cons_of_mem _ m)) xs ws' hws' v hv

end Tuple

/-- `decAlts` finds the variant a value of variants is of, by its name, and reads its fields as `G` does. -/
theorem decAlts_view (kvs : List (String × Wire)) : {vs : List (Alt Ty)} → (vs.map (·.name)).Nodup →
    (x : (Ty.semAltsWith Dsl.base T vs).1) →
    {G : (v : Fin vs.length) → List String → Option (Ty.semsWith Dsl.base T (vs.get v).tys).1} → {keys : List String} →
    (vs.get (Alts.view x).1).keys? = some keys → kvs.length = keys.length →
    {z : (Ty.semsWith Dsl.base T (vs.get (Alts.view x).1).tys).1} → G (Alts.view x).1 keys = some z →
    ∃ y, decAlts kvs (vs.get (Alts.view x).1).name vs G = some y ∧ Alts.view y = ⟨(Alts.view x).1, z⟩
  | [], _, x, _, _, _, _, _, _ => nomatch x
  | ⟨n, fs⟩ :: _, _, .inl _, G, keys, hk, hlen, z, hz => by
    have hk' : Alt.keys? ⟨n, fs⟩ = some keys := hk
    have hz' : G ⟨0, by simp⟩ keys = some z := hz
    refine ⟨.inl (Fields.ofDens z), ?_, rfl⟩
    show decAlts kvs n (⟨n, fs⟩ :: _) G = some (.inl (Fields.ofDens z))
    rw [decAlts, ite_eq_left rfl, hk']
    simp only [Option.bind_eq_bind, Option.bind_some, hlen, beq_self_eq_true, ↓reduceIte, hz', Option.pure_def]
    rfl
  | ⟨n, fs⟩ :: vs, hnd, .inr y, G, keys, hk, hlen, z, hz => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨y', hy', hv⟩ := decAlts_view kvs hnd.2 y (G := fun v => G v.succ) hk hlen hz
    have hmem : (vs.get (Alts.view y).1).name ∈ vs.map (·.name) := List.mem_map_of_mem (List.get_mem _ _)
    have hne : n ≠ ((⟨n, fs⟩ :: vs).get (Alts.view y).1.succ).name := by
      intro e; apply hnd.1; show n ∈ _; rw [e]; exact hmem
    refine ⟨.inr y', ?_, ?_⟩
    · simp only [Alts.view, decAlts, hne, ↓reduceIte]
      exact (congrArg (Option.map Sum.inr) hy' :)
    · simp only [Alts.view]
      rw [hv]

section ErlCongr
variable {t : Ty}

attribute [local instance] lexOrd

/- `Ty.erl` unfolds only on values typed by its own carrier, so these take the images under the carrier's
list or tuple type. -/
theorem erl_list_congr {xs ys : (Ty.list t).den0 T}
    (h : (show List (t.den0 T) from xs).map (Ty.erl t) = (show List (t.den0 T) from ys).map (Ty.erl t)) :
    Ty.erl (.list t) xs = Ty.erl (.list t) ys := by
  simp only [Ty.erl]; exact congrArg _ h

theorem erl_bag_congr {xs ys : (Ty.bag t).den0 T}
    (h : ErlangTerm.sort ((show List (t.den0 T) from xs).map (Ty.erl t)) =
      ErlangTerm.sort ((show List (t.den0 T) from ys).map (Ty.erl t))) :
    Ty.erl (.bag t) xs = Ty.erl (.bag t) ys := by
  simp only [Ty.erl]; exact congrArg _ h

theorem erl_tuple_congr {ts : List Ty} {x y : (Ty.tuple ts).den0 T}
    (h : (Dens.mapMem ts x fun t _ z => Ty.erl t z) = Dens.mapMem ts y fun t _ z => Ty.erl t z) :
    Ty.erl (.tuple ts) x = Ty.erl (.tuple ts) y := by
  simp only [Ty.erl]; exact congrArg _ h

theorem erl_table_congr {k v : Ty} {x y : (Ty.table k v).den0 T}
    (h : ErlangTerm.sort (x.1.map fun e => (Ty.erl k e.1, Ty.erl v e.2)) =
      ErlangTerm.sort (y.1.map fun e => (Ty.erl k e.1, Ty.erl v e.2))) :
    Ty.erl (.table k v) x = Ty.erl (.table k v) y := by
  simp only [Ty.erl]; rw [h]

end ErlCongr

section
variable (name : IdV → Option String) (lookup : String → Option IdV)
  (hid : ∀ a b s, name (.fresh a b) = some s → lookup s = some (.fresh a b))
include hid

attribute [local instance] lexOrd

theorem dec_enc : (t : Ty) → t.ordered T = true → (x : t.den0 T) → (w : Wire) → enc name t x = some w →
    ∃ y : t.den0 T, dec lookup t w = some y ∧ Ty.erl t y = Ty.erl t x
  | .int, _, x, w, h | .span, _, x, w, h | .point _, _, x, w, h => by
    simp only [enc, Option.some.injEq] at h; subst h; exact ⟨x, by rw [dec.eq_def], rfl⟩
  | .bool, _, x, w, h => by simp only [enc, Option.some.injEq] at h; subst h; exact ⟨x, by rw [dec.eq_def], rfl⟩
  | .str, _, x, w, h => by
    simp only [enc, Option.some.injEq] at h; subst h; exact ⟨x, by rw [dec.eq_def]; exact Str.of?_val x, rfl⟩
  | .list t, ho, xs, w, h => by
    rw [Ty.ordered] at ho
    simp only [enc, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨ys, hys, he⟩ := mapM_rel (dec_enc t ho) xs ws hws
    exact ⟨ys, by rw [dec_list]; exact hys, erl_list_congr he⟩
  | .bag t, ho, xs, w, h => by
    rw [Ty.ordered] at ho
    simp only [enc, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨ys, hys, he⟩ := mapM_rel (dec_enc t ho) _ ws hws
    refine ⟨ys, by rw [dec_bag]; exact hys, erl_bag_congr ?_⟩
    rw [he, ErlangTerm.sort_eq_iff]
    exact (List.mergeSort_perm xs _).map _
  | .tuple ts, ho, x, w, h => by
    rw [enc_tuple, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨y, hy, he⟩ := decsBy_encsBy (g := fun t _ w => dec lookup t w) (e := fun t _ z => Ty.erl t z)
      (fun t m x w hw => dec_enc t (Ty.ordered_tuple ho t m) x w hw) x ws hws
    exact ⟨y, by rw [dec_tuple]; exact hy, erl_tuple_congr he⟩
  | .adt i args, ho, x, w, h => by
    by_cases hi : i = PreludeTy.nil.index
    · subst hi
      rw [enc_nil] at h
      refine ⟨x, ?_, rfl⟩
      rw [dec_nil, decNil_encNil _ _ w h, Option.map_some, Adt.ofAlts_toAlts]
    obtain ⟨-, hfo⟩ := Ty.ordered_adt ho
    rw [enc_adt name hi] at h
    split at h
    case isFalse => cases h
    case isTrue hnd =>
    simp only [encAlts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨keys, hk, ws, hws, rfl⟩ := h
    have hlen : keys.length = ws.length := by
      rw [(Alt.keys?_eq.1 hk).2.1, encsBy_length _ ws hws, Alt.tys, List.length_map]
    obtain ⟨z, hz, ez⟩ := decFieldsBy_encsBy (g := fun t _ w => dec lookup t w) (e := fun t _ z => Ty.erl t z)
      (fun t m x w hw => dec_enc t (hfo _ (List.get_mem _ _) t m) x w hw) _ ws hws keys _ hlen (keys_lookup hk ws hlen)
    have hlen' : (sortKeys (keys.zip ws)).length = keys.length := by simp [sortKeys, hlen]
    obtain ⟨y, hy, hv⟩ := decAlts_view (sortKeys (keys.zip ws)) hnd (Adt.toAlts x)
      (G := fun _ ks => decFields lookup (sortKeys (keys.zip ws)) _ ks) hk hlen' hz
    refine ⟨Adt.ofAlts y, ?_, ?_⟩
    · rw [dec_adt lookup hi]
      simp only [hnd, ↓reduceIte, variantOf?, Option.bind_some]
      exact congrArg (Option.map Adt.ofAlts) hy
    · simp only [Ty.erl]
      rw [Adt.toAlts_ofAlts, hv]
      exact congrArg _ ez
  | .table k v, ho, x, w, h => by
    rw [Ty.ordered] at ho
    simp only [Bool.and_eq_true] at ho
    rw [enc, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    let P : k.den0 T × v.den0 T → ErlangTerm × ErlangTerm := fun e => (Ty.erl k e.1, Ty.erl v e.2)
    obtain ⟨ps, hps, he⟩ := mapM_rel (e := P) (g := pairOf (dec lookup k) (dec lookup v)) (by
      intro ⟨a, b⟩ w hw
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hw
      obtain ⟨wa, ha, wb, hb, rfl⟩ := hw
      obtain ⟨a', ha', ea⟩ := dec_enc k ho.1 a wa ha
      obtain ⟨b', hb', eb⟩ := dec_enc v ho.2 b wb hb
      exact ⟨(a', b'), by simp [pairOf, ha', hb'], by simp [P, ea, eb]⟩) _ ws hws
    have hperm : (ps.map P).Perm (x.1.map P) := he ▸ (List.mergeSort_perm x.1 _).map P
    have hu : KeysUnique (Ty.semWith Dsl.base T k).2 ps := by
      rw [keysUnique_iff (Ty.erl_iff k ho.1)]
      have hx := (keysUnique_iff (Ty.erl_iff k ho.1) x.1).1 x.2
      have e2 : (ps.map fun e => Ty.erl k e.1) = (ps.map P).map (·.1) := by simp [P]
      have e3 : (x.1.map fun e => Ty.erl k e.1) = (x.1.map P).map (·.1) := by simp [P]
      rw [e2]; rw [e3] at hx
      exact hx.perm (hperm.map _).symm
    refine ⟨⟨ps, hu⟩, ?_, ?_⟩
    · rw [dec_table, hps]
      simp [hu]
    · exact erl_table_congr ((ErlangTerm.sort_eq_iff _ _).2 hperm)
  | .id, _, .fresh a b, w, h => by
    simp only [enc, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    refine ⟨_, ?_, rfl⟩
    rw [dec.eq_def]
    show freshOf (lookup s) = _
    rw [hid a b s hs]; rfl
  | .id, _, .named s, w, h => by
    simp only [enc, Option.some.injEq] at h; subst h
    refine ⟨_, ?_, rfl⟩
    rw [dec.eq_def]
    show (Str.of? s.1).map IdV.named = _
    rw [Str.of?_val]; rfl
  | .fn .., _, _, _, h | .param _, _, _, _, h | .dsl .., _, _, _, h => by simp [enc] at h
termination_by t => t.size T

end

theorem idsOf_id (n : Ty.den0 T .id) : idsOf .id n = [n] := by rw [idsOf]; rfl

section
variable (name : IdV → Option String)

theorem encsBy_isSome : {ts : List Ty} → {f : (t : Ty) → t ∈ ts → t.den0 T → Option Wire} →
    (∀ t m y, (∀ a b, IdV.fresh a b ∈ idsOf t y → (name (.fresh a b)).isSome) → (f t m y).isSome) →
    (x : (Ty.semsWith Dsl.base T ts).1) →
    (∀ a b, IdV.fresh a b ∈ (Dens.mapMem ts x fun t _ y => idsOf t y).flatten → (name (.fresh a b)).isSome) →
    (encsBy ts x f).isSome
  | [], _, _, (), _ => rfl
  | _ :: _, _, hf, (x, xs), h => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hf _ List.mem_cons_self x fun a b hi => h a b (List.mem_append_left _ hi))
    obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.1
      (encsBy_isSome (fun t' m => hf t' (List.mem_cons_of_mem _ m)) xs fun a b hi =>
        h a b (by rw [Dens.mapMem_cons, List.flatten_cons]; exact List.mem_append_right _ hi))
    simp [encsBy, hw, hws]

theorem enc_isSome : (t : Ty) → t.encodes T = true → (x : t.den0 T) →
    (∀ a b, IdV.fresh a b ∈ idsOf t x → (name (.fresh a b)).isSome) → (enc name t x).isSome
  | .int, _, _, _ | .str, _, _, _ | .point _, _, _, _ | .span, _, _, _ | .bool, _, _, _ => by simp [enc]
  | .id, _, .fresh a b, h => by simpa [enc] using h a b ((idsOf_id (IdV.fresh a b)).symm ▸ List.mem_singleton_self _)
  | .id, _, .named _, _ => by simp [enc]
  | .list t, he, xs, h => by
    rw [Ty.encodes] at he
    simp only [enc, Option.isSome_map]
    exact (mapM_isSome_iff _ xs).2 fun x hx => enc_isSome t he x fun a b hi =>
      h a b (by rw [idsOf]; exact List.mem_flatMap.2 ⟨x, hx, hi⟩)
  | .bag t, he, xs, h => by
    rw [Ty.encodes] at he
    simp only [enc, Option.isSome_map]
    exact (mapM_isSome_iff _ _).2 fun x hx => enc_isSome t he x fun a b hi =>
      h a b (by rw [idsOf]; exact List.mem_flatMap.2 ⟨x, hx, hi⟩)
  | .tuple ts, he, x, h => by
    rw [enc_tuple, Option.isSome_map]
    have he' := List.all_eq_true.1 (Ty.encodes_tuple ▸ he)
    exact encsBy_isSome name (fun t m y hy => enc_isSome t (he' t m) y hy) x fun a b hi => h a b (by rw [idsOf]; exact hi)
  | .adt i args, he, x, h => by
    by_cases hi : i = PreludeTy.nil.index
    · subst hi
      rw [enc_nil]
      match x with
      | .inl () => rfl
    rw [Ty.encodes_adt hi] at he
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
    rw [enc_adt name hi, ite_eq_left he.1]
    obtain ⟨hk, hts⟩ := he.2 _ (List.get_mem _ (Alts.view (Adt.toAlts x)).1)
    obtain ⟨keys, hkeys⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.1 (encsBy_isSome name
      (fun t m y hy => enc_isSome t (hts t m) y hy) _ fun a b hab => h a b (by rw [idsOf]; exact hab))
    simp only [encAlts, Option.bind_eq_bind, hkeys, Option.bind_some, hws, Option.pure_def, Option.isSome_some]
  | .table k v, he, x, h => by
    rw [Ty.encodes] at he
    simp only [Bool.and_eq_true] at he
    simp only [enc, Option.isSome_map]
    refine (mapM_isSome_iff _ _).2 fun e he' => ?_
    have hk := enc_isSome k he.1 e.1 fun a b hi =>
      h a b (by rw [idsOf]; exact List.mem_flatMap.2 ⟨e, he', List.mem_append_left _ hi⟩)
    have hv := enc_isSome v he.2 e.2 fun a b hi =>
      h a b (by rw [idsOf]; exact List.mem_flatMap.2 ⟨e, he', List.mem_append_right _ hi⟩)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hv
    simp [ha, hb]
  | .fn .., he, _, _ | .param _, he, _, _ | .dsl .., he, _, _ => by simp [Ty.encodes] at he
termination_by t => t.size T

end

section
variable (name : IdV → Option String)

theorem mapM_canonical {α : Type} {f : α → Option Wire} (h : ∀ x w, f x = some w → w.Canonical) :
    ∀ (xs : List α) (ws : List Wire), xs.mapM f = some ws → ∀ w ∈ ws, w.Canonical
  | [], ws, hx => by simp at hx; subst hx; simp
  | x :: xs, ws, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨w, hw, ws', hws', rfl⟩ := hx
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h x v hw
    · exact mapM_canonical h xs ws' hws' v hv

theorem enc_canonical : (t : Ty) → (x : t.den0 T) → (w : Wire) → enc name t x = some w → w.Canonical
  | .int, _, w, h | .span, _, w, h | .bool, _, w, h | .str, _, w, h | .point _, _, w, h => by
    simp only [enc, Option.some.injEq] at h; subst h; trivial
  | .list t, xs, w, h | .bag t, xs, w, h => by
    simp only [enc, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    exact (canonicalAll_iff ws).2 (mapM_canonical (enc_canonical t) _ ws hws)
  | .tuple ts, x, w, h => by
    rw [enc_tuple, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    exact (canonicalAll_iff ws).2 (encsBy_canonical (fun t _ y w hw => enc_canonical t y w hw) x ws hws)
  | .adt i _, x, w, h => by
    by_cases hi : i = PreludeTy.nil.index
    · subst hi
      rw [enc_nil] at h
      match x, h with
      | .inl (), h => have h : some Wire.null = some w := h; cases h; trivial
    rw [enc_adt name hi] at h
    split at h
    · simp only [encAlts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨keys, hk, ws, hws, rfl⟩ := h
      obtain ⟨-, hlen, hnd⟩ := Alt.keys?_eq.1 hk
      have hlen' : keys.length = ws.length := by rw [hlen, encsBy_length _ ws hws, Alt.tys, List.length_map]
      have hp := List.mergeSort_perm (keys.zip ws) fun a b => decide (a.1 ≤ b.1)
      refine ⟨List.pairwise_singleton _ _, ⟨sortKeys_ascend ?_, (canonicalKvs_iff _).2 fun kv hkv => ?_⟩, trivial⟩
      · rw [List.map_fst_zip (Nat.le_of_eq hlen')]; exact hnd
      · exact encsBy_canonical (fun t _ y w hw => enc_canonical t y w hw) _ ws hws kv.2
          (List.of_mem_zip (hp.mem_iff.1 hkv)).2
    · cases h
  | .table k v, x, w, h => by
    rw [enc, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    refine (canonicalAll_iff ws).2 (mapM_canonical ?_ _ ws hws)
    intro ⟨a, b⟩ w hw
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hw
    obtain ⟨wa, ha, wb, hb, rfl⟩ := hw
    exact ⟨enc_canonical k a wa ha, enc_canonical v b wb hb, trivial⟩
  | .id, .fresh a b, w, h => by
    simp only [enc, Option.map_eq_some_iff] at h
    obtain ⟨s, -, rfl⟩ := h
    exact ⟨List.pairwise_singleton _ _, trivial, trivial⟩
  | .id, .named s, w, h => by simp only [enc, Option.some.injEq] at h; subst h; trivial
  | .fn .., _, _, h | .param _, _, _, h | .dsl .., _, _, h => by simp [enc] at h
termination_by t => t.size T

theorem dec_parse_print_enc (lookup : String → Option IdV)
    (hid : ∀ a b s, name (.fresh a b) = some s → lookup s = some (.fresh a b)) {t : Ty} (ho : t.ordered T = true)
    {x : t.den0 T} {w : Wire} (h : enc name t x = some w) :
    Wire.parse w.print = .ok w ∧ ∃ y : t.den0 T, dec lookup t w = some y ∧ Ty.erl t y = Ty.erl t x :=
  ⟨Wire.parse_print w (enc_canonical name t x w h), dec_enc name lookup hid t ho x w h⟩

end

end Tazuna.Trace
