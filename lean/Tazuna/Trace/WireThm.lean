import Tazuna.Trace.Wire
import Tazuna.Wire.Thm
import Tazuna.Semantics.Lists

namespace Tazuna.Trace

open Tazuna.Ir

-- One mutual block proves the theorems together, so each sees the binding hypothesis only one of them uses.
set_option linter.unusedSectionVars false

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

/-- A variant's object, sorted, looks its keys up as the list `encAlts` sorts. -/
theorem alt_lookup {a : Alt Ty} {keys : List String} (h : a.keys? = some keys) (tag : String) (ws : List Wire)
    (hlen : keys.length = ws.length) (k : String) :
    (sortKeys (("tag", Wire.str tag) :: keys.zip ws)).lookup k = List.lookup k (("tag", Wire.str tag) :: keys.zip ws) := by
  obtain ⟨-, -, hnd, htag⟩ := Alt.keys?_eq.1 h
  apply lookup_sortKeys
  simp only [List.map_cons, List.map_fst_zip (Nat.le_of_eq hlen), List.nodup_cons]
  exact ⟨htag, hnd⟩

theorem keys_lookup {a : Alt Ty} {keys : List String} (h : a.keys? = some keys) (tag : String) (ws : List Wire)
    (hlen : keys.length = ws.length) :
    ∀ k w, (k, w) ∈ keys.zip ws → (sortKeys (("tag", Wire.str tag) :: keys.zip ws)).lookup k = some w := by
  intro k w hm
  rw [alt_lookup h tag ws hlen]
  obtain ⟨-, -, hnd, htag⟩ := Alt.keys?_eq.1 h
  have hk' : k ≠ "tag" := fun e => htag (e ▸ (List.of_mem_zip hm).1)
  have hk : (k == "tag") = false := by simp [hk']
  simp only [List.lookup_cons, hk]; exact lookup_zip _ ws hnd k w hm

theorem alt_lookup_tag {a : Alt Ty} {keys : List String} (h : a.keys? = some keys) (tag : String) (ws : List Wire)
    (hlen : keys.length = ws.length) :
    (sortKeys (("tag", Wire.str tag) :: keys.zip ws)).lookup "tag" = some (.str tag) := by
  rw [alt_lookup h tag ws hlen]; simp

-- `encNil` has overlapping patterns, so each case unfolds it by definition.
theorem decNil_encNil (vs : List (Alt Ty)) (x : (Ty.semAltsWith Dsl.base vs).1) (w : Wire)
    (h : encNil vs x = some w) : decNil vs w = some x := by
  match vs, x with
  | [], x => exact nomatch x
  | ⟨_, []⟩ :: _, .inl () => have h : some Wire.null = some w := h; cases h; rfl
  | ⟨_, _ :: _⟩ :: _, .inl _ => have h : none = some w := h; cases h
  | ⟨_, fs⟩ :: _, .inr _ => cases fs <;> (have h : none = some w := h; cases h)

section
variable (name : IdV → Option String)

theorem encFields_length : (fs : List (Field Ty)) → (x : (Ty.semFieldsWith Dsl.base fs).1) → (ws : List Wire) →
    encFields name fs x = some ws → ws.length = fs.length
  | [], (), ws, h => by simp only [encFields, Option.some.injEq] at h; subst h; rfl
  | ⟨_, _⟩ :: fs, (_, ys), ws, h => by
    simp only [encFields, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, -, ws', hws', rfl⟩ := h
    simp only [List.length_cons, encFields_length fs ys ws' hws']

end

section
variable (name : IdV → Option String) (lookup : String → Option IdV)
  (hid : ∀ a b s, name (.fresh a b) = some s → lookup s = some (.fresh a b))
include hid

attribute [local instance] lexOrd

mutual
theorem dec_enc : (t : Ty) → t.ordered = true → (x : t.den0) → (w : Wire) → enc name t x = some w →
    ∃ y, dec lookup t w = some y ∧ Ty.erl t y = Ty.erl t x
  | .int, _, x, w, h | .span, _, x, w, h => by simp only [enc, Option.some.injEq] at h; subst h; exact ⟨x, rfl, rfl⟩
  | .bool, _, x, w, h => by simp only [enc, Option.some.injEq] at h; subst h; exact ⟨x, rfl, rfl⟩
  | .str, _, x, w, h => by simp only [enc, Option.some.injEq] at h; subst h; exact ⟨x, Str.of?_val x, rfl⟩
  | .list t, ho, xs, w, h => by
    simp only [enc, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨ys, hys, he⟩ := mapM_rel (dec_enc t ho) xs ws hws
    exact ⟨ys, hys, by simp only [Ty.erl]; rw [he]⟩
  | .bag t, ho, xs, w, h => by
    simp only [enc, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨ys, hys, he⟩ := mapM_rel (dec_enc t ho) _ ws hws
    refine ⟨ys, hys, ?_⟩
    simp only [Ty.erl]
    rw [he, ErlangTerm.list.injEq, ErlangTerm.sort_eq_iff]
    exact (List.mergeSort_perm xs _).map _
  | .tuple ts, ho, x, w, h => by
    simp only [enc, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨y, hy, he⟩ := decs_encs ts ho x ws hws
    exact ⟨y, hy, by simp only [Ty.erl]; rw [he]⟩
  | .adt i _ vs, ho, x, w, h => by
    by_cases hi : i = PreludeTy.nil.index
    · subst hi; exact ⟨x, decNil_encNil vs x w h, rfl⟩
    simp only [Ty.ordered, Bool.and_eq_true] at ho
    rw [enc_adt name hi] at h
    split at h
    case isFalse => cases h
    case isTrue hnd =>
    obtain ⟨kvs, tag, rfl, htag, -, y, hdec, he⟩ := decAlts_encAlts vs hnd ho.2 x w h
    refine ⟨y, ?_, he⟩
    rw [dec_adt lookup hi]
    simp only [hnd, ↓reduceIte, htag]
    exact hdec
  | .table k v, ho, x, w, h => by
    simp only [Ty.ordered, Bool.and_eq_true] at ho
    rw [enc, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    let P : k.den0 × v.den0 → ErlangTerm × ErlangTerm := fun e => (Ty.erl k e.1, Ty.erl v e.2)
    obtain ⟨ps, hps, he⟩ := mapM_rel (e := P) (g := fun
        | .arr [a, b] => do pure (← dec lookup k a, ← dec lookup v b)
        | _ => none) (by
      intro ⟨a, b⟩ w hw
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hw
      obtain ⟨wa, ha, wb, hb, rfl⟩ := hw
      obtain ⟨a', ha', ea⟩ := dec_enc k ho.1 a wa ha
      obtain ⟨b', hb', eb⟩ := dec_enc v ho.2 b wb hb
      exact ⟨(a', b'), by simp [ha', hb'], by simp [P, ea, eb]⟩) _ ws hws
    have hperm : (ps.map P).Perm (x.1.map P) := he ▸ (List.mergeSort_perm x.1 _).map P
    have hu : KeysUnique (Ty.semWith Dsl.base k).2 ps := by
      rw [keysUnique_iff (Ty.erl_iff k ho.1)]
      have hx := (keysUnique_iff (Ty.erl_iff k ho.1) x.1).1 x.2
      have e2 : (ps.map fun e => Ty.erl k e.1) = (ps.map P).map (·.1) := by simp [P]
      have e3 : (x.1.map fun e => Ty.erl k e.1) = (x.1.map P).map (·.1) := by simp [P]
      rw [e2]; rw [e3] at hx
      exact hx.perm (hperm.map _).symm
    refine ⟨⟨ps, hu⟩, ?_, ?_⟩
    · show (do
        let pairs ← ws.mapM fun
          | .arr [a, b] => do pure (← dec lookup k a, ← dec lookup v b)
          | _ => none
        if h : KeysUnique (Ty.semWith Dsl.base k).2 pairs then some ⟨pairs, h⟩ else none) =
        (some ⟨ps, hu⟩ : Option (Ty.table k v).den0)
      rw [hps]
      simp [hu]
    · have hs : ErlangTerm.sort (ps.map P) = ErlangTerm.sort (x.1.map P) := (ErlangTerm.sort_eq_iff _ _).2 hperm
      simp only [Ty.erl]
      simp only [P] at hs
      rw [hs]
  | .point _, _, x, w, h => by simp only [enc, Option.some.injEq] at h; subst h; exact ⟨x, rfl, rfl⟩
  | .id, _, .fresh a b, w, h => by
    simp only [enc, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    refine ⟨_, ?_, rfl⟩
    show freshOf (lookup s) = _
    rw [hid a b s hs]; rfl
  | .id, _, .named s, w, h => by
    simp only [enc, Option.some.injEq] at h; subst h
    refine ⟨_, ?_, rfl⟩
    show (Str.of? s.1).map IdV.named = _
    rw [Str.of?_val]; rfl
  | .fn .., _, _, _, h => by simp [enc] at h
  | .param _, _, _, _, h => by simp [enc] at h
  | .dsl .., _, _, _, h => by simp [enc] at h
theorem decs_encs : (ts : List Ty) → Ty.ordereds ts = true → (x : (Ty.semsWith Dsl.base ts).1) → (ws : List Wire) →
    encs name ts x = some ws → ∃ y, decs lookup ts ws = some y ∧ Ty.erls ts y = Ty.erls ts x
  | [], _, (), ws, h => by simp only [encs, Option.some.injEq] at h; subst h; exact ⟨(), rfl, rfl⟩
  | t :: ts, ho, (x, xs), ws, h => by
    simp only [Ty.ordereds, Bool.and_eq_true] at ho
    simp only [encs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, hw, ws', hws', rfl⟩ := h
    obtain ⟨y, hy, e⟩ := dec_enc t ho.1 x w hw
    obtain ⟨ys, hys, es⟩ := decs_encs ts ho.2 xs ws' hws'
    exact ⟨(y, ys), by simp [decs, hy, hys], by simp [Ty.erls, e, es]⟩
theorem decAlts_encAlts : (vs : List (Alt Ty)) → (vs.map (·.name)).Nodup → Ty.orderedss vs = true →
    (x : (Ty.semAltsWith Dsl.base vs).1) → (w : Wire) → encAlts name vs x = some w →
    ∃ kvs tag, w = .obj kvs ∧ kvs.lookup "tag" = some (.str tag) ∧ tag ∈ vs.map (·.name) ∧
      ∃ y, decAlts lookup kvs tag vs = some y ∧ Ty.erlAlts vs y = Ty.erlAlts vs x
  | [], _, _, x, _, _ => nomatch x
  | ⟨n, fs⟩ :: _, _, ho, .inl x, w, h => by
    simp only [Ty.orderedss, Bool.and_eq_true] at ho
    simp only [encAlts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨keys, hk, ws, hws, rfl⟩ := h
    have hlen : keys.length = ws.length := by
      rw [(Alt.keys?_eq.1 hk).2.1, encFields_length name fs x ws hws]
    refine ⟨_, n, rfl, alt_lookup_tag hk n ws hlen, by simp, ?_⟩
    obtain ⟨y, hy, e⟩ := decFields_encFields fs ho.1 x ws hws _ _ hlen (keys_lookup hk n ws hlen)
    refine ⟨.inl y, by simp [decAlts, hk, hy, hlen], ?_⟩
    cases fs with
    | nil => rfl
    | cons => simp only [Ty.erlAlts, e]
  | ⟨n, fs⟩ :: vs, hnd, ho, .inr y, w, h => by
    simp only [Ty.orderedss, Bool.and_eq_true] at ho
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [encAlts] at h
    obtain ⟨kvs, tag, rfl, htag, hmem, y', hdec, e⟩ := decAlts_encAlts vs hnd.2 ho.2 y w h
    have hne : n ≠ tag := fun e => hnd.1 (e ▸ hmem)
    refine ⟨kvs, tag, rfl, htag, List.mem_cons_of_mem _ hmem, .inr y', ?_, ?_⟩
    · simp only [decAlts, hne, ↓reduceIte, hdec]; rfl
    · cases fs <;> simp only [Ty.erlAlts, e]
theorem decFields_encFields : (fs : List (Field Ty)) → Ty.orderedFields fs = true → (x : (Ty.semFieldsWith Dsl.base fs).1) →
    (ws : List Wire) → encFields name fs x = some ws → ∀ (keys : List String) (kvs : List (String × Wire)),
    keys.length = ws.length → (∀ k w, (k, w) ∈ keys.zip ws → kvs.lookup k = some w) →
    ∃ y, decFields lookup kvs fs keys = some y ∧ Ty.erlFields fs y = Ty.erlFields fs x
  | [], _, (), ws, h, keys, kvs, hlen, _ => by
    simp only [encFields, Option.some.injEq] at h; subst h
    cases keys with
    | nil => exact ⟨(), rfl, rfl⟩
    | cons _ _ => simp at hlen
  | ⟨_, f⟩ :: fs, ho, (x, xs), ws, h, keys, kvs, hlen, hkv => by
    simp only [Ty.orderedFields, Bool.and_eq_true] at ho
    simp only [encFields, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, hw, ws', hws', rfl⟩ := h
    cases keys with
    | nil => simp at hlen
    | cons key keys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hhead := hkv key w (by simp)
      have hrest : ∀ k w, (k, w) ∈ keys.zip ws' → kvs.lookup k = some w := fun k w hm =>
        hkv k w (by simp [hm])
      obtain ⟨y, hy, e⟩ := dec_enc f ho.1 x w hw
      obtain ⟨ys, hys, es⟩ := decFields_encFields fs ho.2 xs ws' hws' keys kvs hlen hrest
      exact ⟨(y, ys), by simp [decFields, hhead, hy, hys], by simp [Ty.erlFields, e, es]⟩
end

end

section
variable (name : IdV → Option String)

mutual
theorem enc_isSome : (t : Ty) → t.encodes = true → (x : t.den0) →
    (∀ a b, IdV.fresh a b ∈ idsOf t x → (name (.fresh a b)).isSome) → (enc name t x).isSome
  | .int, _, _, _ | .str, _, _, _ | .point _, _, _, _ | .span, _, _, _ | .bool, _, _, _ => rfl
  | .id, _, .fresh a b, h => by simpa [enc] using h a b (List.mem_singleton_self _)
  | .id, _, .named _, _ => rfl
  | .list t, he, xs, h => by
    simp only [enc, Option.isSome_map]
    exact (mapM_isSome_iff _ xs).2 fun x hx => enc_isSome t he x fun a b hi => h a b (List.mem_flatMap.2 ⟨x, hx, hi⟩)
  | .bag t, he, xs, h => by
    simp only [enc, Option.isSome_map]
    exact (mapM_isSome_iff _ _).2 fun x hx => enc_isSome t he x fun a b hi => h a b (List.mem_flatMap.2 ⟨x, hx, hi⟩)
  | .tuple ts, he, x, h => by
    simp only [enc, Option.isSome_map]
    exact encs_isSome ts he x h
  | .adt i _ vs, he, x, h => by
    by_cases hi : i = PreludeTy.nil.index
    · subst hi
      simp only [Ty.encodes, ↓reduceIte] at he
      split at he
      · match x with
        | .inl () => rfl
      · cases he
    simp only [Ty.encodes, hi, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at he
    rw [enc_adt name hi]; simp only [he.1, ↓reduceIte]
    exact encAlts_isSome vs he.2 x h
  | .table k v, he, x, h => by
    simp only [Ty.encodes, Bool.and_eq_true] at he
    simp only [enc, Option.isSome_map]
    refine (mapM_isSome_iff _ _).2 fun e he' => ?_
    have hk := enc_isSome k he.1 e.1 fun a b hi => h a b (List.mem_flatMap.2 ⟨e, he', List.mem_append_left _ hi⟩)
    have hv := enc_isSome v he.2 e.2 fun a b hi => h a b (List.mem_flatMap.2 ⟨e, he', List.mem_append_right _ hi⟩)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hv
    simp [ha, hb]
  | .fn .., he, _, _ | .param _, he, _, _ | .dsl .., he, _, _ => by simp [Ty.encodes] at he
theorem encs_isSome : (ts : List Ty) → Ty.encodess ts = true → (x : (Ty.semsWith Dsl.base ts).1) →
    (∀ a b, IdV.fresh a b ∈ idsOfs ts x → (name (.fresh a b)).isSome) → (encs name ts x).isSome
  | [], _, (), _ => rfl
  | t :: ts, he, (x, xs), h => by
    simp only [Ty.encodess, Bool.and_eq_true] at he
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1
      (enc_isSome t he.1 x fun a b hi => h a b (List.mem_append_left _ hi))
    obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.1
      (encs_isSome ts he.2 xs fun a b hi => h a b (List.mem_append_right _ hi))
    simp [encs, hw, hws]
theorem encAlts_isSome : (vs : List (Alt Ty)) → Ty.encodesAlts vs = true → (x : (Ty.semAltsWith Dsl.base vs).1) →
    (∀ a b, IdV.fresh a b ∈ idsOfAlts vs x → (name (.fresh a b)).isSome) → (encAlts name vs x).isSome
  | [], _, x, _ => nomatch x
  | ⟨n, fs⟩ :: _, he, .inl x, h => by
    simp only [Ty.encodesAlts, Bool.and_eq_true] at he
    obtain ⟨⟨hk, hfs⟩, -⟩ := he
    obtain ⟨keys, hkeys⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.1 (encFields_isSome fs hfs x h)
    simp [encAlts, hkeys, hws]
  | _ :: vs, he, .inr y, h => by
    simp only [Ty.encodesAlts, Bool.and_eq_true] at he
    exact encAlts_isSome vs he.2 y h
theorem encFields_isSome : (ts : List (Field Ty)) → Ty.encodeFields ts = true → (x : (Ty.semFieldsWith Dsl.base ts).1) →
    (∀ a b, IdV.fresh a b ∈ idsOfFields ts x → (name (.fresh a b)).isSome) → (encFields name ts x).isSome
  | [], _, (), _ => rfl
  | ⟨_, t⟩ :: ts, he, (x, xs), h => by
    simp only [Ty.encodeFields, Bool.and_eq_true] at he
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1
      (enc_isSome t he.1 x fun a b hi => h a b (List.mem_append_left _ hi))
    obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.1
      (encFields_isSome ts he.2 xs fun a b hi => h a b (List.mem_append_right _ hi))
    simp [encFields, hw, hws]
end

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

mutual
/-- `enc` writes a canonical value: every object's keys ascend, so the printer writes it as is and the reader reads
it back (`Wire.parse_print`). -/
theorem enc_canonical : (t : Ty) → (x : t.den0) → (w : Wire) → enc name t x = some w → w.Canonical
  | .int, _, w, h | .span, _, w, h | .bool, _, w, h | .str, _, w, h | .point _, _, w, h => by
    simp only [enc, Option.some.injEq] at h; subst h; trivial
  | .list t, xs, w, h | .bag t, xs, w, h => by
    simp only [enc, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    exact (canonicalAll_iff ws).2 (mapM_canonical (enc_canonical t) _ ws hws)
  | .tuple ts, x, w, h => by
    simp only [enc, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    exact (canonicalAll_iff ws).2 (encs_canonical ts x ws hws)
  | .adt i _ vs, x, w, h => by
    by_cases hi : i = PreludeTy.nil.index
    · subst hi
      match vs, x, h with
      | [], x, _ => exact nomatch x
      | ⟨_, []⟩ :: _, .inl (), h => have h : some Wire.null = some w := h; cases h; trivial
      | ⟨_, _ :: _⟩ :: _, .inl _, h => have h : none = some w := h; cases h
      | ⟨_, fs⟩ :: _, .inr _, h => cases fs <;> (have h : none = some w := h; cases h)
    rw [enc_adt name hi] at h
    split at h
    · exact encAlts_canonical vs x w h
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
theorem encs_canonical : (ts : List Ty) → (x : (Ty.semsWith Dsl.base ts).1) → (ws : List Wire) →
    encs name ts x = some ws → ∀ w ∈ ws, w.Canonical
  | [], (), ws, h => by simp only [encs, Option.some.injEq] at h; subst h; simp
  | t :: ts, (x, xs), ws, h => by
    simp only [encs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, hw, ws', hws', rfl⟩ := h
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact enc_canonical t x v hw
    · exact encs_canonical ts xs ws' hws' v hv
theorem encAlts_canonical : (vs : List (Alt Ty)) → (x : (Ty.semAltsWith Dsl.base vs).1) → (w : Wire) →
    encAlts name vs x = some w → w.Canonical
  | [], x, _, _ => nomatch x
  | ⟨n, fs⟩ :: _, .inl x, w, h => by
    simp only [encAlts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨keys, hk, ws, hws, rfl⟩ := h
    obtain ⟨-, hlen, hnd, htag⟩ := Alt.keys?_eq.1 hk
    rw [← encFields_length name fs x ws hws] at hlen
    have hp := List.mergeSort_perm (("tag", Wire.str n) :: keys.zip ws) fun a b => decide (a.1 ≤ b.1)
    refine ⟨sortKeys_ascend ?_, (canonicalKvs_iff _).2 fun kv hkv => ?_⟩
    · simp only [List.map_cons, List.map_fst_zip (Nat.le_of_eq hlen), List.nodup_cons]
      exact ⟨htag, hnd⟩
    · rcases List.mem_cons.1 (hp.mem_iff.1 hkv) with rfl | hm
      · trivial
      · exact encFields_canonical fs x ws hws kv.2 (List.of_mem_zip hm).2
  | _ :: vs, .inr y, w, h => by
    simp only [encAlts] at h
    exact encAlts_canonical vs y w h
theorem encFields_canonical : (ts : List (Field Ty)) → (x : (Ty.semFieldsWith Dsl.base ts).1) → (ws : List Wire) →
    encFields name ts x = some ws → ∀ w ∈ ws, w.Canonical
  | [], (), ws, h => by simp only [encFields, Option.some.injEq] at h; subst h; simp
  | ⟨_, t⟩ :: ts, (x, xs), ws, h => by
    simp only [encFields, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, hw, ws', hws', rfl⟩ := h
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact enc_canonical t x v hw
    · exact encFields_canonical ts xs ws' hws' v hv
end

/-- A value `enc` writes reads back through its text: the reader returns the same value, and `dec` its meaning. -/
theorem dec_parse_print_enc (lookup : String → Option IdV)
    (hid : ∀ a b s, name (.fresh a b) = some s → lookup s = some (.fresh a b)) {t : Ty} (ho : t.ordered = true)
    {x : t.den0} {w : Wire} (h : enc name t x = some w) :
    Wire.parse w.print = .ok w ∧ ∃ y, dec lookup t w = some y ∧ Ty.erl t y = Ty.erl t x :=
  ⟨Wire.parse_print w (enc_canonical name t x w h), dec_enc name lookup hid t ho x w h⟩

end

end Tazuna.Trace
