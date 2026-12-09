import Tazuna.Cli.Explanation

/-! A line built from its type reads as its kind explains: `Kind.validate` of its canonical value is empty
(`Kind.line_print`), so printing a line checks nothing at run time. The value its fields render to names each key once,
so canonicalising it succeeds and keeps each lookup and each tag a condition reads, and each check `Kind.validate` makes
of a slot is the one the type decided: present where its condition holds, absent where it fails, of its shape. -/

namespace Tazuna

open Trace (Wire)

/-! ## Canonicalising keeps lookups -/

/-- A value as written and as canonicalised: both absent, or the second the first canonicalised. -/
def CanonRel : Option Wire → Option Wire → Prop
  | none, none => True
  | some w, some c => w.canon = .ok c
  | _, _ => False

theorem canonKvs_ok : (kvs : List (String × Wire)) → (∀ kv ∈ kvs, ∃ c, kv.2.canon = .ok c) →
    ∃ cs, Wire.canonKvs kvs = .ok cs
  | [], _ => ⟨[], rfl⟩
  | (k, w) :: kvs, h => by
    obtain ⟨c, hc⟩ := h (k, w) List.mem_cons_self
    obtain ⟨cs, hcs⟩ := canonKvs_ok kvs fun kv hkv => h kv (List.mem_cons_of_mem _ hkv)
    exact ⟨(k, c) :: cs, by simp [Wire.canonKvs, hc, hcs, bind, Except.bind, pure, Except.pure]⟩

theorem canonKvs_cons {k : String} {w : Wire} {kvs cs : List (String × Wire)}
    (h : Wire.canonKvs ((k, w) :: kvs) = .ok cs) :
    ∃ c cs', w.canon = .ok c ∧ Wire.canonKvs kvs = .ok cs' ∧ cs = (k, c) :: cs' := by
  simp only [Wire.canonKvs, bind, Except.bind, pure, Except.pure] at h
  cases e : w.canon with
  | error => rw [e] at h; cases h
  | ok c =>
    rw [e] at h; simp only at h
    cases e' : Wire.canonKvs kvs with
    | error => rw [e'] at h; cases h
    | ok cs' => rw [e'] at h; cases h; exact ⟨c, cs', rfl, rfl, rfl⟩

theorem canonKvs_fst : (kvs : List (String × Wire)) → {cs : List (String × Wire)} → Wire.canonKvs kvs = .ok cs →
    cs.map (·.1) = kvs.map (·.1)
  | [], _, h => by simp [Wire.canonKvs] at h; subst h; rfl
  | (k, w) :: kvs, _, h => by
    obtain ⟨c, cs', -, h', rfl⟩ := canonKvs_cons h
    simp [canonKvs_fst kvs h']

theorem canonKvs_lookup : (kvs : List (String × Wire)) → {cs : List (String × Wire)} → Wire.canonKvs kvs = .ok cs →
    ∀ k, CanonRel (kvs.lookup k) (cs.lookup k)
  | [], _, h, _ => by simp [Wire.canonKvs] at h; subst h; trivial
  | (k', w) :: kvs, _, h, k => by
    obtain ⟨c, cs', hc, h', rfl⟩ := canonKvs_cons h
    simp only [List.lookup_cons]
    split
    · exact hc
    · exact canonKvs_lookup kvs h' k

theorem nodup_of_keysAscend {kvs : List (String × Wire)} (h : Trace.KeysAscend kvs) : (kvs.map (·.1)).Nodup :=
  List.pairwise_map.2 ((h : kvs.Pairwise fun a b => a.1 < b.1).imp fun {a b} hab (he : a.1 = b.1) =>
    String.lt_irrefl b.1 (he ▸ hab))

theorem canon_obj {kvs : List (String × Wire)} {c : Wire} (h : (Wire.obj kvs).canon = .ok c) :
    ∃ cs, Wire.canonKvs kvs = .ok cs ∧ (cs.map (·.1)).Nodup ∧ c = .obj (Trace.sortKeys cs) := by
  simp only [Wire.canon, bind, Except.bind] at h
  cases e : Wire.canonKvs kvs with
  | error => rw [e] at h; cases h
  | ok cs =>
    rw [e] at h; simp only at h
    split at h
    · cases h; exact ⟨cs, rfl, by assumption, rfl⟩
    · cases h

theorem canon_obj_ok {kvs cs : List (String × Wire)} (h : Wire.canonKvs kvs = .ok cs) (hn : (kvs.map (·.1)).Nodup) :
    (Wire.obj kvs).canon = .ok (.obj (Trace.sortKeys cs)) := by
  have hn' : (cs.map (·.1)).Nodup := canonKvs_fst kvs h ▸ hn
  simp [Wire.canon, h, bind, Except.bind, hn']

mutual
theorem canon_of_canonical : (w : Wire) → w.Canonical → w.canon = .ok w
  | .null, _ | .bool _, _ | .num _, _ | .str _, _ => rfl
  | .arr ws, h => by simp [Wire.canon, canons_of_canonical ws h, Except.map]
  | .obj kvs, ⟨ha, hc⟩ => by
    rw [canon_obj_ok (canonKvs_of_canonical kvs hc) (nodup_of_keysAscend ha), Trace.sortKeys_of_ascend ha]
theorem canons_of_canonical : (ws : List Wire) → Wire.CanonicalAll ws → Wire.canons ws = .ok ws
  | [], _ => rfl
  | w :: ws, ⟨hw, hws⟩ => by
    simp [Wire.canons, canon_of_canonical w hw, canons_of_canonical ws hws, bind, Except.bind, pure, Except.pure]
theorem canonKvs_of_canonical : (kvs : List (String × Wire)) → Wire.CanonicalKvs kvs → Wire.canonKvs kvs = .ok kvs
  | [], _ => rfl
  | (k, w) :: kvs, ⟨hw, hkvs⟩ => by
    simp [Wire.canonKvs, canon_of_canonical w hw, canonKvs_of_canonical kvs hkvs, bind, Except.bind, pure,
      Except.pure]
end

theorem canons_ok : (ws : List Wire) → (∀ w ∈ ws, ∃ c, w.canon = .ok c) →
    ∃ cs, Wire.canons ws = .ok cs ∧ ∀ c ∈ cs, ∃ w ∈ ws, w.canon = .ok c
  | [], _ => ⟨[], rfl, by simp⟩
  | w :: ws, h => by
    obtain ⟨c, hc⟩ := h w List.mem_cons_self
    obtain ⟨cs, hcs, hm⟩ := canons_ok ws fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨c :: cs, by simp [Wire.canons, hc, hcs, bind, Except.bind, pure, Except.pure], fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w, List.mem_cons_self, hc⟩
    · obtain ⟨y, hy, hy'⟩ := hm x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩

theorem field?_canon {w c : Wire} (h : w.canon = .ok c) (k : String) :
    CanonRel (Ir.Surface.field? w k) (Ir.Surface.field? c k) := by
  match w, h with
  | .null, h | .bool _, h | .num _, h | .str _, h =>
    simp only [Wire.canon, Except.ok.injEq] at h; subst h; trivial
  | .arr ws, h =>
    simp only [Wire.canon, Except.map] at h
    split at h <;> cases h; trivial
  | .obj kvs, h =>
    obtain ⟨cs, hcs, hn, rfl⟩ := canon_obj h
    simp only [Ir.Surface.field?, Trace.lookup_sortKeys hn]
    exact canonKvs_lookup kvs hcs k

theorem str?_canon {w c : Wire} (h : w.canon = .ok c) : c.str? = w.str? := by
  match w, h with
  | .null, h | .bool _, h | .num _, h | .str _, h =>
    simp only [Wire.canon, Except.ok.injEq] at h; subst h; rfl
  | .arr ws, h =>
    simp only [Wire.canon, Except.map] at h
    split at h <;> cases h; rfl
  | .obj kvs, h =>
    obtain ⟨cs, -, -, rfl⟩ := canon_obj h
    rfl

theorem tagAt_canon : (path : List LineField) → {w c : Wire} → w.canon = .ok c → tagAt c path = tagAt w path
  | [], _, _, _ => rfl
  | [f], w, c, h => by
    have := field?_canon h f.toKey
    simp only [tagAt, strAt]
    cases hw : Ir.Surface.field? w f.toKey <;> cases hc : Ir.Surface.field? c f.toKey <;> rw [hw, hc] at this <;>
      simp only [CanonRel] at this
    all_goals simp [Option.bind, str?_canon this]
  | f :: g :: rest, w, c, h => by
    have := field?_canon h f.toKey
    simp only [tagAt]
    cases hw : Ir.Surface.field? w f.toKey <;> cases hc : Ir.Surface.field? c f.toKey <;> rw [hw, hc] at this <;>
      simp only [CanonRel] at this
    all_goals simp [Option.bind, tagAt_canon (g :: rest) this]

/-! ## An object's entries and its fields -/

theorem lookup_some_iff {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} (h : (l.map (·.1)).Nodup) (k : α)
    (v : β) : l.lookup k = some v ↔ (k, v) ∈ l := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨k', v'⟩ := e
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [List.lookup_cons, List.mem_cons, Prod.mk.injEq]
    by_cases hk : k = k'
    · subst hk
      simp only [beq_self_eq_true, Option.some.injEq, true_and]
      constructor
      · rintro rfl; exact .inl rfl
      · rintro (rfl | hm)
        · rfl
        · exact absurd (List.mem_map_of_mem (f := (·.1)) hm) h.1
    · have : (k == k') = false := by simpa using hk
      simp only [this, hk, false_and, false_or]; exact ih h.2

theorem lookup_none_iff {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (k : α) :
    l.lookup k = none ↔ k ∉ l.map (·.1) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨k', v'⟩ := e
    simp only [List.lookup_cons, List.map_cons, List.mem_cons, not_or]
    by_cases hk : k = k'
    · subst hk; simp
    · have : (k == k') = false := by simpa using hk
      simp only [this, hk, not_false_eq_true, true_and]; exact ih

theorem mem_present {env : Before} {kv : String × Wire} :
    kv ∈ Universe.present env ↔ ∃ f w, (f, some w) ∈ env ∧ kv = (f.toKey, w) := by
  simp only [Universe.present, List.mem_filterMap, List.mem_reverse]
  constructor
  · rintro ⟨⟨f, o⟩, he, hm⟩
    cases o with
    | none => cases hm
    | some w => cases hm; exact ⟨f, w, he, rfl⟩
  · rintro ⟨f, w, he, rfl⟩
    exact ⟨(f, some w), he, rfl⟩

theorem present_nodup {env : Before} (h : (env.map (·.1)).Nodup) : ((Universe.present env).map (·.1)).Nodup := by
  have hp : (env.reverse.map (·.1)).Nodup := by
    rw [List.map_reverse, List.Nodup, List.pairwise_reverse]; exact h.imp fun h e => h e.symm
  unfold Universe.present
  rw [List.Nodup, List.pairwise_map, List.pairwise_filterMap]
  refine (List.pairwise_map.1 hp).imp fun {a b} hab => ?_
  obtain ⟨f, o⟩ := a
  obtain ⟨g, o'⟩ := b
  intro x hx y hy he
  cases o <;> cases o' <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at hx hy
  subst hx; subst hy
  exact hab (LineField.toKey_inj he)

theorem present_lookup {env : Before} (h : (env.map (·.1)).Nodup) (f : LineField) :
    (Universe.present env).lookup f.toKey = (env.lookup f).join := by
  apply Option.ext
  intro w
  rw [lookup_some_iff (present_nodup h), mem_present, Option.join_eq_some_iff, lookup_some_iff h]
  constructor
  · rintro ⟨g, w', hg, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨hk, rfl⟩ := he
    rwa [LineField.toKey_inj hk]
  · intro hm; exact ⟨f, w, hm, rfl⟩

theorem present_lookup_other {env : Before} {k : String} (hk : ∀ f : LineField, k ≠ f.toKey) :
    (Universe.present env).lookup k = none := by
  rw [lookup_none_iff]
  intro hm
  obtain ⟨kv, hkv, rfl⟩ := List.mem_map.1 hm
  obtain ⟨f, w, -, rfl⟩ := mem_present.1 hkv
  exact hk f rfl

theorem lookup_append_none {α β : Type} [BEq α] {l₁ l₂ : List (α × β)} {k : α} (h : l₁.lookup k = none) :
    (l₁ ++ l₂).lookup k = l₂.lookup k := by
  induction l₁ with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨k', v'⟩ := e
    cases hk : k == k' <;> simp only [List.lookup_cons, hk, List.cons_append, reduceCtorEq] at h ⊢
    exact ih h

theorem lookup_append_some {α β : Type} [BEq α] {l₁ l₂ : List (α × β)} {k : α} {v : β} (h : l₁.lookup k = some v) :
    (l₁ ++ l₂).lookup k = some v := by
  induction l₁ with
  | nil => cases h
  | cons e l ih =>
    obtain ⟨k', v'⟩ := e
    cases hk : k == k' <;> simp only [List.lookup_cons, hk, List.cons_append] at h ⊢
    · exact ih h
    · exact h

/-- Each entry's value canonicalises. -/
def EntriesOk (env : Before) : Prop := ∀ e ∈ env, ∀ w ∈ e.2, ∃ c, w.canon = .ok c

/-- The object `j` holds each field of the entries `fin`, canonicalised, and no other field a `LineField` names. -/
def Holds (j : Wire) (fin : Before) : Prop :=
  ∀ f : LineField, CanonRel (fin.lookup f).join (Ir.Surface.field? j f.toKey)

/-- An object of the entries `pre`, keyed by no field, then the fields of `fin`, canonicalises to one that holds
them. -/
theorem obj_canon (pre : List (String × Wire)) (fin : Before) (hpre : ∀ kv ∈ pre, ∀ f : LineField, kv.1 ≠ f.toKey)
    (hpreN : (pre.map (·.1)).Nodup) (hpreOk : ∀ kv ∈ pre, ∃ c, kv.2.canon = .ok c)
    (hfinN : (fin.map (·.1)).Nodup) (hfinOk : EntriesOk fin) :
    ∃ c, (Wire.obj (pre ++ Universe.present fin)).canon = .ok c ∧ Holds c fin ∧
      (∀ k, (∀ f : LineField, k ≠ f.toKey) → CanonRel (pre.lookup k) (Ir.Surface.field? c k)) ∧
      ∀ k ∈ c.keys, k ∈ pre.map (·.1) ∨ ∃ f w, (f, some w) ∈ fin ∧ f.toKey = k := by
  have hkeys : ((pre ++ Universe.present fin).map (·.1)).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hpreN, present_nodup hfinN, fun a ha b hb he => ?_⟩
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.1 ha
    obtain ⟨kv', hkv', rfl⟩ := List.mem_map.1 hb
    obtain ⟨f, w, -, rfl⟩ := mem_present.1 hkv'
    exact hpre kv hkv f he
  obtain ⟨cs, hcs⟩ := canonKvs_ok (pre ++ Universe.present fin) fun kv hkv => by
    rcases List.mem_append.1 hkv with h | h
    · exact hpreOk kv h
    · obtain ⟨f, w, he, rfl⟩ := mem_present.1 h
      exact hfinOk _ he w rfl
  have hcsN : (cs.map (·.1)).Nodup := canonKvs_fst _ hcs ▸ hkeys
  refine ⟨_, canon_obj_ok hcs hkeys, fun f => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have := canonKvs_lookup _ hcs f.toKey
    simp only [Ir.Surface.field?, Trace.lookup_sortKeys hcsN]
    have hn : pre.lookup f.toKey = none := (lookup_none_iff _ _).2 fun hm => by
      obtain ⟨kv, hkv, he⟩ := List.mem_map.1 hm
      exact hpre kv hkv f he
    rwa [lookup_append_none hn, present_lookup hfinN] at this
  · have := canonKvs_lookup _ hcs k
    simp only [Ir.Surface.field?, Trace.lookup_sortKeys hcsN]
    cases hp : pre.lookup k with
    | none => rwa [lookup_append_none hp, present_lookup_other hk] at this
    | some w => rwa [lookup_append_some hp] at this
  · simp only [Trace.Wire.keys] at hk
    have hm : k ∈ cs.map (·.1) := by
      obtain ⟨kv, hkv, rfl⟩ := List.mem_map.1 hk
      exact List.mem_map_of_mem ((List.mergeSort_perm _ _).mem_iff.1 hkv)
    rw [canonKvs_fst _ hcs, List.map_append, List.mem_append] at hm
    rcases hm with hm | hm
    · exact .inl hm
    · obtain ⟨kv, hkv, rfl⟩ := List.mem_map.1 hm
      obtain ⟨f, w, he, rfl⟩ := mem_present.1 hkv
      exact .inr ⟨f, w, he, rfl⟩

theorem tagAt_of_holds {j : Wire} {fin env : Before} (hj : Holds j fin)
    (hsub : ∀ f ∈ env.map (·.1), fin.lookup f = env.lookup f) {f : LineField} (hf : f ∈ env.map (·.1))
    (rest : List LineField) : tagAt j (f :: rest) = Before.tagAt env (f :: rest) := by
  have := hj f
  rw [hsub f hf] at this
  cases rest with
  | nil =>
    simp only [tagAt, strAt, Before.tagAt]
    cases hw : (env.lookup f).join <;> cases hc : Ir.Surface.field? j f.toKey <;> rw [hw, hc] at this <;>
      simp only [CanonRel] at this
    all_goals simp [Option.bind, str?_canon this]
  | cons g rest =>
    simp only [tagAt, Before.tagAt]
    cases hw : (env.lookup f).join <;> cases hc : Ir.Surface.field? j f.toKey <;> rw [hw, hc] at this <;>
      simp only [CanonRel] at this
    all_goals simp [Option.bind, tagAt_canon (g :: rest) this]

namespace Universe

variable (U : Universe) (kind : Kind)

theorem renderSlots_keys : (env : Before) → (slots : List Slot) → (v : U.SlotsEl kind env slots) →
    (U.renderSlots kind env slots v).map (·.1) = (slots.map (·.field)).reverse ++ env.map (·.1)
  | _, [], _ => by simp [renderSlots]
  | env, s :: rest, ⟨m, _, x, vs⟩ => by
    rw [renderSlots, renderSlots_keys _ rest vs]; simp [renderSlot]

theorem renderSlots_lookup : (env : Before) → (slots : List Slot) → (v : U.SlotsEl kind env slots) →
    ∀ f, f ∉ slots.map (·.field) → (U.renderSlots kind env slots v).lookup f = env.lookup f
  | _, [], _, _, _ => rfl
  | env, s :: rest, ⟨m, _, x, vs⟩, f, hf => by
    simp only [List.map_cons, List.mem_cons, not_or] at hf
    rw [renderSlots, renderSlots_lookup _ rest vs f hf.2]
    simp only [renderSlot, List.lookup_cons]
    have : (f == s.field) = false := by simpa using hf.1
    rw [this]

theorem renderSlots_entries (P : LineField × Option Wire → Prop)
    (hs : ∀ s m (x : U.SlotEl kind s m), P (U.renderSlot kind s m x)) :
    (env : Before) → (slots : List Slot) → (v : U.SlotsEl kind env slots) → (∀ e ∈ env, P e) →
      ∀ e ∈ U.renderSlots kind env slots v, P e
  | _, [], _, h => h
  | env, s :: rest, ⟨m, _, x, vs⟩, h => by
    rw [renderSlots]
    refine renderSlots_entries P hs _ rest vs fun e he => ?_
    rcases List.mem_cons.1 he with rfl | he
    · exact hs s m x
    · exact h e he

end Universe

/-! ## The checks on an object's slots -/

/-- What `checkSlotsUnder` asks of one slot on the object `j`: its value checks as its shape, and it is there exactly
where its presence holds. -/
def SlotOk (kind : Kind) (j : Wire) (s : Slot) : Prop :=
  (∀ c, Ir.Surface.field? j s.field.toKey = some c → ∀ at_,
    Shape.checkUnder kind at_ s.narrow s.field.rank (LineField.spec s.field).shape (Shape.under_spec s.field) c = []) ∧
  ∀ b, s.presence.holds kind j = some b → (Ir.Surface.field? j s.field.toKey).isSome = b

theorem checkSlotsUnder_nil (kind : Kind) (at_ : String) (known : List String) (n : Nat) (slots : List Slot)
    (h : (Shape.obj slots).Under n) (j : Wire) (hkeys : ∀ k ∈ j.keys, k ∈ known ∨ ∃ s ∈ slots, s.field.toKey = k)
    (hs : ∀ s ∈ slots, SlotOk kind j s) : checkSlotsUnder kind at_ known n slots h j = [] := by
  rw [checkSlotsUnder]
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.flatMap_eq_nil_iff]
  refine ⟨fun k hk h' => ?_, fun ⟨s, hm⟩ _ => ?_⟩
  · rcases hkeys k hk with hk | ⟨s, hs, rfl⟩
    · simp at h'; exact h'.1 hk
    · have : slots.any (·.field.toKey == s.field.toKey) = true := List.any_eq_true.2 ⟨s, hs, by simp⟩
      simp [this] at h'
  · obtain ⟨hc, hp⟩ := hs s hm
    dsimp only
    cases hf : Ir.Surface.field? j s.field.toKey with
    | none =>
      cases hb : s.presence.holds kind j with
      | none => rfl
      | some b =>
        cases b with
        | false => rfl
        | true => have := hp true hb; rw [hf] at this; cases this
    | some v =>
      cases hb : s.presence.holds kind j with
      | none => exact hc v hf _
      | some b =>
        cases b with
        | false => have := hp false hb; rw [hf] at this; cases this
        | true => exact hc v hf _

theorem any_congr_of_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.any_cons, h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem slots_ok (U : Universe) (kind : Kind)
    (hU : ∀ (s : Slot) (x : U.El kind s.narrow (LineField.spec s.field).shape) c,
      (U.render kind s.narrow _ x).canon = .ok c → ∀ at_,
        Shape.checkUnder kind at_ s.narrow s.field.rank (LineField.spec s.field).shape (Shape.under_spec s.field) c = [])
    (j : Wire) (fin : Before) (hj : Holds j fin) :
    (env : Before) → (slots : List Slot) → (v : U.SlotsEl kind env slots) → U.renderSlots kind env slots v = fin →
      Slot.wellFormedAfter (env.map (·.1)) slots = true → ∀ s ∈ slots, SlotOk kind j s
  | _, [], _, _, _, _, hs => nomatch hs
  | env, s :: rest, ⟨m, hm, x, vs⟩, hr, hw, s', hs' => by
    rw [Universe.renderSlots] at hr
    simp only [Slot.wellFormedAfter, Bool.and_eq_true, Bool.not_eq_true'] at hw
    obtain ⟨⟨hc, hreads⟩, hrest⟩ := hw
    have hrest' : Slot.wellFormedAfter ((U.renderSlot kind s m x :: env).map (·.1)) rest = true := hrest
    rcases List.mem_cons.1 hs' with rfl | hs'
    · have hnot : ∀ f ∈ s'.field :: env.map (·.1), f ∉ rest.map (·.field) := fun f hf hm' => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm'
        exact (Slot.nodup_of_wellFormedAfter hrest).2 y hy hf
      have hlook : fin.lookup s'.field = some (Mode.render (U.render kind s'.narrow _) m x) := by
        rw [← hr, Universe.renderSlots_lookup U kind _ rest vs _ (hnot _ List.mem_cons_self)]
        simp [Universe.renderSlot]
      have hsub : ∀ f ∈ env.map (·.1), fin.lookup f = env.lookup f := fun f hf => by
        rw [← hr, Universe.renderSlots_lookup U kind _ rest vs _ (hnot _ (List.mem_cons_of_mem _ hf))]
        have : f ≠ s'.field := fun he => by
          subst he; rw [List.contains_iff_mem.2 hf] at hc; cases hc
        have : (f == s'.field) = false := by simpa using this
        simp [Universe.renderSlot, List.lookup_cons, this]
      have hrel := hj s'.field
      rw [hlook, Option.join_some] at hrel
      refine ⟨fun c hc' at_ => ?_, fun b hb => ?_⟩
      · rw [hc'] at hrel
        cases m with
        | present => exact hU s' x c hrel at_
        | optional =>
          cases x with
          | none => cases hrel
          | some x => exact hU s' x c hrel at_
        | absent => cases hrel
      · have hpresent : m = .present → (Ir.Surface.field? j s'.field.toKey).isSome = true := by
          rintro rfl
          revert hrel; cases Ir.Surface.field? j s'.field.toKey <;> simp [Mode.render, CanonRel]
        have habsent : m = .absent → (Ir.Surface.field? j s'.field.toKey).isSome = false := by
          rintro rfl
          revert hrel; cases Ir.Surface.field? j s'.field.toKey <;> simp [Mode.render, CanonRel]
        unfold Slot.mode at hm
        unfold Presence.holds at hb
        split at hm <;> rename_i hp <;> simp only [hp] at hb
        · cases hb
        · cases hb; exact hpresent hm.symm
        · rename_i conds
          have heq : (conds.any fun (path, tags) => (tagAt j path).any tags.contains) =
              (conds.any fun (path, tags) => (Before.tagAt env path).any tags.contains) := by
            simp only [Slot.readsBefore, hp, List.all_eq_true] at hreads
            refine any_congr_of_mem fun ⟨path, tags⟩ hcond => ?_
            have := hreads _ hcond
            match path, this with
            | f :: rest, hf => simp only at hf ⊢; rw [tagAt_of_holds hj hsub (List.contains_iff_mem.1 hf) rest]
          simp only [Option.some.injEq] at hb
          rw [← hb, heq]
          cases hB : conds.any fun (path, tags) => (Before.tagAt env path).any tags.contains <;>
            simp only [hB, Bool.cond_true, Bool.cond_false] at hm
          · exact habsent hm.symm
          · exact hpresent hm.symm
        · rename_i ks
          simp only [Option.some.injEq] at hb
          rw [← hb]
          cases hB : ks.any (·.name == kind.name) <;> simp only [hB, Bool.cond_true, Bool.cond_false] at hm
          · exact habsent hm.symm
          · exact hpresent hm.symm
    · exact slots_ok U kind hU j fin hj _ rest vs hr hrest' s' hs'

/-! ## A typed value checks as its shape -/

/-- The value canonicalises, and its canonical value checks as a value of the shape for every rank bound. -/
def Good (kind : Kind) (narrow : Option (List String)) (s : Shape) (w : Wire) : Prop :=
  (∃ c, w.canon = .ok c) ∧ ∀ c, w.canon = .ok c → ∀ n (h : s.Under n) at_, Shape.checkUnder kind at_ narrow n s h c = []

/-- An object of the entries `pre`, keyed by no field, then the entries `env`, then the slots' values, canonicalises to
one that holds them, and where its known keys cover `pre`'s and `env`'s, it checks as an object of the slots. -/
theorem obj_ok (U : Universe) (kind : Kind)
    (hU : ∀ (s : Slot) (x : U.El kind s.narrow (LineField.spec s.field).shape),
      Good kind s.narrow (LineField.spec s.field).shape (U.render kind s.narrow _ x))
    (pre : List (String × Wire)) (hpre : ∀ kv ∈ pre, ∀ f : LineField, kv.1 ≠ f.toKey)
    (hpreN : (pre.map (·.1)).Nodup) (hpreOk : ∀ kv ∈ pre, ∃ c, kv.2.canon = .ok c)
    (env : Before) (henvN : (env.map (·.1)).Nodup) (henv : EntriesOk env) (slots : List Slot)
    (hwf : Slot.wellFormedAfter (env.map (·.1)) slots = true) (v : U.SlotsEl kind env slots) :
    ∃ c, (Wire.obj (pre ++ Universe.present (U.renderSlots kind env slots v))).canon = .ok c ∧
      Holds c (U.renderSlots kind env slots v) ∧
      (∀ k, (∀ f : LineField, k ≠ f.toKey) → CanonRel (pre.lookup k) (Ir.Surface.field? c k)) ∧
      ∀ at_ known n (h : (Shape.obj slots).Under n), (∀ k ∈ pre.map (·.1), k ∈ known) →
        (∀ f ∈ env.map (·.1), f.toKey ∈ known) → checkSlotsUnder kind at_ known n slots h c = [] := by
  have hwf' := Slot.nodup_of_wellFormedAfter hwf
  have hfinN : ((U.renderSlots kind env slots v).map (·.1)).Nodup := by
    rw [Universe.renderSlots_keys, List.nodup_append]
    refine ⟨?_, henvN, fun a ha b hb he => ?_⟩
    · rw [List.Nodup, List.pairwise_reverse]; exact hwf'.1.imp fun h e => h e.symm
    · subst he
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
      exact hwf'.2 s hs hb
  have hfinOk : EntriesOk (U.renderSlots kind env slots v) :=
    Universe.renderSlots_entries U kind _ (fun s m x w hw => by
      cases m with
      | present =>
        simp only [Universe.renderSlot, Mode.render, Option.mem_def, Option.some.injEq] at hw
        subst hw; exact (hU s x).1
      | optional =>
        cases x with
        | none => simp [Universe.renderSlot, Mode.render] at hw
        | some x =>
          simp only [Universe.renderSlot, Mode.render, Option.map_some, Option.mem_def, Option.some.injEq] at hw
          subst hw; exact (hU s x).1
      | absent => simp [Universe.renderSlot, Mode.render] at hw) env slots v henv
  obtain ⟨c, hc, hj, hpreL, hkeys⟩ := obj_canon pre _ hpre hpreN hpreOk hfinN hfinOk
  refine ⟨c, hc, hj, hpreL, fun at_ known n h hk1 hk2 => checkSlotsUnder_nil kind at_ known n slots h c
    (fun k hk => ?_) (slots_ok U kind (fun s x c' hc' at_ => (hU s x).2 c' hc' _ _ at_) c _ hj env slots v rfl hwf)⟩
  rcases hkeys k hk with hk | ⟨f, w, he, rfl⟩
  · exact .inl (hk1 k hk)
  · have : f ∈ (U.renderSlots kind env slots v).map (·.1) := List.mem_map_of_mem (f := (·.1)) he
    rw [Universe.renderSlots_keys, List.mem_append, List.mem_reverse] at this
    rcases this with hf | hf
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hf; exact .inr ⟨s, hs, rfl⟩
    · exact .inl (hk2 f hf)

theorem canon_eq {w c c' : Wire} (h : w.canon = .ok c) (h' : w.canon = .ok c') : c' = c := by
  rw [h] at h'; cases h'; rfl

theorem goodStep (kind : Kind) (d : Nat)
    (ih : ∀ s, s.wellFormed = true → ∀ narrow (x : (Universe.upTo d).El kind narrow s),
      Good kind narrow s ((Universe.upTo d).render kind narrow s x)) :
    ∀ (s : Shape), s.wellFormed = true → ∀ narrow (x : (Universe.upTo d).StepEl kind narrow s),
      Good kind narrow s ((Universe.upTo d).stepRender kind narrow s x) := by
  have hU : ∀ (s : Slot) (x : (Universe.upTo d).El kind s.narrow (LineField.spec s.field).shape),
      Good kind s.narrow (LineField.spec s.field).shape ((Universe.upTo d).render kind s.narrow _ x) :=
    fun s x => ih _ (LineField.shape_wellFormed _) _ x
  intro s
  induction s with
  | str =>
    intro _ narrow x
    refine ⟨⟨.str x, rfl⟩, fun c hc n h at_ => ?_⟩
    cases canon_eq rfl hc
    exact Shape.checkUnder.eq_1 _ _ _ _ _ _
  | int =>
    intro _ narrow x
    refine ⟨⟨.num x, rfl⟩, fun c hc n h at_ => ?_⟩
    cases canon_eq rfl hc
    exact Shape.checkUnder.eq_4 _ _ _ _ _ _
  | wire =>
    intro _ narrow x
    refine ⟨⟨x.1, canon_of_canonical _ x.2⟩, fun c hc n h at_ => ?_⟩
    simp [Shape.checkUnder]
  | schema =>
    intro _ narrow x
    refine ⟨⟨.obj x.1, canon_of_canonical _ x.2⟩, fun c hc n h at_ => ?_⟩
    cases canon_eq (canon_of_canonical _ x.2) hc
    simp [Shape.checkUnder]
  | enum tags =>
    intro _ narrow x
    refine ⟨⟨.str x.1, rfl⟩, fun c hc n h at_ => ?_⟩
    cases canon_eq rfl hc
    simp only [Universe.stepRender, Shape.checkUnder]
    simp only [List.contains_iff_mem, ite_eq_left_iff, reduceCtorEq, imp_false, Classical.not_not]
    exact x.2
  | list s ihs =>
    intro hw narrow xs
    change List ((Universe.upTo d).StepEl kind none s) at xs
    have hg : ∀ y ∈ xs, Good kind none s ((Universe.upTo d).stepRender kind none s y) := fun y _ => ihs hw none y
    obtain ⟨cs, hcs, hm⟩ := canons_ok (xs.map ((Universe.upTo d).stepRender kind none s)) fun w hw => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw; exact (hg y hy).1
    have hc : ((Universe.upTo d).stepRender kind narrow (.list s) xs).canon = .ok (.arr cs) := by
      simp [Universe.stepRender, Wire.canon, hcs, Except.map]
    refine ⟨⟨_, hc⟩, fun c hc' n h at_ => ?_⟩
    cases canon_eq hc hc'
    simp only [Shape.checkUnder, List.flatMap_eq_nil_iff]
    intro p hp
    obtain ⟨w, hw, hwc⟩ := hm p.1 (List.fst_mem_of_mem_zipIdx hp)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
    exact (hg y hy).2 _ hwc n h _
  | obj slots =>
    intro hw narrow x
    obtain ⟨c, hc, -, -, hchk⟩ := obj_ok (Universe.upTo d) kind hU [] (by simp) (by simp) (by simp) [] (by simp)
      (by simp [EntriesOk]) slots hw x
    simp only [List.nil_append] at hc
    refine ⟨⟨c, hc⟩, fun c' hc' n h at_ => ?_⟩
    cases canon_eq hc hc'
    obtain ⟨cs, -, -, rfl⟩ := canon_obj hc
    simp only [Shape.checkUnder]
    exact hchk _ _ _ _ (by simp) (by simp)
  | union arms =>
    intro hw narrow x
    obtain ⟨t, a⟩ := x
    have hw' : (arms.map (·.1)).Nodup ∧ ∀ p ∈ arms, Slot.wellFormedAfter [.tag] p.2 = true := by
      simpa [Shape.wellFormed] using hw
    simp only [Universe.stepRender]
    unfold Universe.renderArm
    split
    · rename_i slots hl
      suffices ∀ a' : (Universe.upTo d).SlotsEl kind [(LineField.tag, some (.str t))] slots,
          Good kind narrow (.union arms)
            (.obj (Universe.present ((Universe.upTo d).renderSlots kind [(LineField.tag, some (.str t))] slots a')))
        from this _
      intro a'
      have hwf := hw'.2 _ (Shape.mem_of_lookup hl)
      obtain ⟨c, hc, hj, -, hchk⟩ := obj_ok (Universe.upTo d) kind hU [] (by simp) (by simp) (by simp)
        [(LineField.tag, some (.str t))] (by simp) (by simp [EntriesOk]; exact ⟨_, rfl⟩) slots hwf a'
      simp only [List.nil_append] at hc
      refine ⟨⟨c, hc⟩, fun c' hc' n h at_ => ?_⟩
      cases canon_eq hc hc'
      have htag : strAt c LineField.tag.toKey = some t := by
        have := hj .tag
        have hnot : LineField.tag ∉ slots.map (·.field) := fun hm => by
          obtain ⟨s, hs, he⟩ := List.mem_map.1 hm
          exact (Slot.nodup_of_wellFormedAfter hwf).2 s hs (by simp [he])
        rw [Universe.renderSlots_lookup _ _ _ slots a' _ hnot] at this
        simp only [List.lookup_cons, beq_self_eq_true, Option.join_some] at this
        simp only [strAt]
        revert this
        cases Ir.Surface.field? c LineField.tag.toKey <;> simp only [CanonRel]
        · intro h; cases h
        · intro h; cases canon_eq rfl h; rfl
      obtain ⟨cs, -, -, rfl⟩ := canon_obj hc
      simp only [Shape.checkUnder, htag]
      split
      · rename_i slots' hl'
        rw [hl] at hl'; cases hl'
        exact hchk _ _ _ _ (by simp) (by simp)
      · rename_i hl'; rw [hl] at hl'; cases hl'
    · rename_i hl
      have : Empty := by unfold Universe.ArmEl at a; rw [hl] at a; exact a
      exact this.elim

theorem good (kind : Kind) : ∀ (d : Nat) (s : Shape), s.wellFormed = true →
    ∀ narrow (x : (Universe.upTo d).El kind narrow s), Good kind narrow s ((Universe.upTo d).render kind narrow s x)
  | 0, _, _, _, x => nomatch (x : Empty)
  | d + 1, s, hw, narrow, x => goodStep kind d (good kind d) s hw narrow x

/-! ## A line's value -/

set_option maxRecDepth 100000 in
theorem kind_ne_toKey (f : LineField) : "kind" ≠ f.toKey :=
  all f (LineField.mem_all f)
where
  all : ∀ f ∈ LineField.all, "kind" ≠ f.toKey := by decide

set_option maxRecDepth 100000 in
theorem Kind.find_name (k : Kind) : Kind.all.find? (·.name == k.name) = some k :=
  all k (Kind.mem_all k)
where
  all : ∀ k ∈ Kind.all, Kind.all.find? (·.name == k.name) = some k := by decide

theorem LineOf.presence_fst {kind : Kind} (v : LineOf kind) (h : kind ≠ .targetFinal) : v.presence.1 = kind := by
  cases kind <;> first | rfl | exact absurd rfl h

/-- A line's value canonicalises, and the canonical value reads as its kind explains. -/
theorem LineOf.canon_valid {kind : Kind} (v : LineOf kind) :
    ∃ c, (Wire.obj (("kind", .str kind.name) :: v.fields)).canon = .ok c ∧ Kind.validate c = [] := by
  obtain ⟨c, hc, hj, hpre, hchk⟩ := obj_ok (Universe.upTo LineOf.depth) v.presence.1
    (fun s x => good _ _ _ (LineField.shape_wellFormed _) _ x) [("kind", .str kind.name)]
    (by simpa using kind_ne_toKey) (by simp) (by simp; exact ⟨_, rfl⟩) [] (by simp) (by simp [EntriesOk])
    kind.info.slots (Kind.slots_wellFormed kind) v.presence.2
  refine ⟨c, hc, ?_⟩
  have hkind : strAt c "kind" = some kind.name := by
    have := hpre "kind" kind_ne_toKey
    simp only [List.lookup_cons, beq_self_eq_true] at this
    simp only [strAt]
    revert this
    cases Ir.Surface.field? c "kind" <;> simp only [CanonRel]
    · intro h; cases h
    · intro h; cases canon_eq rfl h; rfl
  simp only [Kind.validate, hkind, Kind.find_name, checkSlots]
  by_cases hk : kind = .targetFinal
  · subst hk
    have hj' : Holds c ((Universe.upTo LineOf.depth).renderSlots v.verdict.kind [] Kind.targetFinal.info.slots v.line) :=
      hj
    have hv : strAt c LineField.verdict.toKey = some v.verdict.kind.name := by
      have hf : LineField.verdict ∈ ((Universe.upTo LineOf.depth).renderSlots v.verdict.kind []
          Kind.targetFinal.info.slots v.line).map (·.1) := by
        rw [Universe.renderSlots_keys]; decide
      exact (tagAt_of_holds hj' (fun _ _ => rfl) hf []).trans v.named
    simp only [hv, Option.bind_some, Kind.find_name]
    exact hchk _ _ _ _ (by simp) (by simp)
  · rw [v.presence_fst hk] at hchk
    split
    · rename_i h; exact absurd rfl hk
    · exact hchk _ _ _ _ (by simp) (by simp)

/-- A line's value: its kind and its fields, canonical, so the text `Wire.print` writes for it reads back as it. -/
def Kind.line (kind : Kind) (v : LineOf kind) : Trace.CanonicalWire :=
  match h : (Wire.obj (("kind", .str kind.name) :: v.fields)).canon with
  | .ok w => ⟨w, Trace.Wire.canon_canonical _ h⟩
  | .error _ => False.elim (by obtain ⟨c, hc, -⟩ := v.canon_valid; rw [hc] at h; cases h)

/-- A line's text reads back as its value, and that value reads as its kind explains. -/
theorem Kind.line_print {kind : Kind} (v : LineOf kind) :
    Trace.Wire.parse (kind.line v).1.print = .ok (kind.line v).1 ∧ Kind.validate (kind.line v).1 = [] := by
  refine ⟨Trace.Wire.parse_print _ (kind.line v).2, ?_⟩
  obtain ⟨c, hc, hv⟩ := v.canon_valid
  unfold Kind.line
  split
  · rename_i w h; rw [hc] at h; cases h; exact hv
  · rename_i h; rw [hc] at h; cases h

end Tazuna
