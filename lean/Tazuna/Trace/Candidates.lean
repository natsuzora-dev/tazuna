import Tazuna.Trace.Pairs

/-! The bindings verify still holds possible, one name space at a time: blocks of keys and names, where a block's keys
are its names in some one to one way (`Cands.Has`). A block of one key is a decided binding. Verify narrows the blocks
as lines tell keys apart (`refineBy`, exact by `refineBy_has`) and splits a key off when it must choose (`narrow`, exact
by `narrow_has`), so it never enumerates the bindings of alike ids a window shows; a later line that names one of them
decides it then. Ids and wire ids are two spaces (`Candidates`), so no block mixes them; a window's keys and names,
which mix them, split by space where they reach the blocks. -/

namespace Tazuna.Trace

open Tazuna.Ir

/-- A binding of the spec's ids and wire ids to the trace's names: ids to id names, wire ids to wire names. -/
structure Binding where
  ids : IdV → String
  wires : Nat → String
deriving Inhabited

def Binding.name (β : Binding) : Key → Name
  | .id x => .id (β.ids x)
  | .wire n => .wire (β.wires n)

/-- The name a binding gives a key, within the key's space. -/
def Binding.str (β : Binding) : Key → String
  | .id x => β.ids x
  | .wire n => β.wires n

theorem nodup_map_of_inj {α β : Type} {f : α → β} : {l : List α} → l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) →
    (l.map f).Nodup
  | [], _, _ => .nil
  | x :: l, h, hi => by
    simp only [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun a ha he => h.1 (by have := hi a (by simp [ha]) x (by simp) he; subst this; exact ha),
      nodup_map_of_inj h.2 fun a ha b hb => hi a (by simp [ha]) b (by simp [hb])⟩

/-- A list without repeats inside another of the same length without repeats holds the same items. -/
theorem perm_of_subset {α : Type} {a b : List α} (ha : a.Nodup) (hb : b.Nodup) (hs : a ⊆ b)
    (hl : a.length = b.length) : a.Perm b := by
  classical
  refine (List.perm_ext_iff_of_nodup ha hb).2 fun x => ⟨fun h => hs h, fun h => ?_⟩
  by_cases hx : x ∈ a
  · exact hx
  exfalso
  have : a ⊆ b.erase x := fun y hy => (List.mem_erase_of_ne (by rintro rfl; exact hx hy)).2 (hs hy)
  have := ha.length_le_of_subset this
  rw [List.length_erase_of_mem h] at this
  have : 0 < b.length := List.length_pos_of_mem h
  omega

abbrev Block (κ ν : Type) := List κ × List ν

/-- The bindings verify still holds possible in one space, whose keys are `κ` and names `ν`. -/
structure Cands (κ ν : Type) where
  blocks : List (Block κ ν) := []

namespace Cands

variable {κ ν : Type}

def keys (C : Cands κ ν) : List κ := C.blocks.flatMap (·.1)

def names (C : Cands κ ν) : List ν := C.blocks.flatMap (·.2)

/-- No key or name lies in two blocks or twice in one, and a block has as many keys as names. -/
structure Ok (C : Cands κ ν) : Prop where
  keys : C.keys.Nodup
  names : C.names.Nodup
  len : ∀ b ∈ C.blocks, b.1.length = b.2.length

/-- The binding `f` is one the blocks hold possible: each block's keys are its names. -/
def Has (f : κ → ν) (C : Cands κ ν) : Prop := ∀ b ∈ C.blocks, (b.1.map f).Perm b.2

variable {C : Cands κ ν} {f : κ → ν}

theorem perm_flatMap {bs : List (Block κ ν)} (h : ∀ b ∈ bs, (b.1.map f).Perm b.2) :
    ((bs.flatMap (·.1)).map f).Perm (bs.flatMap (·.2)) := by
  induction bs with
  | nil => exact .refl _
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.map_append]
    exact (h b (by simp)).append (ih fun b' hb' => h b' (by simp [hb']))

theorem Has.perm (h : C.Has f) : (C.keys.map f).Perm C.names := perm_flatMap h

theorem Has.inj (hC : C.Ok) (h : C.Has f) : ∀ a ∈ C.keys, ∀ b ∈ C.keys, f a = f b → a = b :=
  fun _ ha _ hb => nodup_map_inj ((h.perm).nodup_iff.2 hC.names) ha hb

theorem Has.mem (h : C.Has f) {k : κ} (hk : k ∈ C.keys) : f k ∈ C.names :=
  h.perm.mem_iff.1 (List.mem_map_of_mem hk)

theorem Has.congr {g : κ → ν} (hfg : ∀ k ∈ C.keys, f k = g k) (h : C.Has f) : C.Has g := fun b hb => by
  rw [← List.map_congr_left fun k hk => hfg k (List.mem_flatMap.2 ⟨b, hb, hk⟩)]; exact h b hb

end Cands

theorem mem_flatMap_unique {α γ : Type} {f : α → List γ} : {bs : List α} → (bs.flatMap f).Nodup →
    ∀ {b b' : α}, b ∈ bs → b' ∈ bs → ∀ {x : γ}, x ∈ f b → x ∈ f b' → b = b'
  | [], _, _, _, hb, _, _, _, _ => absurd hb (by simp)
  | c :: bs, h, b, b', hb, hb', x, hx, hx' => by
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨_, h2, h3⟩ := h
    have hin : ∀ {d}, d ∈ bs → x ∈ f d → x ∈ bs.flatMap f := fun hd hxd => List.mem_flatMap.2 ⟨_, hd, hxd⟩
    by_cases hbc : b = c <;> by_cases hbc' : b' = c
    · rw [hbc, hbc']
    · subst hbc; exact absurd rfl (h3 x hx x (hin ((List.mem_cons.1 hb').resolve_left hbc') hx'))
    · subst hbc'; exact absurd rfl (h3 x hx' x (hin ((List.mem_cons.1 hb).resolve_left hbc) hx))
    · exact mem_flatMap_unique h2 ((List.mem_cons.1 hb).resolve_left hbc) ((List.mem_cons.1 hb').resolve_left hbc')
        hx hx'

namespace Cands

variable {κ ν : Type} {C : Cands κ ν} {f : κ → ν}

theorem Ok.block_unique (hC : C.Ok) {b b' : Block κ ν} (hb : b ∈ C.blocks) (hb' : b' ∈ C.blocks) {k : κ}
    (hk : k ∈ b.1) (hk' : k ∈ b'.1) : b = b' :=
  mem_flatMap_unique hC.keys hb hb' hk hk'

theorem mem_keys {b : Block κ ν} (hb : b ∈ C.blocks) {k : κ} (hk : k ∈ b.1) : k ∈ C.keys :=
  List.mem_flatMap.2 ⟨b, hb, hk⟩

theorem mem_names {b : Block κ ν} (hb : b ∈ C.blocks) {s : ν} (hs : s ∈ b.2) : s ∈ C.names :=
  List.mem_flatMap.2 ⟨b, hb, hs⟩

variable [DecidableEq κ] [DecidableEq ν]

/-- The blocks with key `k` bound to name `s`: the block that holds them splits into the pair and the rest. -/
def narrow (C : Cands κ ν) (k : κ) (s : ν) : Cands κ ν :=
  ⟨C.blocks.flatMap fun b =>
    if b.1.contains k then ([k], [s]) :: if (b.1.erase k).isEmpty then [] else [(b.1.erase k, b.2.erase s)]
    else [b]⟩

/-- Binding a key to one of its block's names keeps the bindings that bind it so, and only those. -/
theorem narrow_has (hC : C.Ok) {b : Block κ ν} (hb : b ∈ C.blocks) {k : κ} {s : ν} (hk : k ∈ b.1) (hs : s ∈ b.2) :
    (C.narrow k s).Has f ↔ C.Has f ∧ f k = s := by
  have only : ∀ b' ∈ C.blocks, k ∈ b'.1 → b' = b := fun b' hb' hk' => hC.block_unique hb' hb hk' hk
  have hb1 : b.1.Perm (k :: b.1.erase k) := List.perm_cons_erase hk
  have hb2 : b.2.Perm (s :: b.2.erase s) := List.perm_cons_erase hs
  unfold Has narrow
  simp only [List.mem_flatMap]
  constructor
  · intro h
    have hks : f k = s := by
      have := h ([k], [s]) ⟨b, hb, by simp [hk]⟩
      simpa using this
    refine ⟨fun b' hb' => ?_, hks⟩
    by_cases hk' : k ∈ b'.1
    · obtain rfl := only b' hb' hk'
      have hrest : ((b'.1.erase k).map f).Perm (b'.2.erase s) := by
        by_cases he : (b'.1.erase k).isEmpty
        · have he' : b'.1.erase k = [] := List.isEmpty_iff.1 he
          have hl := hC.len b' hb'
          rw [hb1.length_eq, hb2.length_eq, he'] at hl
          simp only [List.length_cons, List.length_nil] at hl
          rw [he', List.eq_nil_of_length_eq_zero (show (b'.2.erase s).length = 0 by omega)]; simp
        · exact h (b'.1.erase k, b'.2.erase s) ⟨b', hb', by simp [hk', he]⟩
      exact (hb1.map f).trans (by rw [List.map_cons, hks]; exact (hrest.cons s).trans hb2.symm)
    · exact h b' ⟨b', hb', by simp [hk']⟩
  · rintro ⟨h, hks⟩ b'' ⟨b', hb', hm⟩
    split at hm
    · rename_i hk'
      obtain rfl := only b' hb' (by simpa using hk')
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · simp [hks]
      · split at hm
        · simp at hm
        · simp only [List.mem_singleton] at hm
          subst hm
          have := (hb1.map f).symm.trans ((h b' hb').trans hb2)
          rw [List.map_cons, hks] at this
          exact this.cons_inv
    · simp only [List.mem_singleton] at hm
      subst hm; exact h _ hb'

def inK (K : List κ) (b : Block κ ν) : List κ := b.1.filter (K.contains ·)
def outK (K : List κ) (b : Block κ ν) : List κ := b.1.filter (!K.contains ·)
def inN (N : List ν) (b : Block κ ν) : List ν := b.2.filter (N.contains ·)
def outN (N : List ν) (b : Block κ ν) : List ν := b.2.filter (!N.contains ·)

/-- The parts of a block one window fact `(K, N)` splits it into: its keys among `K` with its names among `N`, and the
rest; none if they cannot match. -/
def splitBy (K : List κ) (N : List ν) (b : Block κ ν) : Option (List (Block κ ν)) :=
  if (inK K b).length = (inN N b).length then some ([(inK K b, inN N b), (outK K b, outN N b)].filter (!·.1.isEmpty))
  else none

/-- The blocks narrowed by one window fact; none if it contradicts them. -/
def refine1 (C : Cands κ ν) (c : List κ × List ν) : Option (Cands κ ν) :=
  (C.blocks.mapM (splitBy c.1 c.2)).map fun bss => ⟨bss.flatten⟩

end Cands

theorem forall2_flatMap_perm {α γ δ : Type} {R : α → γ → Prop} {f : α → List δ} {g : γ → List δ}
    (hfg : ∀ a b, R a b → (g b).Perm (f a)) : {xs : List α} → {ys : List γ} → Forall2 R xs ys →
    (ys.flatMap g).Perm (xs.flatMap f)
  | [], [], _ => .refl _
  | _ :: _, _ :: _, ⟨h, hs⟩ => by
    simp only [List.flatMap_cons]; exact (hfg _ _ h).append (forall2_flatMap_perm hfg hs)
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem nodup_of_mem_flatMap {α γ : Type} {f : α → List γ} : {bs : List α} → (bs.flatMap f).Nodup →
    ∀ {b : α}, b ∈ bs → (f b).Nodup
  | [], _, _, hb => absurd hb (by simp)
  | c :: bs, h, b, hb => by
    rw [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h.1
    · exact nodup_of_mem_flatMap h.2.1 hb

theorem flatMap_flatten {α γ : Type} (f : α → List γ) : (xss : List (List α)) →
    xss.flatten.flatMap f = xss.flatMap fun xs => xs.flatMap f
  | [] => rfl
  | xs :: xss => by simp [List.flatMap_append, flatMap_flatten f xss]

namespace Cands

variable {κ ν : Type} {C : Cands κ ν} {f : κ → ν}

theorem Ok.nodup_block (hC : C.Ok) {b : Block κ ν} (hb : b ∈ C.blocks) : b.1.Nodup ∧ b.2.Nodup :=
  ⟨nodup_of_mem_flatMap hC.keys hb, nodup_of_mem_flatMap hC.names hb⟩

variable [DecidableEq κ] [DecidableEq ν]

theorem splitBy_spec {K : List κ} {N : List ν} {b : Block κ ν} {ps : List (Block κ ν)} (h : splitBy K N b = some ps)
    (hl : b.1.length = b.2.length) :
    (∀ p ∈ ps, p = (inK K b, inN N b) ∨ p = (outK K b, outN N b)) ∧
      ((inK K b, inN N b) ∈ ps ∨ inK K b = [] ∧ inN N b = []) ∧
      ((outK K b, outN N b) ∈ ps ∨ outK K b = [] ∧ outN N b = []) ∧
      (inK K b).length = (inN N b).length ∧ (outK K b).length = (outN N b).length := by
  unfold splitBy at h
  split at h
  · rename_i hin
    cases h
    have h1 := (List.filter_append_perm (K.contains ·) b.1).length_eq
    have h2 := (List.filter_append_perm (N.contains ·) b.2).length_eq
    rw [List.length_append] at h1 h2
    have hout : (outK K b).length = (outN N b).length := by
      simp only [inK, inN, outK, outN] at hin ⊢; omega
    refine ⟨fun p hp => ?_, ?_, ?_, hin, hout⟩
    · simp only [List.mem_filter, List.mem_cons, List.mem_nil_iff, or_false] at hp
      exact hp.1
    · by_cases he : inK K b = []
      · exact .inr ⟨he, List.eq_nil_of_length_eq_zero (by rw [← hin, he]; rfl)⟩
      · exact .inl (List.mem_filter.2 ⟨by simp, by simpa using he⟩)
    · by_cases he : outK K b = []
      · exact .inr ⟨he, List.eq_nil_of_length_eq_zero (by rw [← hout, he]; rfl)⟩
      · exact .inl (List.mem_filter.2 ⟨by simp, by simpa using he⟩)
  · cases h

theorem splitBy_flat {K : List κ} {N : List ν} {b : Block κ ν} {ps : List (Block κ ν)} (h : splitBy K N b = some ps)
    (hl : b.1.length = b.2.length) :
    ps.flatMap (·.1) = inK K b ++ outK K b ∧ ps.flatMap (·.2) = inN N b ++ outN N b := by
  obtain ⟨-, -, -, hin, hout⟩ := splitBy_spec h hl
  simp only [splitBy, hin, ↓reduceIte, Option.some.injEq] at h
  · subst h
    by_cases h1 : inK K b = [] <;> by_cases h2 : outK K b = []
    · have e1 := List.eq_nil_of_length_eq_zero (by rw [← hin, h1]; rfl : (inN N b).length = 0)
      have e2 := List.eq_nil_of_length_eq_zero (by rw [← hout, h2]; rfl : (outN N b).length = 0)
      simp [h1, h2, e1, e2]
    · have e1 := List.eq_nil_of_length_eq_zero (by rw [← hin, h1]; rfl : (inN N b).length = 0)
      simp [h1, h2, e1]
    · have e2 := List.eq_nil_of_length_eq_zero (by rw [← hout, h2]; rfl : (outN N b).length = 0)
      simp [h1, h2, e2]
    · simp [h1, h2]

/-- One window fact narrows the blocks exactly: the bindings left are those the blocks held possible that bind the
fact's keys to its names. -/
theorem refine1_has (hC : C.Ok) {K : List κ} {N : List ν} (hK : K.Nodup) (hN : N.Nodup) (hKs : K ⊆ C.keys)
    (hKN : K.length = N.length) {C' : Cands κ ν} (h : C.refine1 (K, N) = some C') :
    C'.Ok ∧ C'.keys.Perm C.keys ∧ C'.names.Perm C.names ∧ (C'.Has f ↔ C.Has f ∧ (K.map f).Perm N) := by
  unfold refine1 at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨bss, hm, rfl⟩ := h
  have hf := forall2_imp_mem (r' := fun b ps => splitBy K N b = some ps ∧ b ∈ C.blocks)
    (fun b hb _ _ h => ⟨h, hb⟩) (mapM_forall2 hm)
  have hkeys : (bss.flatten.flatMap (·.1)).Perm C.keys := by
    rw [flatMap_flatten]
    refine forall2_flatMap_perm (fun b ps ⟨h, hb⟩ => ?_) hf
    rw [(splitBy_flat h (hC.len b hb)).1]; exact List.filter_append_perm _ _
  have hnames : (bss.flatten.flatMap (·.2)).Perm C.names := by
    rw [flatMap_flatten]
    refine forall2_flatMap_perm (fun b ps ⟨h, hb⟩ => ?_) hf
    rw [(splitBy_flat h (hC.len b hb)).2]; exact List.filter_append_perm _ _
  have hmem : ∀ p, p ∈ bss.flatten ↔ ∃ b ∈ C.blocks, ∃ ps, splitBy K N b = some ps ∧ p ∈ ps := by
    intro p
    simp only [List.mem_flatten]
    constructor
    · rintro ⟨ps, hps, hp⟩
      obtain ⟨b, -, h, hb⟩ := forall2_mem_right hf ps hps
      exact ⟨b, hb, ps, h, hp⟩
    · rintro ⟨b, hb, ps, h, hp⟩
      obtain ⟨ps', hps', h', -⟩ := forall2_mem_left hf b hb
      rw [h] at h'; cases h'
      exact ⟨ps, hps', hp⟩
  have hok : (⟨bss.flatten⟩ : Cands κ ν).Ok := by
    refine ⟨hkeys.nodup_iff.2 hC.keys, hnames.nodup_iff.2 hC.names, fun p hp => ?_⟩
    obtain ⟨b, hb, ps, h, hp⟩ := (hmem p).1 hp
    obtain ⟨hps, -, -, hin, hout⟩ := splitBy_spec h (hC.len b hb)
    rcases hps p hp with rfl | rfl
    · exact hin
    · exact hout
  refine ⟨hok, hkeys, hnames, ?_⟩
  have hparts : Has f ⟨bss.flatten⟩ ↔
      ∀ b ∈ C.blocks, ((inK K b).map f).Perm (inN N b) ∧ ((outK K b).map f).Perm (outN N b) := by
    constructor
    · intro h b hb
      obtain ⟨ps, -, hs, -⟩ := forall2_mem_left hf b hb
      obtain ⟨-, hi, ho, -, -⟩ := splitBy_spec hs (hC.len b hb)
      have one : ∀ p, (p ∈ ps ∨ p.1 = [] ∧ p.2 = []) → (p.1.map f).Perm p.2 := by
        rintro p (hp | ⟨h1, h2⟩)
        · exact h p ((hmem p).2 ⟨b, hb, ps, hs, hp⟩)
        · rw [h1, h2]; exact .nil
      exact ⟨one _ hi, one _ ho⟩
    · intro h p hp
      obtain ⟨b, hb, ps, hs, hp⟩ := (hmem p).1 hp
      obtain ⟨hps, -, -, -, -⟩ := splitBy_spec hs (hC.len b hb)
      rcases hps p hp with rfl | rfl
      · exact (h b hb).1
      · exact (h b hb).2
  rw [hparts]
  constructor
  · intro h
    have hC' : C.Has f := fun b hb => by
      have := ((h b hb).1.append (h b hb).2)
      rw [← List.map_append] at this
      exact ((List.filter_append_perm _ _).map f).symm.trans (this.trans (List.filter_append_perm _ _))
    refine ⟨hC', perm_of_subset (nodup_map_of_inj hK fun a ha b hb => hC'.inj hC a (hKs ha) b (hKs hb)) ?_ ?_
      (by simp [hKN])⟩
    · exact hN
    · intro s hs
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs
      obtain ⟨b, hb, hkb⟩ := List.mem_flatMap.1 (hKs hk)
      have : k ∈ inK K b := List.mem_filter.2 ⟨hkb, by simpa using hk⟩
      have h2 := (List.mem_filter.1 ((h b hb).1.mem_iff.1 (List.mem_map_of_mem this))).2
      simpa using h2
  · rintro ⟨hC', hp⟩ b hb
    obtain ⟨ps, -, hs, -⟩ := forall2_mem_left hf b hb
    obtain ⟨-, -, -, hin, hout⟩ := splitBy_spec hs (hC.len b hb)
    have hbk := (hC.nodup_block hb).1
    have hbn := (hC.nodup_block hb).2
    have inj : ∀ a ∈ C.keys, ∀ c ∈ C.keys, f a = f c → a = c := hC'.inj hC
    have hkb : ∀ k ∈ b.1, k ∈ C.keys := fun k hk => mem_keys hb hk
    constructor
    · refine perm_of_subset (nodup_map_of_inj (List.filter_sublist.nodup hbk)
        fun a ha c hc => inj a (hkb a (List.mem_filter.1 ha).1) c (hkb c (List.mem_filter.1 hc).1))
        (List.filter_sublist.nodup hbn) ?_ (by simp [hin])
      intro s hs
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs
      obtain ⟨hk1, hk2⟩ := List.mem_filter.1 hk
      refine List.mem_filter.2 ⟨(hC' b hb).mem_iff.1 (List.mem_map_of_mem hk1), ?_⟩
      simpa using hp.mem_iff.1 (List.mem_map_of_mem (by simpa using hk2))
    · refine perm_of_subset (nodup_map_of_inj (List.filter_sublist.nodup hbk)
        fun a ha c hc => inj a (hkb a (List.mem_filter.1 ha).1) c (hkb c (List.mem_filter.1 hc).1))
        (List.filter_sublist.nodup hbn) ?_ (by simp [hout])
      intro s hs
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs
      obtain ⟨hk1, hk2⟩ := List.mem_filter.1 hk
      refine List.mem_filter.2 ⟨(hC' b hb).mem_iff.1 (List.mem_map_of_mem hk1), ?_⟩
      simp only [Bool.not_eq_true'] at hk2 ⊢
      cases hc : N.contains (f k)
      · rfl
      · obtain ⟨k', hk', he⟩ := List.mem_map.1 (hp.mem_iff.2 (by simpa using hc))
        have := inj k' (hKs hk') k (hkb k hk1) he
        subst this
        simp [hk'] at hk2

def blockOf (C : Cands κ ν) (k : κ) : Option (Block κ ν) := C.blocks.find? (·.1.contains k)

def blockOfName (C : Cands κ ν) (s : ν) : Option (Block κ ν) := C.blocks.find? (·.2.contains s)

/-- A key's skeleton label: its block's first key, the same for every key and name of the block. -/
def lab (C : Cands κ ν) (k : κ) : Option κ := (C.blockOf k).bind (·.1.head?)

def labName (C : Cands κ ν) (s : ν) : Option κ := (C.blockOfName s).bind (·.1.head?)

/-- Whether a label's block is undecided: two or more keys. -/
def undecided (C : Cands κ ν) : Option κ → Bool
  | some k => (C.blockOf k).any (2 ≤ ·.1.length)
  | none => false

/-- The names of an undecided key's block, which verify decides the key by. -/
def choices (C : Cands κ ν) (k : κ) : Option (List ν) :=
  (C.blockOf k).bind fun b => if 2 ≤ b.1.length then some b.2 else none

/-- The keys of an undecided name's block, which verify decides the name by. -/
def undecidedOf (C : Cands κ ν) (s : ν) : Option (List κ) :=
  (C.blockOfName s).bind fun b => if 2 ≤ b.1.length then some b.1 else none

/-- `k` is a key of an undecided block and `s` one of the block's names. -/
def Choice (C : Cands κ ν) (k : κ) (s : ν) : Prop := ∃ b ∈ C.blocks, k ∈ b.1 ∧ s ∈ b.2 ∧ 2 ≤ b.1.length

omit [DecidableEq κ] [DecidableEq ν] in
theorem Ok.block_unique_name (hC : C.Ok) {b b' : Block κ ν} (hb : b ∈ C.blocks) (hb' : b' ∈ C.blocks) {s : ν}
    (hs : s ∈ b.2) (hs' : s ∈ b'.2) : b = b' :=
  mem_flatMap_unique hC.names hb hb' hs hs'

omit [DecidableEq ν] in
theorem blockOf_eq (hC : C.Ok) {b : Block κ ν} (hb : b ∈ C.blocks) {k : κ} (hk : k ∈ b.1) : C.blockOf k = some b := by
  unfold blockOf
  cases h : C.blocks.find? (·.1.contains k) with
  | none => exact absurd (List.find?_eq_none.1 h b hb) (by simpa using hk)
  | some b' =>
    have := List.find?_some h
    exact congrArg some (hC.block_unique (List.mem_of_find?_eq_some h) hb (by simpa using this) hk)

omit [DecidableEq κ] in
theorem blockOfName_eq (hC : C.Ok) {b : Block κ ν} (hb : b ∈ C.blocks) {s : ν} (hs : s ∈ b.2) :
    C.blockOfName s = some b := by
  unfold blockOfName
  cases h : C.blocks.find? (·.2.contains s) with
  | none => exact absurd (List.find?_eq_none.1 h b hb) (by simpa using hs)
  | some b' =>
    have := List.find?_some h
    exact congrArg some (hC.block_unique_name (List.mem_of_find?_eq_some h) hb (by simpa using this) hs)

theorem eq_single {α : Type} {l : List α} {a : α} (hl : l.length ≤ 1) (ha : a ∈ l) : l = [a] := by
  match l, hl, ha with
  | [b], _, ha => rw [List.mem_singleton.1 ha]

omit [DecidableEq κ] [DecidableEq ν] in
theorem head_some {b : Block κ ν} {k : κ} (hk : k ∈ b.1) : ∃ k0, b.1.head? = some k0 := by
  cases e : b.1.head? with
  | none => simp at e; rw [e] at hk; simp at hk
  | some k0 => exact ⟨k0, rfl⟩

omit [DecidableEq ν] in
theorem lab_some (hC : C.Ok) {k : κ} (hk : k ∈ C.keys) : ∃ k0, C.lab k = some k0 := by
  obtain ⟨b, hb, hkb⟩ := List.mem_flatMap.1 hk
  obtain ⟨k0, hk0⟩ := head_some hkb
  exact ⟨k0, by simp only [lab, blockOf_eq hC hb hkb, Option.bind_some, hk0]⟩

/-- A binding the blocks hold possible keeps each key in its block. -/
theorem Has.lab (hC : C.Ok) (h : C.Has f) {k : κ} (hk : k ∈ C.keys) : C.labName (f k) = C.lab k := by
  obtain ⟨b, hb, hkb⟩ := List.mem_flatMap.1 hk
  simp only [Cands.lab, labName, blockOf_eq hC hb hkb, blockOfName_eq hC hb ((h b hb).mem_iff.1 (List.mem_map_of_mem hkb))]

/-- A binding the blocks hold possible binds a decided block's key to its name. -/
theorem Has.decided (hC : C.Ok) (h : C.Has f) {k : κ} {s : ν} (hk : k ∈ C.keys) (hs : s ∈ C.names)
    (hl : C.lab k = C.labName s) (hu : C.undecided (C.lab k) = false) : f k = s := by
  obtain ⟨b, hb, hkb⟩ := List.mem_flatMap.1 hk
  obtain ⟨b', hb', hsb⟩ := List.mem_flatMap.1 hs
  simp only [Cands.lab, labName, blockOf_eq hC hb hkb, blockOfName_eq hC hb' hsb, Option.bind_some] at hl hu
  obtain ⟨k0, hk0⟩ := head_some hkb
  rw [hk0] at hl hu
  have h0 : k0 ∈ b.1 := List.mem_of_mem_head? hk0
  have h0' : k0 ∈ b'.1 := List.mem_of_mem_head? hl.symm
  obtain rfl := hC.block_unique hb hb' h0 h0'
  simp only [undecided, blockOf_eq hC hb h0, Option.any_some, decide_eq_false_iff_not, Nat.not_le] at hu
  have e1 := eq_single (by omega) hkb
  have e2 := eq_single (by rw [← hC.len b hb]; omega) hsb
  have := h b hb
  rw [e1, e2] at this
  simpa using this

omit [DecidableEq ν] in
theorem choices_some {k : κ} {ns : List ν} (h : C.choices k = some ns) : ∀ s ∈ ns, C.Choice k s := by
  intro s hs
  simp only [choices, Option.bind_eq_some_iff] at h
  obtain ⟨b, hb, h⟩ := h
  split at h
  · cases h
    exact ⟨b, List.mem_of_find?_eq_some hb, by simpa using List.find?_some hb, hs, by assumption⟩
  · cases h

omit [DecidableEq ν] in
/-- A key whose label is undecided has its block's names to decide it by, one of them its name. -/
theorem choices_of_undecided (hC : C.Ok) (h : C.Has f) {k : κ} (hk : k ∈ C.keys)
    (hu : C.undecided (C.lab k) = true) : ∃ ns, C.choices k = some ns ∧ f k ∈ ns := by
  obtain ⟨b, hb, hkb⟩ := List.mem_flatMap.1 hk
  obtain ⟨k0, hk0⟩ := head_some hkb
  simp only [Cands.lab, blockOf_eq hC hb hkb, Option.bind_some, hk0, undecided,
    blockOf_eq hC hb (List.mem_of_mem_head? hk0), Option.any_some, decide_eq_true_eq] at hu
  exact ⟨b.2, by simp [choices, blockOf_eq hC hb hkb, hu], (h b hb).mem_iff.1 (List.mem_map_of_mem hkb)⟩

omit [DecidableEq κ] in
theorem undecidedOf_some {s : ν} {ks : List κ} (h : C.undecidedOf s = some ks) : ∀ k ∈ ks, C.Choice k s := by
  intro k hk
  simp only [undecidedOf, Option.bind_eq_some_iff] at h
  obtain ⟨b, hb, h⟩ := h
  split at h
  · cases h
    exact ⟨b, List.mem_of_find?_eq_some hb, hk, by simpa using List.find?_some hb, by assumption⟩
  · cases h

omit [DecidableEq κ] in
theorem undecidedOf_has (h : C.Has f) {s : ν} {ks : List κ} (hu : C.undecidedOf s = some ks) :
    ∃ k ∈ ks, f k = s := by
  simp only [undecidedOf, Option.bind_eq_some_iff] at hu
  obtain ⟨b, hb, hu⟩ := hu
  split at hu
  · cases hu
    exact List.mem_map.1 ((h b (List.mem_of_find?_eq_some hb)).mem_iff.2 (by simpa using List.find?_some hb))
  · cases hu

omit [DecidableEq κ] in
/-- A name of a decided block is the name of its one key. -/
theorem undecidedOf_none (hC : C.Ok) {s : ν} (h : C.undecidedOf s = none) (hsC : s ∈ C.names) :
    ∃ k, ([k], [s]) ∈ C.blocks := by
  obtain ⟨b, hb, hsb⟩ := List.mem_flatMap.1 hsC
  simp only [undecidedOf, blockOfName_eq hC hb hsb, Option.bind_some, ite_eq_right_iff, reduceCtorEq, imp_false,
    Nat.not_le] at h
  have hl := hC.len b hb
  have e2 := eq_single (by omega) hsb
  obtain ⟨k, hk⟩ : ∃ k, b.1 = [k] := by
    match e : b.1, hl with
    | [k], _ => exact ⟨k, rfl⟩
    | [], hl => rw [e2] at hl; simp at hl
    | _ :: _ :: _, _ => simp [e] at h; omega
  exact ⟨k, by rw [← hk, ← e2]; exact hb⟩

theorem parts_perm (hC : C.Ok) (h : C.Has f) {K : List κ} {N : List ν} (hKs : K ⊆ C.keys)
    (hp : (K.map f).Perm N) {b : Block κ ν} (hb : b ∈ C.blocks) :
    ((inK K b).map f).Perm (inN N b) ∧ ((outK K b).map f).Perm (outN N b) := by
  have inj := h.inj hC
  have hkb : ∀ k ∈ b.1, k ∈ C.keys := fun k hk => mem_keys hb hk
  have nd : ∀ {p : κ → Bool}, ((b.1.filter p).map f).Nodup := fun {p} =>
    nodup_map_of_inj (List.filter_sublist.nodup (hC.nodup_block hb).1)
      fun a ha c hc => inj a (hkb a (List.mem_filter.1 ha).1) c (hkb c (List.mem_filter.1 hc).1)
  have ndn : ∀ {p : ν → Bool}, (b.2.filter p).Nodup := fun {p} => List.filter_sublist.nodup (hC.nodup_block hb).2
  have back : ∀ s ∈ b.2, ∃ k ∈ b.1, f k = s := fun s hs => List.mem_map.1 ((h b hb).mem_iff.2 hs)
  have inK_iff : ∀ k ∈ b.1, (k ∈ K ↔ f k ∈ N) := fun k hk => ⟨fun hK => hp.mem_iff.1 (List.mem_map_of_mem hK),
    fun hN => by obtain ⟨k', hk', he⟩ := List.mem_map.1 (hp.mem_iff.2 hN); exact inj k' (hKs hk') k (hkb k hk) he ▸ hk'⟩
  refine ⟨(List.perm_ext_iff_of_nodup nd ndn).2 fun s => ⟨fun hs => ?_, fun hs => ?_⟩,
    (List.perm_ext_iff_of_nodup nd ndn).2 fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs
    obtain ⟨hk1, hk2⟩ := List.mem_filter.1 hk
    exact List.mem_filter.2 ⟨(h b hb).mem_iff.1 (List.mem_map_of_mem hk1), by
      simpa using (inK_iff k hk1).1 (by simpa using hk2)⟩
  · obtain ⟨hs1, hs2⟩ := List.mem_filter.1 hs
    obtain ⟨k, hk, rfl⟩ := back s hs1
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨hk, by simpa using (inK_iff k hk).2 (by simpa using hs2)⟩)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs
    obtain ⟨hk1, hk2⟩ := List.mem_filter.1 hk
    refine List.mem_filter.2 ⟨(h b hb).mem_iff.1 (List.mem_map_of_mem hk1), ?_⟩
    have : ¬ k ∈ K := by simpa using hk2
    simpa [inK_iff k hk1] using this
  · obtain ⟨hs1, hs2⟩ := List.mem_filter.1 hs
    obtain ⟨k, hk, rfl⟩ := back s hs1
    have : ¬ f k ∈ N := by simpa using hs2
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨hk, by simpa [inK_iff k hk] using this⟩)

end Cands

theorem mapM_some {α γ : Type} {f : α → Option γ} : (xs : List α) → (∀ x ∈ xs, ∃ y, f x = some y) →
    ∃ ys, xs.mapM f = some ys
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨ys, hys⟩ := mapM_some xs fun x' hx' => h x' (by simp [hx'])
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]⟩

theorem sum_le {α : Type} {f g : α → Nat} : (l : List α) → (∀ x ∈ l, g x ≤ f x) → (l.map g).sum ≤ (l.map f).sum
  | [], _ => by simp
  | y :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have := h y (by simp); have := sum_le l fun x hx => h x (by simp [hx]); omega

theorem sum_lt {α : Type} {f g : α → Nat} : (l : List α) → (∀ x ∈ l, g x ≤ f x) → (∃ x ∈ l, g x < f x) →
    (l.map g).sum < (l.map f).sum
  | [], _, ⟨_, hx, _⟩ => absurd hx (by simp)
  | y :: l, hle, ⟨x, hx, hlt⟩ => by
    simp only [List.map_cons, List.sum_cons]
    by_cases hxy : x = y
    · subst hxy; have := sum_le l fun w hw => hle w (by simp [hw]); omega
    · have := sum_lt l (fun w hw => hle w (by simp [hw])) ⟨x, (List.mem_cons.1 hx).resolve_left hxy, hlt⟩
      have := hle y (by simp); omega

theorem sum_flatMap {α γ : Type} (T : α → List γ) (w : γ → Nat) : (l : List α) →
    ((l.flatMap T).map w).sum = (l.map fun b => ((T b).map w).sum).sum
  | [] => rfl
  | x :: l => by simp [List.flatMap_cons, List.sum_append, sum_flatMap T w l]

/-- Items without repeats, in order of their last appearance. -/
def nub {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ nub xs then nub xs else x :: nub xs

theorem mem_nub {α : Type} [DecidableEq α] {a : α} : {l : List α} → (a ∈ nub l ↔ a ∈ l)
  | [] => Iff.rfl
  | x :: xs => by
    unfold nub; split
    · rename_i h; rw [mem_nub]; constructor
      · exact fun ha => List.mem_cons_of_mem _ ha
      · intro ha; rcases List.mem_cons.1 ha with rfl | ha
        · exact mem_nub.1 h
        · exact ha
    · simp [mem_nub]

theorem nodup_nub {α : Type} [DecidableEq α] : (l : List α) → (nub l).Nodup
  | [] => .nil
  | x :: xs => by
    unfold nub; split
    · exact nodup_nub xs
    · rename_i h; exact List.nodup_cons.2 ⟨h, nodup_nub xs⟩

theorem flatMap_perm {α γ : Type} {f g : α → List γ} : (l : List α) → (∀ x ∈ l, (f x).Perm (g x)) →
    (l.flatMap f).Perm (l.flatMap g)
  | [], _ => .refl _
  | x :: l, h => by
    simp only [List.flatMap_cons]
    exact (h x (by simp)).append (flatMap_perm l fun y hy => h y (by simp [hy]))

theorem flatMap_eq {α γ : Type} {f g : α → List γ} : (l : List α) → (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by simp only [List.flatMap_cons, h x (by simp), flatMap_eq l fun y hy => h y (by simp [hy])]

theorem lookup_of_mem {α γ : Type} [BEq α] [LawfulBEq α] : {L : List (α × γ)} → (L.map Prod.fst).Nodup →
    ∀ {a : α} {c : γ}, (a, c) ∈ L → L.lookup a = some c
  | [], _, _, _, h => absurd h (by simp)
  | (a', c') :: L, hn, a, c, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 h with e | h
    · cases e; simp
    · have : a ≠ a' := fun e => hn.1 ⟨(a, c), h, e⟩
      simp only [List.lookup_cons, beq_eq_false_iff_ne.2 this]
      exact lookup_of_mem hn.2 h

theorem map_fst_zip {α γ : Type} : (as : List α) → (cs : List γ) → as.length = cs.length →
    (as.zip cs).map Prod.fst = as ∧ (as.zip cs).map Prod.snd = cs
  | [], [], _ => ⟨rfl, rfl⟩
  | a :: as, c :: cs, h => by
    obtain ⟨h1, h2⟩ := map_fst_zip as cs (by simpa using h); simp [h1, h2]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

namespace Cands

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {C : Cands κ ν} {f : κ → ν}

/-- How undecided the blocks are: the keys of blocks with two or more. Deciding a key lowers it. -/
def weight (C : Cands κ ν) : Nat := (C.blocks.map fun b => if 2 ≤ b.1.length then b.1.length else 0).sum

/-- Deciding a key of an undecided block lowers the weight. -/
theorem narrow_lt {k : κ} {s : ν} (hc : C.Choice k s) : (C.narrow k s).weight < C.weight := by
  obtain ⟨b, hb, hk, -, h2⟩ := hc
  let w : Block κ ν → Nat := fun b => if 2 ≤ b.1.length then b.1.length else 0
  let T : Block κ ν → List (Block κ ν) := fun b =>
    if b.1.contains k then ([k], [s]) :: if (b.1.erase k).isEmpty then [] else [(b.1.erase k, b.2.erase s)]
    else [b]
  have hT : ∀ x, ((T x).map w).sum ≤ w x ∧ (k ∈ x.1 → 2 ≤ x.1.length → ((T x).map w).sum < w x) := by
    intro x
    by_cases hx : k ∈ x.1
    · have hl := List.length_erase_of_mem hx
      have hpos : 1 ≤ x.1.length := List.length_pos_of_mem hx
      have hw1 : w ([k], [s]) = 0 := by simp [w]
      have hwr : w (x.1.erase k, x.2.erase s) ≤ x.1.length - 1 := by
        simp only [w, hl]; split <;> omega
      have hsum : ((T x).map w).sum ≤ x.1.length - 1 := by
        simp only [T, show x.1.contains k = true by simpa using hx, ↓reduceIte]
        split
        · simp [hw1]
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hw1]; omega
      have hwx : 2 ≤ x.1.length → w x = x.1.length := fun h => by simp [w, h]
      refine ⟨?_, fun _ h => by rw [hwx h]; omega⟩
      by_cases h : 2 ≤ x.1.length
      · rw [hwx h]; omega
      · have : x.1.length - 1 = 0 := by omega
        omega
    · simp only [T, show x.1.contains k = false by simpa using hx]
      exact ⟨by simp, fun h => absurd h hx⟩
  have e : (C.narrow k s).weight = (C.blocks.map fun b => ((T b).map w).sum).sum := by
    simp only [weight, narrow]; exact sum_flatMap T w C.blocks
  rw [e]
  exact sum_lt _ (fun x _ => (hT x).1) ⟨b, hb, (hT b).2 hk h2⟩

def newKeys (C : Cands κ ν) (ks : List κ) : List κ := nub (ks.filter (!C.keys.contains ·))

def newNames (C : Cands κ ν) (ns : List ν) : List ν := nub (ns.filter (!C.names.contains ·))

/-- The blocks with a block of a window's new keys and new names: keys the window shows that no block holds, and names
its trace lines hold that no block holds. None if the counts differ, as no one-to-one binding can then read the
window. -/
def addNew (C : Cands κ ν) (ks : List κ) (ns : List ν) : Option (Cands κ ν) :=
  if (C.newKeys ks).length = (C.newNames ns).length then
    some ⟨C.blocks ++ if (C.newKeys ks).isEmpty then [] else [(C.newKeys ks, C.newNames ns)]⟩
  else none

omit [DecidableEq ν] in
theorem mem_newKeys {ks : List κ} {k : κ} : k ∈ C.newKeys ks ↔ k ∈ ks ∧ k ∉ C.keys := by
  simp [newKeys, mem_nub]

omit [DecidableEq κ] in
theorem mem_newNames {ns : List ν} {s : ν} : s ∈ C.newNames ns ↔ s ∈ ns ∧ s ∉ C.names := by
  simp [newNames, mem_nub]

theorem addNew_ok (hC : C.Ok) {ks : List κ} {ns : List ν} {C' : Cands κ ν} (h : C.addNew ks ns = some C') :
    C'.Ok ∧ (∀ k, k ∈ C'.keys ↔ k ∈ C.keys ∨ k ∈ ks) ∧
      (∀ s, s ∈ C'.names ↔ s ∈ C.names ∨ s ∈ ns) ∧ (C'.Has f → C.Has f) := by
  unfold addNew at h
  split at h
  · rename_i hl
    cases h
    have e : (C.newKeys ks).isEmpty = true → C.newKeys ks = [] ∧ C.newNames ns = [] := fun he => by
      have := List.isEmpty_iff.1 he; rw [this] at hl; exact ⟨this, List.eq_nil_of_length_eq_zero hl.symm⟩
    have hkeys : Cands.keys ⟨C.blocks ++ if (C.newKeys ks).isEmpty then [] else [(C.newKeys ks, C.newNames ns)]⟩ =
        C.keys ++ C.newKeys ks := by
      cases he : (C.newKeys ks).isEmpty
      · simp [keys]
      · simp [keys, (e he).1]
    have hnames : Cands.names ⟨C.blocks ++ if (C.newKeys ks).isEmpty then [] else [(C.newKeys ks, C.newNames ns)]⟩ =
        C.names ++ C.newNames ns := by
      cases he : (C.newKeys ks).isEmpty
      · simp [names]
      · simp [names, (e he).2]
    refine ⟨⟨?_, ?_, fun b hb => ?_⟩, fun k => ?_, fun s => ?_, fun h b hb => h b (List.mem_append_left _ hb)⟩
    · rw [hkeys, List.nodup_append]
      exact ⟨hC.keys, nodup_nub _, fun a ha b hb e => by subst e; exact (mem_newKeys.1 hb).2 ha⟩
    · rw [hnames, List.nodup_append]
      exact ⟨hC.names, nodup_nub _, fun a ha b hb e => by subst e; exact (mem_newNames.1 hb).2 ha⟩
    · rcases List.mem_append.1 hb with hb | hb
      · exact hC.len b hb
      · split at hb
        · simp at hb
        · simp only [List.mem_singleton] at hb; subst hb; exact hl
    · rw [hkeys, List.mem_append, mem_newKeys]
      by_cases hc : k ∈ C.keys <;> simp [hc]
    · rw [hnames, List.mem_append, mem_newNames]
      by_cases hc : s ∈ C.names <;> simp [hc]
  · cases h

/-- Where a binding the blocks hold possible binds the window's new keys one to one onto its new names, the new blocks
hold it possible. -/
theorem addNew_complete (h : C.Has f) {ks : List κ} {ns : List ν}
    (hinj : ∀ a ∈ C.keys ++ ks, ∀ b ∈ C.keys ++ ks, f a = f b → a = b) (hks : ∀ k ∈ ks, f k ∈ ns)
    (hns : ∀ s ∈ ns, ∃ k ∈ C.keys ++ ks, f k = s) :
    ∃ C', C.addNew ks ns = some C' ∧ C'.Has f := by
  have part : ((C.newKeys ks).map f).Perm (C.newNames ns) := by
    refine (List.perm_ext_iff_of_nodup (nodup_map_of_inj (nodup_nub _)
      fun a ha b hb => hinj a ?_ b ?_) (nodup_nub _)).2 fun s => ⟨fun hs => ?_, fun hs => ?_⟩
    · exact List.mem_append_right _ (mem_newKeys.1 ha).1
    · exact List.mem_append_right _ (mem_newKeys.1 hb).1
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs
      obtain ⟨hk3, hk4⟩ := mem_newKeys.1 hk
      refine mem_newNames.2 ⟨hks k hk3, fun hn => hk4 ?_⟩
      obtain ⟨k', hk', he⟩ := List.mem_map.1 (h.perm.mem_iff.2 hn)
      exact hinj k' (List.mem_append_left _ hk') k (List.mem_append_right _ hk3) he ▸ hk'
    · obtain ⟨hs3, hs4⟩ := mem_newNames.1 hs
      obtain ⟨k, hk, rfl⟩ := hns s hs3
      have hkC : k ∉ C.keys := fun hc => hs4 (h.mem hc)
      exact List.mem_map_of_mem (mem_newKeys.2 ⟨(List.mem_append.1 hk).resolve_left hkC, hkC⟩)
  have hl : (C.newKeys ks).length = (C.newNames ns).length := by simpa using part.length_eq
  refine ⟨⟨C.blocks ++ if (C.newKeys ks).isEmpty then [] else [(C.newKeys ks, C.newNames ns)]⟩,
    by unfold addNew; simp only [hl, ↓reduceIte], fun b hb => ?_⟩
  rcases List.mem_append.1 hb with hb | hb
  · exact h b hb
  · split at hb
    · simp at hb
    · simp only [List.mem_singleton] at hb; subst hb; exact part

/-- Deciding a key keeps the keys and names, and the blocks' form. -/
theorem narrow_ok (hC : C.Ok) {k : κ} {s : ν} (hc : C.Choice k s) :
    (C.narrow k s).Ok ∧ (C.narrow k s).keys.Perm C.keys ∧ (C.narrow k s).names.Perm C.names := by
  obtain ⟨b, hb, hk, hs, -⟩ := hc
  have only : ∀ b' ∈ C.blocks, k ∈ b'.1 → b' = b := fun b' hb' hk' => hC.block_unique hb' hb hk' hk
  have hb1 : b.1.Perm (k :: b.1.erase k) := List.perm_cons_erase hk
  have hb2 : b.2.Perm (s :: b.2.erase s) := List.perm_cons_erase hs
  have hl := hC.len b hb
  have hle : (b.1.erase k).length = (b.2.erase s).length := by
    rw [List.length_erase_of_mem hk, List.length_erase_of_mem hs, hl]
  have T : ∀ b' ∈ C.blocks, ∀ p ∈ (if b'.1.contains k then ([k], [s]) ::
      if (b'.1.erase k).isEmpty then [] else [(b'.1.erase k, b'.2.erase s)] else [b']),
      p.1.length = p.2.length := by
    intro b' hb' p hp
    split at hp
    · obtain rfl := only b' hb' (by simpa using ‹b'.1.contains k = true›)
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · rfl
      · split at hp
        · simp at hp
        · simp only [List.mem_singleton] at hp; subst hp; exact hle
    · simp only [List.mem_singleton] at hp; subst hp
      exact hC.len p hb'
  have flat : ∀ b' ∈ C.blocks, ((if b'.1.contains k then ([k], [s]) ::
      if (b'.1.erase k).isEmpty then [] else [(b'.1.erase k, b'.2.erase s)] else [b']).flatMap (·.1)).Perm b'.1 ∧
      ((if b'.1.contains k then ([k], [s]) ::
      if (b'.1.erase k).isEmpty then [] else [(b'.1.erase k, b'.2.erase s)] else [b']).flatMap (·.2)).Perm b'.2 := by
    intro b' hb'
    split
    · rename_i hc
      obtain rfl := only b' hb' (by simpa using hc)
      split
      · rename_i he
        have e1 : b'.1.erase k = [] := List.isEmpty_iff.1 he
        have e2 : b'.2.erase s = [] := List.eq_nil_of_length_eq_zero (by rw [← hle, e1]; rfl)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact ⟨by rw [← e1]; exact hb1.symm, by rw [← e2]; exact hb2.symm⟩
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.singleton_append]
        exact ⟨hb1.symm, hb2.symm⟩
    · simp
  have hkeys : (C.narrow k s).keys.Perm C.keys := by
    simp only [keys, narrow, List.flatMap_assoc]; exact flatMap_perm _ fun b' hb' => (flat b' hb').1
  have hnames : (C.narrow k s).names.Perm C.names := by
    simp only [names, narrow, List.flatMap_assoc]; exact flatMap_perm _ fun b' hb' => (flat b' hb').2
  refine ⟨⟨hkeys.nodup_iff.2 hC.keys, hnames.nodup_iff.2 hC.names, fun p hp => ?_⟩, hkeys, hnames⟩
  simp only [narrow, List.mem_flatMap] at hp
  obtain ⟨b', hb', hp⟩ := hp
  exact T b' hb' p hp

omit [DecidableEq κ] [DecidableEq ν] in
/-- Blocks in form hold some binding possible: each block's keys to its names in order. -/
theorem Ok.exists_has [Inhabited ν] (hC : C.Ok) : ∃ f : κ → ν, C.Has f := by
  classical
  let L := C.blocks.flatMap fun b => b.1.zip b.2
  have hL : L.map Prod.fst = C.keys := by
    simp only [L, List.map_flatMap]
    exact flatMap_eq _ fun b hb => (map_fst_zip b.1 b.2 (hC.len b hb)).1
  let g : κ → ν := fun k => match L.lookup k with
    | some s => s
    | none => default
  refine ⟨g, fun b hb => ?_⟩
  obtain ⟨h1, h2⟩ := map_fst_zip b.1 b.2 (hC.len b hb)
  have : b.1.map g = (b.1.zip b.2).map Prod.snd := by
    conv => lhs; rw [← h1]
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    have hpL : p ∈ L := List.mem_flatMap.2 ⟨b, hb, hp⟩
    simp only [Function.comp, g, lookup_of_mem (hL ▸ hC.keys) (show (p.1, p.2) ∈ L from hpL)]
  rw [this, h2]

end Cands

/-- The bindings verify still holds possible: the ids' blocks and the wire ids' blocks. -/
structure Candidates where
  ids : Cands IdV String := {}
  wires : Cands Nat String := {}

theorem Binding.ids_name (β : Binding) (K : List Key) : Name.ids (K.map β.name) = (Key.ids K).map β.ids := by
  induction K with
  | nil => rfl
  | cons k K ih => cases k <;> simp [Name.ids, Key.ids, Binding.name] at ih ⊢ <;> exact ih

theorem Binding.wires_name (β : Binding) (K : List Key) : Name.wires (K.map β.name) = (Key.wires K).map β.wires := by
  induction K with
  | nil => rfl
  | cons k K ih => cases k <;> simp [Name.wires, Key.wires, Binding.name] at ih ⊢ <;> exact ih

/-- A binding binds keys to names exactly when it does so space by space. -/
theorem Binding.perm_iff (β : Binding) (K : List Key) (N : List Name) : (K.map β.name).Perm N ↔
    ((Key.ids K).map β.ids).Perm (Name.ids N) ∧ ((Key.wires K).map β.wires).Perm (Name.wires N) := by
  constructor
  · intro h
    exact ⟨β.ids_name K ▸ h.filterMap _, β.wires_name K ▸ h.filterMap _⟩
  · rintro ⟨hi, hw⟩
    refine ((Key.perm_split K).map β.name).trans (List.Perm.trans ?_ (Name.perm_split N).symm)
    rw [List.map_append, List.map_map, List.map_map]
    have hi' : ((Key.ids K).map fun x => Name.id (β.ids x)).Perm ((Name.ids N).map .id) := by
      simpa [Function.comp_def] using hi.map Name.id
    have hw' : ((Key.wires K).map fun n => Name.wire (β.wires n)).Perm ((Name.wires N).map .wire) := by
      simpa [Function.comp_def] using hw.map Name.wire
    simpa [Function.comp_def, Binding.name] using hi'.append hw'

namespace Candidates

variable {C : Candidates} {β : Binding}

def keys (C : Candidates) : List Key := C.ids.keys.map .id ++ C.wires.keys.map .wire

def names (C : Candidates) : List Name := C.ids.names.map .id ++ C.wires.names.map .wire

@[simp] theorem mem_keys_id {x : IdV} : Key.id x ∈ C.keys ↔ x ∈ C.ids.keys := by simp [keys]

@[simp] theorem mem_keys_wire {n : Nat} : Key.wire n ∈ C.keys ↔ n ∈ C.wires.keys := by simp [keys]

@[simp] theorem mem_names_id {s : String} : Name.id s ∈ C.names ↔ s ∈ C.ids.names := by simp [names]

@[simp] theorem mem_names_wire {s : String} : Name.wire s ∈ C.names ↔ s ∈ C.wires.names := by simp [names]

structure Ok (C : Candidates) : Prop where
  ids : C.ids.Ok
  wires : C.wires.Ok

def Has (β : Binding) (C : Candidates) : Prop := C.ids.Has β.ids ∧ C.wires.Has β.wires

theorem keys_perm {C' : Candidates} (hi : C'.ids.keys.Perm C.ids.keys) (hw : C'.wires.keys.Perm C.wires.keys) :
    C'.keys.Perm C.keys := (hi.map _).append (hw.map _)

theorem names_perm {C' : Candidates} (hi : C'.ids.names.Perm C.ids.names)
    (hw : C'.wires.names.Perm C.wires.names) : C'.names.Perm C.names := (hi.map _).append (hw.map _)

theorem Has.inj (hC : C.Ok) (h : C.Has β) : ∀ a ∈ C.keys, ∀ b ∈ C.keys, β.name a = β.name b → a = b
  | .id x, ha, .id y, hb, he => by
    simp only [Binding.name, Name.id.injEq] at he
    rw [h.1.inj hC.ids x (by simpa using ha) y (by simpa using hb) he]
  | .wire n, ha, .wire m, hb, he => by
    simp only [Binding.name, Name.wire.injEq] at he
    rw [h.2.inj hC.wires n (by simpa using ha) m (by simpa using hb) he]
  | .id _, _, .wire _, _, he | .wire _, _, .id _, _, he => by simp [Binding.name] at he

theorem Has.congr {β' : Binding} (hβ : ∀ k ∈ C.keys, β.name k = β'.name k) (h : C.Has β) : C.Has β' :=
  ⟨h.1.congr fun x hx => by simpa [Binding.name] using hβ (.id x) (by simpa using hx),
    h.2.congr fun n hn => by simpa [Binding.name] using hβ (.wire n) (by simpa using hn)⟩

/-- The blocks with key `k` bound to the name `s` of its space. -/
def narrow (C : Candidates) : Key → String → Candidates
  | .id x, s => { C with ids := C.ids.narrow x s }
  | .wire n, s => { C with wires := C.wires.narrow n s }

/-- `k` is a key of an undecided block and `s` one of the block's names. -/
def Choice (C : Candidates) : Key → String → Prop
  | .id x, s => C.ids.Choice x s
  | .wire n, s => C.wires.Choice n s

theorem narrow_has (hC : C.Ok) : ∀ {k : Key} {s : String}, C.Choice k s →
    ((C.narrow k s).Has β ↔ C.Has β ∧ β.str k = s)
  | .id _, _, hc => by
    obtain ⟨_, hb, hk, hs, -⟩ := hc
    simp only [Has, narrow, Cands.narrow_has hC.ids hb hk hs, Binding.str, and_right_comm]
  | .wire _, _, hc => by
    obtain ⟨_, hb, hk, hs, -⟩ := hc
    simp only [Has, narrow, Cands.narrow_has hC.wires hb hk hs, Binding.str, and_assoc]

theorem narrow_ok (hC : C.Ok) : ∀ {k : Key} {s : String}, C.Choice k s →
    (C.narrow k s).Ok ∧ (C.narrow k s).keys.Perm C.keys ∧ (C.narrow k s).names.Perm C.names
  | .id _, _, hc => by
    obtain ⟨a, b, c⟩ := Cands.narrow_ok hC.ids hc
    exact ⟨⟨a, hC.wires⟩, keys_perm b (.refl _), names_perm c (.refl _)⟩
  | .wire _, _, hc => by
    obtain ⟨a, b, c⟩ := Cands.narrow_ok hC.wires hc
    exact ⟨⟨hC.ids, a⟩, keys_perm (.refl _) b, names_perm (.refl _) c⟩

def weight (C : Candidates) : Nat := C.ids.weight + C.wires.weight

theorem narrow_lt : ∀ {k : Key} {s : String}, C.Choice k s → (C.narrow k s).weight < C.weight
  | .id _, _, hc => by have := Cands.narrow_lt hc; simp only [weight, narrow]; omega
  | .wire _, _, hc => by have := Cands.narrow_lt hc; simp only [weight, narrow]; omega

/-- The blocks narrowed by one window fact, its keys and names split by space; none if it contradicts them. -/
def refine1 (C : Candidates) (c : List Key × List Name) : Option Candidates :=
  if (Key.ids c.1).length = (Name.ids c.2).length ∧ (Key.wires c.1).length = (Name.wires c.2).length then do
    pure ⟨← C.ids.refine1 (Key.ids c.1, Name.ids c.2), ← C.wires.refine1 (Key.wires c.1, Name.wires c.2)⟩
  else none

/-- The blocks narrowed by every fact a window gave; none if they contradict the blocks. -/
def refineBy (C : Candidates) (cs : Cons) : Option Candidates := cs.foldlM refine1 C

theorem refine1_has (hC : C.Ok) {K : List Key} {N : List Name} (hK : K.Nodup) (hN : N.Nodup) (hKs : K ⊆ C.keys)
    {C' : Candidates} (h : C.refine1 (K, N) = some C') :
    C'.Ok ∧ C'.keys.Perm C.keys ∧ C'.names.Perm C.names ∧ (C'.Has β ↔ C.Has β ∧ (K.map β.name).Perm N) := by
  unfold refine1 at h
  split at h
  · rename_i hl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨I, hI, W, hW, rfl⟩ := h
    obtain ⟨i1, i2, i3, i4⟩ := Cands.refine1_has (f := β.ids) hC.ids
      (List.Pairwise.filterMap _ (fun a a' hne _ ha _ ha' e => hne (by cases a <;> cases a' <;> simp_all)) hK)
      (List.Pairwise.filterMap _ (fun a a' hne _ ha _ ha' e => hne (by cases a <;> cases a' <;> simp_all)) hN)
      (fun x hx => by simpa using hKs (Key.mem_ids.1 hx)) hl.1 hI
    obtain ⟨w1, w2, w3, w4⟩ := Cands.refine1_has (f := β.wires) hC.wires
      (List.Pairwise.filterMap _ (fun a a' hne _ ha _ ha' e => hne (by cases a <;> cases a' <;> simp_all)) hK)
      (List.Pairwise.filterMap _ (fun a a' hne _ ha _ ha' e => hne (by cases a <;> cases a' <;> simp_all)) hN)
      (fun x hx => by simpa using hKs (Key.mem_wires.1 hx)) hl.2 hW
    refine ⟨⟨i1, w1⟩, keys_perm i2 w2, names_perm i3 w3, ?_⟩
    simp only [Has, i4, w4, β.perm_iff]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
  · cases h

/-- Every fact of a window narrows the blocks exactly. -/
theorem refineBy_has : (cs : Cons) → {C C' : Candidates} → C.Ok →
    (∀ c ∈ cs, c.1.Nodup ∧ c.2.Nodup ∧ c.1 ⊆ C.keys) → C.refineBy cs = some C' →
    C'.Ok ∧ C'.keys.Perm C.keys ∧ C'.names.Perm C.names ∧ (C'.Has β ↔ C.Has β ∧ ∀ c ∈ cs, (c.1.map β.name).Perm c.2)
  | [], C, C', hC, _, h => by
    simp only [refineBy, List.foldlM_nil, pure, Option.some.injEq] at h; subst h
    exact ⟨hC, .refl _, .refl _, by simp⟩
  | c :: cs, C, C', hC, hcs, h => by
    simp only [refineBy, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨C1, h1, h2⟩ := h
    obtain ⟨hn1, hn2, hs⟩ := hcs c (by simp)
    obtain ⟨hok1, hk1, hnm1, hhas1⟩ := refine1_has (β := β) hC hn1 hn2 hs h1
    obtain ⟨hok, hk, hnm, hhas⟩ := refineBy_has cs hok1 (fun c' hc' => by
      obtain ⟨a, b, c⟩ := hcs c' (by simp [hc'])
      exact ⟨a, b, fun k hk => hk1.symm.mem_iff.1 (c hk)⟩) h2
    refine ⟨hok, hk.trans hk1, hnm.trans hnm1, ?_⟩
    rw [hhas, hhas1, List.forall_mem_cons]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- Where some binding the blocks hold possible meets every fact, narrowing by them succeeds. -/
theorem refineBy_some : (cs : Cons) → {C : Candidates} → C.Ok →
    (∀ c ∈ cs, c.1.Nodup ∧ c.2.Nodup ∧ c.1 ⊆ C.keys) → C.Has β →
    (∀ c ∈ cs, (c.1.map β.name).Perm c.2) → ∃ C', C.refineBy cs = some C'
  | [], C, _, _, _, _ => ⟨C, rfl⟩
  | c :: cs, C, hC, hcs, h, hp => by
    obtain ⟨hn1, hn2, hs⟩ := hcs c (by simp)
    obtain ⟨hpi, hpw⟩ := (β.perm_iff c.1 c.2).1 (hp c (by simp))
    have some1 : ∀ {κ : Type} [DecidableEq κ] {D : Cands κ String} {g : κ → String} {K : List κ} {N : List String},
        D.Ok → D.Has g → K ⊆ D.keys → (K.map g).Perm N → ∃ D', D.refine1 (K, N) = some D' := by
      intro κ _ D g K N hD hg hKs hp
      obtain ⟨bss, hbss⟩ := mapM_some (f := Cands.splitBy K N) D.blocks fun b hb => by
        have := Cands.parts_perm hD hg hKs hp hb
        have hl' : (Cands.inK K b).length = (Cands.inN N b).length := by simpa using this.1.length_eq
        unfold Cands.splitBy; split
        · exact ⟨_, rfl⟩
        · contradiction
      exact ⟨⟨bss.flatten⟩, by simp only [Cands.refine1, hbss, Option.map_some]⟩
    obtain ⟨I, hI⟩ := some1 hC.ids h.1 (fun x hx => by simpa using hs (Key.mem_ids.1 hx)) hpi
    obtain ⟨W, hW⟩ := some1 hC.wires h.2 (fun x hx => by simpa using hs (Key.mem_wires.1 hx)) hpw
    have h1 : C.refine1 c = some ⟨I, W⟩ := by
      have li := hpi.length_eq; have lw := hpw.length_eq
      simp only [List.length_map] at li lw
      simp only [refine1, li, lw, and_self, ↓reduceIte, hI, hW, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    obtain ⟨hok1, hk1, -, hhas1⟩ := refine1_has (β := β) hC hn1 hn2 hs h1
    obtain ⟨C', h2⟩ := refineBy_some cs hok1 (fun c' hc' => by
      obtain ⟨a, b, c⟩ := hcs c' (by simp [hc'])
      exact ⟨a, b, fun k hk => hk1.symm.mem_iff.1 (c hk)⟩) (hhas1.2 ⟨h, hp c (by simp)⟩)
      fun c' hc' => hp c' (by simp [hc'])
    exact ⟨C', by simp only [refineBy, List.foldlM_cons, h1]; exact h2⟩

/-- A key's skeleton label: its block's first key. -/
def lab (C : Candidates) : Key → Option Key
  | .id x => (C.ids.lab x).map .id
  | .wire n => (C.wires.lab n).map .wire

def labName (C : Candidates) : Name → Option Key
  | .id s => (C.ids.labName s).map .id
  | .wire s => (C.wires.labName s).map .wire

def undecided (C : Candidates) : Option Key → Bool
  | some (.id x) => C.ids.undecided (some x)
  | some (.wire n) => C.wires.undecided (some n)
  | none => false

/-- The names of an undecided key's block, which verify decides the key by. -/
def choices (C : Candidates) : Key → Option (List String)
  | .id x => C.ids.choices x
  | .wire n => C.wires.choices n

/-- The first of the names that lies in an undecided block, with the block's keys, which verify decides it by. -/
def undecidedIn (C : Candidates) (ns : List Name) : Option (List Key × String) :=
  ns.findSome? fun
    | .id s => (C.ids.undecidedOf s).map fun ks => (ks.map .id, s)
    | .wire s => (C.wires.undecidedOf s).map fun ks => (ks.map .wire, s)

theorem undecided_map_id {o : Option IdV} : C.undecided (o.map .id) = C.ids.undecided o := by
  cases o <;> rfl

theorem undecided_map_wire {o : Option Nat} : C.undecided (o.map .wire) = C.wires.undecided o := by
  cases o <;> rfl

/-- A binding the blocks hold possible respects them, as `pairs_iff` needs. -/
theorem resp (hC : C.Ok) (h : C.Has β) : Resp C.lab C.labName C.undecided β.name (· ∈ C.keys) (· ∈ C.names) := by
  refine ⟨fun k hk => ?_, fun k s hk hs hl hu => ?_⟩
  · cases k with
    | id x => simp only [Binding.name, lab, labName, h.1.lab hC.ids (by simpa using hk)]
    | wire n => simp only [Binding.name, lab, labName, h.2.lab hC.wires (by simpa using hk)]
  · cases k with
    | id x =>
      have hk' : x ∈ C.ids.keys := by simpa using hk
      obtain ⟨k0, hk0⟩ := C.ids.lab_some hC.ids hk'
      cases s with
      | id t =>
        simp only [lab, labName, undecided_map_id] at hl hu
        simp only [Binding.name, h.1.decided hC.ids hk' (by simpa using hs) (Option.map_injective (fun _ _ e => Key.id.inj e) hl) hu]
      | wire t =>
        simp only [lab, labName, hk0, Option.map_some] at hl
        cases e : C.wires.labName t <;> simp [e] at hl
    | wire n =>
      have hk' : n ∈ C.wires.keys := by simpa using hk
      obtain ⟨k0, hk0⟩ := C.wires.lab_some hC.wires hk'
      cases s with
      | wire t =>
        simp only [lab, labName, undecided_map_wire] at hl hu
        simp only [Binding.name, h.2.decided hC.wires hk' (by simpa using hs) (Option.map_injective (fun _ _ e => Key.wire.inj e) hl) hu]
      | id t =>
        simp only [lab, labName, hk0, Option.map_some] at hl
        cases e : C.ids.labName t <;> simp [e] at hl

theorem choices_some : ∀ {k : Key} {ns : List String}, C.choices k = some ns → ∀ s ∈ ns, C.Choice k s
  | .id _, _, h => Cands.choices_some h
  | .wire _, _, h => Cands.choices_some h

theorem choices_of_undecided (hC : C.Ok) (h : C.Has β) : ∀ {k : Key}, k ∈ C.keys →
    C.undecided (C.lab k) = true → ∃ ns, C.choices k = some ns ∧ β.str k ∈ ns
  | .id _, hk, hu => by
    rw [lab, undecided_map_id] at hu
    exact Cands.choices_of_undecided hC.ids h.1 (by simpa using hk) hu
  | .wire _, hk, hu => by
    rw [lab, undecided_map_wire] at hu
    exact Cands.choices_of_undecided hC.wires h.2 (by simpa using hk) hu

theorem undecidedIn_some {ns : List Name} {ks : List Key} {s : String} (h : C.undecidedIn ns = some (ks, s)) :
    ∀ k ∈ ks, C.Choice k s := by
  obtain ⟨n, -, h'⟩ := List.exists_of_findSome?_eq_some h
  cases n with
  | id t =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h'
    obtain ⟨ks', hu, rfl, rfl⟩ := h'
    intro k hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
    exact Cands.undecidedOf_some hu x hx
  | wire t =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h'
    obtain ⟨ks', hu, rfl, rfl⟩ := h'
    intro k hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
    exact Cands.undecidedOf_some hu x hx

theorem undecidedIn_has (h : C.Has β) {ns : List Name} {ks : List Key} {s : String}
    (hu : C.undecidedIn ns = some (ks, s)) : ∃ k ∈ ks, β.str k = s := by
  obtain ⟨n, -, h'⟩ := List.exists_of_findSome?_eq_some hu
  clear hu
  cases n with
  | id t =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h'
    obtain ⟨ks', hu', rfl, rfl⟩ := h'
    obtain ⟨x, hx, he⟩ := Cands.undecidedOf_has h.1 hu'
    exact ⟨.id x, List.mem_map_of_mem hx, he⟩
  | wire t =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h'
    obtain ⟨ks', hu', rfl, rfl⟩ := h'
    obtain ⟨x, hx, he⟩ := Cands.undecidedOf_has h.2 hu'
    exact ⟨.wire x, List.mem_map_of_mem hx, he⟩

theorem undecidedIn_id {ns : List Name} (h : C.undecidedIn ns = none) {s : String} (hs : Name.id s ∈ ns) :
    C.ids.undecidedOf s = none := by
  simpa using List.findSome?_eq_none_iff.1 h _ hs

theorem undecidedIn_wire {ns : List Name} (h : C.undecidedIn ns = none) {s : String} (hs : Name.wire s ∈ ns) :
    C.wires.undecidedOf s = none := by
  simpa using List.findSome?_eq_none_iff.1 h _ hs

/-- The blocks with a block of a window's new keys and new names for each space. -/
def addNew (C : Candidates) (ks : List Key) (ns : List Name) : Option Candidates := do
  pure ⟨← C.ids.addNew (Key.ids ks) (Name.ids ns), ← C.wires.addNew (Key.wires ks) (Name.wires ns)⟩

theorem addNew_ok (hC : C.Ok) {ks : List Key} {ns : List Name} {C' : Candidates} (h : C.addNew ks ns = some C') :
    C'.Ok ∧ (∀ k, k ∈ C'.keys ↔ k ∈ C.keys ∨ k ∈ ks) ∧
      (∀ s, s ∈ C'.names ↔ s ∈ C.names ∨ s ∈ ns) ∧ (C'.Has β → C.Has β) := by
  simp only [addNew, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨I, hI, W, hW, rfl⟩ := h
  obtain ⟨i1, i2, i3, i4⟩ := Cands.addNew_ok (f := β.ids) hC.ids hI
  obtain ⟨w1, w2, w3, w4⟩ := Cands.addNew_ok (f := β.wires) hC.wires hW
  refine ⟨⟨i1, w1⟩, fun k => ?_, fun s => ?_, fun h => ⟨i4 h.1, w4 h.2⟩⟩
  · cases k with
    | id x => simpa using i2 x
    | wire n => simpa using w2 n
  · cases s with
    | id t => simpa using i3 t
    | wire t => simpa using w3 t

/-- Where a binding the blocks hold possible binds the window's new keys one to one onto its new names, the new blocks
hold it possible. -/
theorem addNew_complete (h : C.Has β) {ks : List Key} {ns : List Name}
    (hinj : ∀ a ∈ C.keys ++ ks, ∀ b ∈ C.keys ++ ks, β.name a = β.name b → a = b) (hks : ∀ k ∈ ks, β.name k ∈ ns)
    (hns : ∀ s ∈ ns, ∃ k ∈ C.keys ++ ks, β.name k = s) :
    ∃ C', C.addNew ks ns = some C' ∧ C'.Has β := by
  obtain ⟨I, hI, hIh⟩ := Cands.addNew_complete h.1 (ks := Key.ids ks) (ns := Name.ids ns)
    (fun a ha b hb he => by
      have := hinj (.id a) (by simpa using ha) (.id b) (by simpa using hb) (by simp [Binding.name, he])
      simpa using this)
    (fun k hk => by simpa [Binding.name] using hks (.id k) (Key.mem_ids.1 hk))
    (fun s hs => by
      obtain ⟨k, hk, he⟩ := hns (.id s) (Name.mem_ids.1 hs)
      cases k with
      | id x => exact ⟨x, by simpa using hk, by simpa [Binding.name] using he⟩
      | wire _ => simp [Binding.name] at he)
  obtain ⟨W, hW, hWh⟩ := Cands.addNew_complete h.2 (ks := Key.wires ks) (ns := Name.wires ns)
    (fun a ha b hb he => by
      have := hinj (.wire a) (by simpa using ha) (.wire b) (by simpa using hb) (by simp [Binding.name, he])
      simpa using this)
    (fun k hk => by simpa [Binding.name] using hks (.wire k) (Key.mem_wires.1 hk))
    (fun s hs => by
      obtain ⟨k, hk, he⟩ := hns (.wire s) (Name.mem_wires.1 hs)
      cases k with
      | wire x => exact ⟨x, by simpa using hk, by simpa [Binding.name] using he⟩
      | id _ => simp [Binding.name] at he)
  exact ⟨⟨I, W⟩, by simp [addNew, hI, hW], hIh, hWh⟩

theorem Ok.exists_has (hC : C.Ok) : ∃ β : Binding, C.Has β := by
  obtain ⟨f, hf⟩ := hC.ids.exists_has
  obtain ⟨g, hg⟩ := hC.wires.exists_has
  exact ⟨⟨f, g⟩, hf, hg⟩

/-- What a window's trees do to the blocks. -/
inductive Narrowed where
  | done (C' : Candidates)
  | differs
  /-- Items of the window tie undecided keys: decide `k` first, by each name `ns` of its block. -/
  | decide (k : Key) (ns : List String)

/-- The blocks narrowed by a window, whose spec trees are `es` and trace trees `ws`, all their keys and names in the
blocks. -/
def window (C : Candidates) (es : List (Tree Key)) (ws : List (Tree Name)) : Narrowed :=
  if Tree.Same ((Tree.bag es).map C.lab) ((Tree.bag ws).map C.labName) then
    match pairs C.lab C.labName C.undecided (.bag es) (.bag ws) with
    | some cs => match C.refineBy cs with
      | some C' => .done C'
      | none => .differs
    | none => match (Tree.leavess es).find? (fun k => C.undecided (C.lab k)) with
      | some k => match C.choices k with
        | some ns => .decide k ns
        | none => .differs
      | none => .differs
  else .differs

theorem pairs_cons {es : List (Tree Key)} {ws : List (Tree Name)} {cs : Cons} (hes : ∀ k ∈ Tree.leavess es, k ∈ C.keys)
    (h : pairs C.lab C.labName C.undecided (.bag es) (.bag ws) = some cs) :
    ∀ c ∈ cs, c.1.Nodup ∧ c.2.Nodup ∧ c.1 ⊆ C.keys := fun c hc => by
  obtain ⟨a, -, d, e, -⟩ := pairs_ok _ _ _ h c hc
  exact ⟨d, e, fun k hk => hes k (by simpa [Tree.leaves] using a hk)⟩

/-- A window narrows the blocks exactly: the bindings left are those the blocks held possible under which the window's
trees are the trace's. -/
theorem window_done (hC : C.Ok) {es : List (Tree Key)} {ws : List (Tree Name)} (hes : ∀ k ∈ Tree.leavess es, k ∈ C.keys)
    (hws : ∀ s ∈ Tree.leavess ws, s ∈ C.names) {C' : Candidates} (h : C.window es ws = .done C') :
    C'.Ok ∧ C'.keys.Perm C.keys ∧ C'.names.Perm C.names ∧
      (C'.Has β ↔ C.Has β ∧ Tree.Same ((Tree.bag es).map β.name) (Tree.bag ws)) := by
  unfold window at h
  split at h
  · rename_i hsk
    split at h
    · rename_i cs hcs
      split at h
      · rename_i C'' hC''
        cases h
        have hok := pairs_cons hes hcs
        obtain ⟨a, b, c, d⟩ := refineBy_has (β := β) cs hC hok hC''
        refine ⟨a, b, c, d.trans ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩⟩
        · exact (pairs_iff (resp hC h1) _ _ _ (by simpa [Tree.leaves] using hes) (by simpa [Tree.leaves] using hws)
            hsk hcs).2 h2
        · exact (pairs_iff (resp hC h1) _ _ _ (by simpa [Tree.leaves] using hes) (by simpa [Tree.leaves] using hws)
            hsk hcs).1 h2
      · cases h
    · split at h
      · split at h
        · cases h
        · cases h
      · cases h
  · cases h

/-- Where the blocks hold possible a binding under which the window's trees are the trace's, the window narrows to
blocks that keep it, or asks to decide a key of an undecided block by names that include the binding's. -/
theorem window_complete (hC : C.Ok) {es : List (Tree Key)} {ws : List (Tree Name)}
    (hes : ∀ k ∈ Tree.leavess es, k ∈ C.keys) (hws : ∀ s ∈ Tree.leavess ws, s ∈ C.names) (h : C.Has β)
    (hs : Tree.Same ((Tree.bag es).map β.name) (Tree.bag ws)) :
    (∃ C', C.window es ws = .done C' ∧ C'.Has β) ∨ ∃ k ns, C.window es ws = .decide k ns ∧ β.str k ∈ ns := by
  have hR := resp hC h
  have hsk := skel_of_same hR (x := .bag es) (by simpa [Tree.leaves] using hes) hs
  unfold window
  simp only [hsk, ↓reduceIte]
  split
  · rename_i cs hcs
    have hok := pairs_cons hes hcs
    have hp := (pairs_iff hR _ _ _ (by simpa [Tree.leaves] using hes) (by simpa [Tree.leaves] using hws) hsk hcs).1 hs
    obtain ⟨C', hC'⟩ := refineBy_some cs hC hok h hp
    rw [hC']
    exact .inl ⟨C', rfl, ((refineBy_has (β := β) cs hC hok hC').2.2.2).2 ⟨h, hp⟩⟩
  · rename_i hnone
    split
    · rename_i k hk
      obtain ⟨ns, hns, hkn⟩ := choices_of_undecided hC h (hes k (List.mem_of_find?_eq_some hk))
        (by simpa using List.find?_some hk)
      rw [hns]
      exact .inr ⟨k, ns, rfl, hkn⟩
    · rename_i hfind
      exfalso
      obtain ⟨cs, hcs⟩ := pairs_some (und := C.undecided) (.bag es) (.bag ws) hsk fun k hk => by
        have := List.find?_eq_none.1 hfind k (by simpa [Tree.leaves] using hk)
        simpa using this
      rw [hcs] at hnone; cases hnone

theorem window_decide {es : List (Tree Key)} {ws : List (Tree Name)} {k : Key} {ns : List String}
    (h : C.window es ws = .decide k ns) : ∀ s ∈ ns, C.Choice k s := by
  unfold window at h
  split at h
  · split at h
    · split at h <;> cases h
    · split at h
      · split at h
        · rename_i ns' hns
          cases h
          exact choices_some hns
        · cases h
      · cases h
  · cases h

end Candidates

end Tazuna.Trace
