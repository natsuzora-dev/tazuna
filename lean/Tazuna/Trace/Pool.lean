import Tazuna.Trace.Pairs

/-! The bindings verify still holds possible between one kind of key and one kind of name: blocks of keys and names,
where a block's keys are its names in some one to one way (`Pool.Has`). A block of one key is a decided binding.
Verify narrows the blocks as lines tell keys apart (`refineBy`, exact by `refineBy_has`) and splits a key off when it
must choose (`narrow`, exact by `narrow_has`), so it never enumerates the bindings of alike ids a window shows; a later
line that names one of them decides it then. -/

namespace Tazuna.Trace

open Tazuna.Ir

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]

theorem inj_of_nodup_map {α β : Type} {f : α → β} : {l : List α} → (l.map f).Nodup →
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, _, ha, _, _, _ => absurd ha (by simp)
  | x :: l, h, a, ha, b, hb, hab => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    have h1 := h.1
    by_cases hax : a = x <;> by_cases hbx : b = x
    · rw [hax, hbx]
    · subst hax; exact absurd hab.symm (h1 b ((List.mem_cons.1 hb).resolve_left hbx))
    · subst hbx; exact absurd hab (h1 a ((List.mem_cons.1 ha).resolve_left hax))
    · exact inj_of_nodup_map h.2 a ((List.mem_cons.1 ha).resolve_left hax) b ((List.mem_cons.1 hb).resolve_left hbx) hab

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

/-- Blocks of keys and names, each block's keys its names in some one to one way. -/
structure Pool (κ ν : Type) where
  blocks : List (List κ × List ν) := []

namespace Pool

def keys (C : Pool κ ν) : List κ := C.blocks.flatMap (·.1)

def names (C : Pool κ ν) : List ν := C.blocks.flatMap (·.2)

/-- No key or name lies in two blocks or twice in one, and a block has as many keys as names. -/
structure Ok (C : Pool κ ν) : Prop where
  keys : C.keys.Nodup
  names : C.names.Nodup
  len : ∀ b ∈ C.blocks, b.1.length = b.2.length

/-- The binding `β` is one the blocks hold possible: each block's keys are its names. -/
def Has (β : κ → ν) (C : Pool κ ν) : Prop := ∀ b ∈ C.blocks, (b.1.map β).Perm b.2

variable {C : Pool κ ν} {β : κ → ν}

omit [DecidableEq κ] [DecidableEq ν] in
theorem perm_flatMap {bs : List (List κ × List ν)} (h : ∀ b ∈ bs, (b.1.map β).Perm b.2) :
    ((bs.flatMap (·.1)).map β).Perm (bs.flatMap (·.2)) := by
  induction bs with
  | nil => exact .refl _
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.map_append]
    exact (h b (by simp)).append (ih fun b' hb' => h b' (by simp [hb']))

omit [DecidableEq κ] [DecidableEq ν] in
theorem Has.perm (h : C.Has β) : (C.keys.map β).Perm C.names := perm_flatMap h

omit [DecidableEq κ] [DecidableEq ν] in
theorem Has.inj (hC : C.Ok) (h : C.Has β) : ∀ a ∈ C.keys, ∀ b ∈ C.keys, β a = β b → a = b :=
  inj_of_nodup_map ((h.perm).nodup_iff.2 hC.names)

omit [DecidableEq κ] [DecidableEq ν] in
theorem Has.mem (h : C.Has β) {k : κ} (hk : k ∈ C.keys) : β k ∈ C.names :=
  h.perm.mem_iff.1 (List.mem_map_of_mem hk)

end Pool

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

theorem mapM_forall2 {α γ : Type} {f : α → Option γ} : {xs : List α} → {ys : List γ} → xs.mapM f = some ys →
    Forall2 (fun x y => f x = some y) xs ys
  | [], ys, h => by simp at h; subst h; trivial
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    exact ⟨hy, mapM_forall2 hys'⟩

namespace Pool

variable {C : Pool κ ν} {β : κ → ν}

omit [DecidableEq κ] [DecidableEq ν] in
theorem Ok.block_unique (hC : C.Ok) {b b' : (List κ × List ν)} (hb : b ∈ C.blocks) (hb' : b' ∈ C.blocks) {k : κ} (hk : k ∈ b.1)
    (hk' : k ∈ b'.1) : b = b' :=
  mem_flatMap_unique hC.keys hb hb' hk hk'

omit [DecidableEq κ] [DecidableEq ν] in
theorem mem_keys {b : (List κ × List ν)} (hb : b ∈ C.blocks) {k : κ} (hk : k ∈ b.1) : k ∈ C.keys :=
  List.mem_flatMap.2 ⟨b, hb, hk⟩

omit [DecidableEq κ] [DecidableEq ν] in
theorem mem_names {b : (List κ × List ν)} (hb : b ∈ C.blocks) {s : ν} (hs : s ∈ b.2) : s ∈ C.names :=
  List.mem_flatMap.2 ⟨b, hb, hs⟩

/-- The blocks with key `k` bound to name `s`: the block that holds them splits into the pair and the rest. -/
def narrow (C : Pool κ ν) (k : κ) (s : ν) : Pool κ ν :=
  ⟨C.blocks.flatMap fun b =>
    if b.1.contains k then ([k], [s]) :: if (b.1.erase k).isEmpty then [] else [(b.1.erase k, b.2.erase s)]
    else [b]⟩

/-- Binding a key to one of its block's names keeps the bindings that bind it so, and only those. -/
theorem narrow_has (hC : C.Ok) {b : (List κ × List ν)} (hb : b ∈ C.blocks) {k : κ} {s : ν} (hk : k ∈ b.1) (hs : s ∈ b.2) :
    (C.narrow k s).Has β ↔ C.Has β ∧ β k = s := by
  have only : ∀ b' ∈ C.blocks, k ∈ b'.1 → b' = b := fun b' hb' hk' => hC.block_unique hb' hb hk' hk
  have hb1 : b.1.Perm (k :: b.1.erase k) := List.perm_cons_erase hk
  have hb2 : b.2.Perm (s :: b.2.erase s) := List.perm_cons_erase hs
  unfold Has narrow
  simp only [List.mem_flatMap]
  constructor
  · intro h
    have hks : β k = s := by
      have := h ([k], [s]) ⟨b, hb, by simp [hk]⟩
      simpa using this
    refine ⟨fun b' hb' => ?_, hks⟩
    by_cases hk' : k ∈ b'.1
    · obtain rfl := only b' hb' hk'
      have hrest : ((b'.1.erase k).map β).Perm (b'.2.erase s) := by
        by_cases he : (b'.1.erase k).isEmpty
        · have he' : b'.1.erase k = [] := List.isEmpty_iff.1 he
          have hl := hC.len b' hb'
          rw [hb1.length_eq, hb2.length_eq, he'] at hl
          simp only [List.length_cons, List.length_nil] at hl
          rw [he', List.eq_nil_of_length_eq_zero (show (b'.2.erase s).length = 0 by omega)]; simp
        · exact h (b'.1.erase k, b'.2.erase s) ⟨b', hb', by simp [hk', he]⟩
      exact (hb1.map β).trans (by rw [List.map_cons, hks]; exact (hrest.cons s).trans hb2.symm)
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
          have := (hb1.map β).symm.trans ((h b' hb').trans hb2)
          rw [List.map_cons, hks] at this
          exact this.cons_inv
    · simp only [List.mem_singleton] at hm
      subst hm; exact h _ hb'

def inK (K : List κ) (b : (List κ × List ν)) : List κ := b.1.filter (K.contains ·)
def outK (K : List κ) (b : (List κ × List ν)) : List κ := b.1.filter (!K.contains ·)
def inN (N : List ν) (b : (List κ × List ν)) : List ν := b.2.filter (N.contains ·)
def outN (N : List ν) (b : (List κ × List ν)) : List ν := b.2.filter (!N.contains ·)

/-- The parts of a block one window fact `(K, N)` splits it into: its keys among `K` with its names among `N`, and the
rest; none if they cannot match. -/
def splitBy (K : List κ) (N : List ν) (b : (List κ × List ν)) : Option (List (List κ × List ν)) :=
  if (inK K b).length = (inN N b).length then some ([(inK K b, inN N b), (outK K b, outN N b)].filter (!·.1.isEmpty))
  else none

def refine1 (C : Pool κ ν) (c : List κ × List ν) : Option (Pool κ ν) :=
  (C.blocks.mapM (splitBy c.1 c.2)).map fun bss => ⟨bss.flatten⟩

/-- The blocks narrowed by every fact a window gave; none if they contradict the blocks. -/
def refineBy (C : Pool κ ν) (cs : List (List κ × List ν)) : Option (Pool κ ν) := cs.foldlM refine1 C

end Pool

theorem forall2_mem_left {α γ : Type} {R : α → γ → Prop} : {xs : List α} → {ys : List γ} → Forall2 R xs ys →
    ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | [], [], _, _, hx => absurd hx (by simp)
  | x :: xs, y :: ys, ⟨h, hs⟩, x', hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y, by simp, h⟩
    · obtain ⟨y', hy', h'⟩ := forall2_mem_left hs x' hx; exact ⟨y', by simp [hy'], h'⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

theorem forall2_mem_right {α γ : Type} {R : α → γ → Prop} : {xs : List α} → {ys : List γ} → Forall2 R xs ys →
    ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | [], [], _, _, hy => absurd hy (by simp)
  | x :: xs, y :: ys, ⟨h, hs⟩, y', hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, by simp, h⟩
    · obtain ⟨x', hx', h'⟩ := forall2_mem_right hs y' hy; exact ⟨x', by simp [hx'], h'⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

theorem forall2_flatMap_perm {α γ δ : Type} {R : α → γ → Prop} {f : α → List δ} {g : γ → List δ}
    (hfg : ∀ a b, R a b → (g b).Perm (f a)) : {xs : List α} → {ys : List γ} → Forall2 R xs ys →
    (ys.flatMap g).Perm (xs.flatMap f)
  | [], [], _ => .refl _
  | _ :: _, _ :: _, ⟨h, hs⟩ => by
    simp only [List.flatMap_cons]; exact (hfg _ _ h).append (forall2_flatMap_perm hfg hs)
  | [], _ :: _, h | _ :: _, [], h => h.elim

namespace Pool

variable {C : Pool κ ν} {β : κ → ν}

theorem splitBy_spec {K : List κ} {N : List ν} {b : (List κ × List ν)} {ps : List (List κ × List ν)} (h : splitBy K N b = some ps)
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

omit [DecidableEq κ] [DecidableEq ν] in
theorem Ok.nodup_block (hC : C.Ok) {b : (List κ × List ν)} (hb : b ∈ C.blocks) : b.1.Nodup ∧ b.2.Nodup :=
  ⟨nodup_of_mem_flatMap hC.keys hb, nodup_of_mem_flatMap hC.names hb⟩

theorem splitBy_flat {K : List κ} {N : List ν} {b : (List κ × List ν)} {ps : List (List κ × List ν)} (h : splitBy K N b = some ps)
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
    (hKN : K.length = N.length) {C' : Pool κ ν} (h : C.refine1 (K, N) = some C') :
    C'.Ok ∧ C'.keys.Perm C.keys ∧ C'.names.Perm C.names ∧ (C'.Has β ↔ C.Has β ∧ (K.map β).Perm N) := by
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
  have hsub : ∀ p ∈ bss.flatten, ∃ b ∈ C.blocks, p.1 ⊆ b.1 ∧ p.2 ⊆ b.2 ∧ p.1.length = p.2.length := by
    intro p hp
    obtain ⟨b, hb, ps, h, hp⟩ := (hmem p).1 hp
    obtain ⟨hps, -, -, hin, hout⟩ := splitBy_spec h (hC.len b hb)
    rcases hps p hp with rfl | rfl
    · exact ⟨b, hb, List.filter_sublist.subset, List.filter_sublist.subset, hin⟩
    · exact ⟨b, hb, List.filter_sublist.subset, List.filter_sublist.subset, hout⟩
  have hok : (⟨bss.flatten⟩ : Pool κ ν).Ok := by
    refine ⟨hkeys.nodup_iff.2 hC.keys, hnames.nodup_iff.2 hC.names, fun p hp => ?_⟩
    obtain ⟨_, _, _, _, h⟩ := hsub p hp; exact h
  refine ⟨hok, hkeys, hnames, ?_⟩
  have hparts : Has β ⟨bss.flatten⟩ ↔
      ∀ b ∈ C.blocks, ((inK K b).map β).Perm (inN N b) ∧ ((outK K b).map β).Perm (outN N b) := by
    constructor
    · intro h b hb
      obtain ⟨ps, -, hs, -⟩ := forall2_mem_left hf b hb
      obtain ⟨-, hi, ho, -, -⟩ := splitBy_spec hs (hC.len b hb)
      have one : ∀ p, (p ∈ ps ∨ p.1 = [] ∧ p.2 = []) → (p.1.map β).Perm p.2 := by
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
    have hC' : C.Has β := fun b hb => by
      have := ((h b hb).1.append (h b hb).2)
      rw [← List.map_append] at this
      exact ((List.filter_append_perm _ _).map β).symm.trans (this.trans (List.filter_append_perm _ _))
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
    have inj : ∀ a ∈ C.keys, ∀ c ∈ C.keys, β a = β c → a = c := hC'.inj hC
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
      cases hc : N.contains (β k)
      · rfl
      · obtain ⟨k', hk', he⟩ := List.mem_map.1 (hp.mem_iff.2 (by simpa using hc))
        have := inj k' (hKs hk') k (hkb k hk1) he
        subst this
        simp [hk'] at hk2

/-- Every fact of a window narrows the blocks exactly. -/
theorem refineBy_has : (cs : List (List κ × List ν)) → {C C' : Pool κ ν} → C.Ok →
    (∀ c ∈ cs, c.1.Nodup ∧ c.2.Nodup ∧ c.1 ⊆ C.keys ∧ c.1.length = c.2.length) → C.refineBy cs = some C' →
    C'.Ok ∧ C'.keys.Perm C.keys ∧ C'.names.Perm C.names ∧ (C'.Has β ↔ C.Has β ∧ ∀ c ∈ cs, (c.1.map β).Perm c.2)
  | [], C, C', hC, _, h => by
    simp only [refineBy, List.foldlM_nil, pure, Option.some.injEq] at h; subst h
    exact ⟨hC, .refl _, .refl _, by simp⟩
  | c :: cs, C, C', hC, hcs, h => by
    simp only [refineBy, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨C1, h1, h2⟩ := h
    obtain ⟨hn1, hn2, hs, hl⟩ := hcs c (by simp)
    obtain ⟨hok1, hk1, hnm1, hhas1⟩ := refine1_has (β := β) hC hn1 hn2 hs hl h1
    obtain ⟨hok, hk, hnm, hhas⟩ := refineBy_has cs hok1 (fun c' hc' => by
      obtain ⟨a, b, c, d⟩ := hcs c' (by simp [hc'])
      exact ⟨a, b, fun k hk => hk1.symm.mem_iff.1 (c hk), d⟩) h2
    refine ⟨hok, hk.trans hk1, hnm.trans hnm1, ?_⟩
    rw [hhas, hhas1, List.forall_mem_cons]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- The block holding a key, if any. -/
def blockOf (C : Pool κ ν) (k : κ) : Option (List κ × List ν) := C.blocks.find? (·.1.contains k)

def blockOfName (C : Pool κ ν) (s : ν) : Option (List κ × List ν) := C.blocks.find? (·.2.contains s)

/-- A key's skeleton label: its block's first key, the same for every key and name of the block. -/
def lab (C : Pool κ ν) (k : κ) : Option κ := (C.blockOf k).bind (·.1.head?)

def labName (C : Pool κ ν) (s : ν) : Option κ := (C.blockOfName s).bind (·.1.head?)

/-- Whether a label's block is undecided: two or more keys. -/
def undecided (C : Pool κ ν) : Option κ → Bool
  | some k => (C.blockOf k).any (2 ≤ ·.1.length)
  | none => false

omit [DecidableEq κ] [DecidableEq ν] in
theorem Ok.block_unique_name (hC : C.Ok) {b b' : (List κ × List ν)} (hb : b ∈ C.blocks) (hb' : b' ∈ C.blocks) {s : ν}
    (hs : s ∈ b.2) (hs' : s ∈ b'.2) : b = b' :=
  mem_flatMap_unique hC.names hb hb' hs hs'

omit [DecidableEq ν] in
theorem blockOf_eq (hC : C.Ok) {b : (List κ × List ν)} (hb : b ∈ C.blocks) {k : κ} (hk : k ∈ b.1) : C.blockOf k = some b := by
  unfold blockOf
  cases h : C.blocks.find? (·.1.contains k) with
  | none => exact absurd (List.find?_eq_none.1 h b hb) (by simpa using hk)
  | some b' =>
    have := List.find?_some h
    exact congrArg some (hC.block_unique (List.mem_of_find?_eq_some h) hb (by simpa using this) hk)

omit [DecidableEq κ] in
theorem blockOfName_eq (hC : C.Ok) {b : (List κ × List ν)} (hb : b ∈ C.blocks) {s : ν} (hs : s ∈ b.2) :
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

/-- A binding the blocks hold possible keeps each key in its block. -/
theorem labName_of_has (hC : C.Ok) (h : C.Has β) {k : κ} (hk : k ∈ C.keys) : C.labName (β k) = C.lab k := by
  obtain ⟨b, hb, hkb⟩ := List.mem_flatMap.1 hk
  simp only [lab, labName, blockOf_eq hC hb hkb, blockOfName_eq hC hb ((h b hb).mem_iff.1 (List.mem_map_of_mem hkb))]

/-- A binding the blocks hold possible binds a decided block's key to its name. -/
theorem eq_of_decided (hC : C.Ok) (h : C.Has β) {k : κ} {s : ν} (hk : k ∈ C.keys) (hs : s ∈ C.names)
    (hl : C.lab k = C.labName s) (hu : C.undecided (C.lab k) = false) : β k = s := by
  obtain ⟨b, hb, hkb⟩ := List.mem_flatMap.1 hk
  obtain ⟨b', hb', hsb⟩ := List.mem_flatMap.1 hs
  simp only [lab, labName, blockOf_eq hC hb hkb, blockOfName_eq hC hb' hsb, Option.bind_some] at hl hu
  obtain ⟨k0, hk0⟩ : ∃ k0, b.1.head? = some k0 := by
    cases e : b.1.head? with
    | none => simp at e; rw [e] at hkb; simp at hkb
    | some k0 => exact ⟨k0, rfl⟩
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

theorem parts_perm (hC : C.Ok) (h : C.Has β) {K : List κ} {N : List ν} (hKs : K ⊆ C.keys)
    (hp : (K.map β).Perm N) {b : (List κ × List ν)} (hb : b ∈ C.blocks) :
    ((inK K b).map β).Perm (inN N b) ∧ ((outK K b).map β).Perm (outN N b) := by
  have inj := h.inj hC
  have hkb : ∀ k ∈ b.1, k ∈ C.keys := fun k hk => mem_keys hb hk
  have nd : ∀ {p : κ → Bool}, ((b.1.filter p).map β).Nodup := fun {p} =>
    nodup_map_of_inj (List.filter_sublist.nodup (hC.nodup_block hb).1)
      fun a ha c hc => inj a (hkb a (List.mem_filter.1 ha).1) c (hkb c (List.mem_filter.1 hc).1)
  have ndn : ∀ {p : ν → Bool}, (b.2.filter p).Nodup := fun {p} => List.filter_sublist.nodup (hC.nodup_block hb).2
  have back : ∀ s ∈ b.2, ∃ k ∈ b.1, β k = s := fun s hs => List.mem_map.1 ((h b hb).mem_iff.2 hs)
  have inK_iff : ∀ k ∈ b.1, (k ∈ K ↔ β k ∈ N) := fun k hk => ⟨fun hK => hp.mem_iff.1 (List.mem_map_of_mem hK),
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
    have : ¬ β k ∈ N := by simpa using hs2
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨hk, by simpa [inK_iff k hk] using this⟩)

theorem mapM_some {α γ : Type} {f : α → Option γ} : (xs : List α) → (∀ x ∈ xs, ∃ y, f x = some y) →
    ∃ ys, xs.mapM f = some ys
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨ys, hys⟩ := mapM_some xs fun x' hx' => h x' (by simp [hx'])
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]⟩

/-- Where some binding the blocks hold possible meets every fact, narrowing by them succeeds. -/
theorem refineBy_some : (cs : List (List κ × List ν)) → {C : Pool κ ν} → C.Ok →
    (∀ c ∈ cs, c.1.Nodup ∧ c.2.Nodup ∧ c.1 ⊆ C.keys ∧ c.1.length = c.2.length) → C.Has β →
    (∀ c ∈ cs, (c.1.map β).Perm c.2) → ∃ C', C.refineBy cs = some C'
  | [], C, _, _, _, _ => ⟨C, rfl⟩
  | c :: cs, C, hC, hcs, h, hp => by
    obtain ⟨hn1, hn2, hs, hl⟩ := hcs c (by simp)
    have hpc := hp c (by simp)
    obtain ⟨bss, hbss⟩ := mapM_some (f := splitBy c.1 c.2) C.blocks fun b hb => by
      have := parts_perm hC h hs hpc hb
      have hl' : (inK c.1 b).length = (inN c.2 b).length := by simpa using this.1.length_eq
      unfold splitBy; split
      · exact ⟨_, rfl⟩
      · contradiction
    have h1 : C.refine1 c = some ⟨bss.flatten⟩ := by simp only [refine1, hbss, Option.map_some]
    obtain ⟨hok1, hk1, -, hhas1⟩ := refine1_has (β := β) hC hn1 hn2 hs hl h1
    obtain ⟨C', h2⟩ := refineBy_some cs hok1 (fun c' hc' => by
      obtain ⟨a, b, c, d⟩ := hcs c' (by simp [hc'])
      exact ⟨a, b, fun k hk => hk1.symm.mem_iff.1 (c hk), d⟩) (hhas1.2 ⟨h, hpc⟩) fun c' hc' => hp c' (by simp [hc'])
    exact ⟨C', by simp only [refineBy, List.foldlM_cons, h1]; exact h2⟩

/-- How undecided the blocks are: the keys of blocks with two or more. Deciding a key lowers it. -/
def weight (C : Pool κ ν) : Nat := (C.blocks.map fun b => if 2 ≤ b.1.length then b.1.length else 0).sum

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

/-- Deciding a key of an undecided block lowers the weight. -/
theorem narrow_lt {b : (List κ × List ν)} (hb : b ∈ C.blocks) {k : κ} {s : ν} (hk : k ∈ b.1)
    (h2 : 2 ≤ b.1.length) : (C.narrow k s).weight < C.weight := by
  let w : (List κ × List ν) → Nat := fun b => if 2 ≤ b.1.length then b.1.length else 0
  let T : (List κ × List ν) → List (List κ × List ν) := fun b =>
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

def newKeys (C : Pool κ ν) (ks : List κ) : List κ := nub (ks.filter (!C.keys.contains ·))

def newNames (C : Pool κ ν) (ns : List ν) : List ν := nub (ns.filter (!C.names.contains ·))

/-- The blocks with a block of a window's new keys and new names: keys the window shows that no block holds, and names
its trace lines hold that no block holds. None if the counts differ, as no one-to-one binding can then read the
window. -/
def addNew (C : Pool κ ν) (ks : List κ) (ns : List ν) : Option (Pool κ ν) :=
  if (C.newKeys ks).length = (C.newNames ns).length then
    some ⟨C.blocks ++ if (C.newKeys ks).isEmpty then [] else [(C.newKeys ks, C.newNames ns)]⟩
  else none

omit [DecidableEq ν] in
theorem mem_newKeys {ks : List κ} {k : κ} : k ∈ C.newKeys ks ↔ k ∈ ks ∧ k ∉ C.keys := by
  simp [newKeys, mem_nub]

omit [DecidableEq κ] in
theorem mem_newNames {ns : List ν} {s : ν} : s ∈ C.newNames ns ↔ s ∈ ns ∧ s ∉ C.names := by
  simp [newNames, mem_nub]

/-- The new block's keys and names follow the old ones, whether or not the window shows a new key. -/
theorem addNew_parts {ks : List κ} {ns : List ν} (hl : (C.newKeys ks).length = (C.newNames ns).length) :
    (C.blocks ++ if (C.newKeys ks).isEmpty then [] else [(C.newKeys ks, C.newNames ns)]).flatMap (·.1) =
        C.keys ++ C.newKeys ks ∧
      (C.blocks ++ if (C.newKeys ks).isEmpty then [] else [(C.newKeys ks, C.newNames ns)]).flatMap (·.2) =
        C.names ++ C.newNames ns := by
  split
  · rename_i he
    have e1 := List.isEmpty_iff.1 he
    rw [e1] at hl
    simp [keys, names, e1, List.eq_nil_of_length_eq_zero hl.symm]
  · simp [keys, names]

theorem addNew_ok (hC : C.Ok) {ks : List κ} {ns : List ν} {C' : Pool κ ν} (h : C.addNew ks ns = some C') :
    C'.Ok ∧ (∀ b ∈ C.blocks, b ∈ C'.blocks) ∧ (∀ k, k ∈ C'.keys ↔ k ∈ C.keys ∨ k ∈ ks) ∧
      (∀ s, s ∈ C'.names ↔ s ∈ C.names ∨ s ∈ ns) ∧ (C'.Has β → C.Has β) := by
  unfold addNew at h
  split at h
  · rename_i hl
    cases h
    obtain ⟨fk, fn⟩ := addNew_parts hl
    refine ⟨⟨?_, ?_, ?_⟩, fun b hb => List.mem_append_left _ hb, fun k => ?_, fun s => ?_,
      fun h b hb => h b (List.mem_append_left _ hb)⟩
    · rw [keys, fk, List.nodup_append]
      exact ⟨hC.keys, nodup_nub _, fun a ha b hb e => by subst e; exact (mem_newKeys.1 hb).2 ha⟩
    · rw [names, fn, List.nodup_append]
      exact ⟨hC.names, nodup_nub _, fun a ha b hb e => by subst e; exact (mem_newNames.1 hb).2 ha⟩
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact hC.len b hb
      · split at hb
        · simp at hb
        · simp only [List.mem_singleton] at hb; subst hb; exact hl
    · rw [keys, fk, List.mem_append, mem_newKeys]
      by_cases hc : k ∈ C.keys <;> simp [hc]
    · rw [names, fn, List.mem_append, mem_newNames]
      by_cases hc : s ∈ C.names <;> simp [hc]
  · cases h

/-- Where a binding the blocks hold possible binds the window's new keys one to one onto its new names, the new blocks
hold it possible. -/
theorem addNew_complete (h : C.Has β) {ks : List κ} {ns : List ν}
    (hinj : ∀ a ∈ C.keys ++ ks, ∀ b ∈ C.keys ++ ks, β a = β b → a = b) (hks : ∀ k ∈ ks, β k ∈ ns)
    (hns : ∀ s ∈ ns, ∃ k ∈ C.keys ++ ks, β k = s) :
    ∃ C', C.addNew ks ns = some C' ∧ C'.Has β := by
  have part : ((C.newKeys ks).map β).Perm (C.newNames ns) := by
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
  refine ⟨_, by unfold addNew; simp only [hl, ↓reduceIte]; rfl, fun b hb => ?_⟩
  rcases List.mem_append.1 hb with hb | hb
  · exact h b hb
  · split at hb
    · simp at hb
    · simp only [List.mem_singleton] at hb; subst hb; exact part

theorem flatMap_perm {α γ : Type} {f g : α → List γ} : (l : List α) → (∀ x ∈ l, (f x).Perm (g x)) →
    (l.flatMap f).Perm (l.flatMap g)
  | [], _ => .refl _
  | x :: l, h => by
    simp only [List.flatMap_cons]
    exact (h x (by simp)).append (flatMap_perm l fun y hy => h y (by simp [hy]))

/-- Deciding a key keeps the keys and names, and the blocks' form. -/
theorem narrow_ok (hC : C.Ok) {b : (List κ × List ν)} (hb : b ∈ C.blocks) {k : κ} {s : ν} (hk : k ∈ b.1) (hs : s ∈ b.2) :
    (C.narrow k s).Ok ∧ (C.narrow k s).keys.Perm C.keys ∧ (C.narrow k s).names.Perm C.names := by
  have only : ∀ b' ∈ C.blocks, k ∈ b'.1 → b' = b := fun b' hb' hk' => hC.block_unique hb' hb hk' hk
  have hb1 : b.1.Perm (k :: b.1.erase k) := List.perm_cons_erase hk
  have hb2 : b.2.Perm (s :: b.2.erase s) := List.perm_cons_erase hs
  have hl := hC.len b hb
  have hle : (b.1.erase k).length = (b.2.erase s).length := by
    rw [List.length_erase_of_mem hk, List.length_erase_of_mem hs, hl]
  have T : ∀ b' ∈ C.blocks, ∀ p ∈ (if b'.1.contains k then ([k], [s]) ::
      if (b'.1.erase k).isEmpty then [] else [(b'.1.erase k, b'.2.erase s)] else [b']),
      p.1 ⊆ b'.1 ∧ p.2 ⊆ b'.2 ∧ p.1.length = p.2.length := by
    intro b' hb' p hp
    split at hp
    · obtain rfl := only b' hb' (by simpa using ‹b'.1.contains k = true›)
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨by simp [hk], by simp [hs], rfl⟩
      · split at hp
        · simp at hp
        · simp only [List.mem_singleton] at hp; subst hp
          exact ⟨List.erase_subset, List.erase_subset, hle⟩
    · simp only [List.mem_singleton] at hp; subst hp
      exact ⟨fun _ h => h, fun _ h => h, hC.len p hb'⟩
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
  exact (T b' hb' p hp).2.2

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

-- A key outside every block is never read.
set_option linter.tazuna.silentDefault false in
omit [DecidableEq κ] [DecidableEq ν] in
/-- Blocks in form hold some binding possible: each block's keys to its names in order. -/
theorem Ok.exists_has [Inhabited ν] (hC : C.Ok) : ∃ β : κ → ν, C.Has β := by
  classical
  let L := C.blocks.flatMap fun b => b.1.zip b.2
  have hL : L.map Prod.fst = C.keys := by
    simp only [L, List.map_flatMap]
    exact flatMap_eq _ fun b hb => (map_fst_zip b.1 b.2 (hC.len b hb)).1
  refine ⟨fun k => (L.lookup k).getD default, fun b hb => ?_⟩
  obtain ⟨h1, h2⟩ := map_fst_zip b.1 b.2 (hC.len b hb)
  have : b.1.map (fun k => (L.lookup k).getD default) = (b.1.zip b.2).map Prod.snd := by
    conv => lhs; rw [← h1]
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    have hpL : p ∈ L := List.mem_flatMap.2 ⟨b, hb, hp⟩
    simp only [Function.comp, lookup_of_mem (hL ▸ hC.keys) (show (p.1, p.2) ∈ L from hpL), Option.getD_some]
  rw [this, h2]

end Pool

namespace Pool

variable {κ' ν' : Type} [DecidableEq κ'] [DecidableEq ν']

/-- The pool with its keys and names renamed. -/
def map (f : κ → κ') (g : ν → ν') (P : Pool κ ν) : Pool κ' ν' := ⟨P.blocks.map fun b => (b.1.map f, b.2.map g)⟩

theorem erase_map_of_inj {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    (a : α) : (l : List α) → (l.map f).erase (f a) = (l.erase a).map f
  | [] => rfl
  | b :: l => by
    by_cases h : b = a
    · subst h; simp
    · have : f b ≠ f a := fun e => h (hf _ _ e)
      simp [h, this, erase_map_of_inj hf a l]

theorem contains_map_of_inj {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    (a : α) (l : List α) : (l.map f).contains (f a) = l.contains a := by
  simp only [List.contains_eq_mem, List.mem_map, decide_eq_decide]
  exact ⟨fun ⟨b, hb, e⟩ => hf _ _ e ▸ hb, fun h => ⟨a, h, rfl⟩⟩

/-- Renaming one to one commutes with narrowing. -/
theorem narrow_map {f : κ → κ'} {g : ν → ν'} (hf : ∀ a b, f a = f b → a = b) (hg : ∀ a b, g a = g b → a = b)
    (P : Pool κ ν) (k : κ) (s : ν) : (P.map f g).narrow (f k) (g s) = (P.narrow k s).map f g := by
  simp only [map, narrow, List.flatMap_map, List.map_flatMap, mk.injEq]
  refine flatMap_eq _ fun b _ => ?_
  simp only [contains_map_of_inj hf, erase_map_of_inj hf, erase_map_of_inj hg, List.isEmpty_map]
  split
  · split <;> simp
  · simp

/-- Narrowing by a key no block holds leaves the blocks. -/
theorem narrow_none {P : Pool κ ν} {k : κ} (h : ∀ b ∈ P.blocks, k ∉ b.1) (s : ν) : P.narrow k s = P := by
  simp only [narrow]
  conv => rhs; rw [show P = ⟨P.blocks.flatMap fun b => [b]⟩ by simp]
  congr 1
  exact flatMap_eq _ fun b hb => by simp [h b hb]

theorem narrow_append (A B : List (List κ × List ν)) (k : κ) (s : ν) :
    (⟨A ++ B⟩ : Pool κ ν).narrow k s = ⟨(Pool.narrow ⟨A⟩ k s).blocks ++ (Pool.narrow ⟨B⟩ k s).blocks⟩ := by
  simp [narrow, List.flatMap_append]

theorem mapM_option_map {α β γ : Type} (F : α → Option β) (h : β → γ) : (l : List α) →
    l.mapM (fun x => (F x).map h) = (l.mapM F).map (List.map h)
  | [] => rfl
  | x :: l => by
    simp only [List.mapM_cons, mapM_option_map F h l]
    cases F x <;> cases l.mapM F <;> rfl

/-- Renaming one to one commutes with narrowing by a window fact whose keys and names are the renamed ones. -/
theorem refine1_map {f : κ → κ'} {g : ν → ν'} (P : Pool κ ν) {K : List κ'} {N : List ν'} {K0 : List κ} {N0 : List ν}
    (hK : ∀ x, K0.contains x = K.contains (f x)) (hN : ∀ s, N0.contains s = N.contains (g s)) :
    (P.map f g).refine1 (K, N) = (P.refine1 (K0, N0)).map (·.map f g) := by
  have hs : ∀ b : List κ × List ν, splitBy K N (b.1.map f, b.2.map g) =
      (splitBy K0 N0 b).map (List.map fun b => (b.1.map f, b.2.map g)) := fun b => by
    have e1 : (b.1.map f).filter (K.contains ·) = (b.1.filter (K0.contains ·)).map f := by
      rw [List.filter_map]; congr 1; congr 1; funext x; simp only [Function.comp_def, hK]
    have e2 : (b.2.map g).filter (N.contains ·) = (b.2.filter (N0.contains ·)).map g := by
      rw [List.filter_map]; congr 1; congr 1; funext x; simp only [Function.comp_def, hN]
    have e3 : (b.1.map f).filter (!K.contains ·) = (b.1.filter (!K0.contains ·)).map f := by
      rw [List.filter_map]; congr 1; congr 1; funext x; simp only [Function.comp_def, hK]
    have e4 : (b.2.map g).filter (!N.contains ·) = (b.2.filter (!N0.contains ·)).map g := by
      rw [List.filter_map]; congr 1; congr 1; funext x; simp only [Function.comp_def, hN]
    unfold splitBy
    simp only [inK, inN, outK, outN, e1, e2, e3, e4, List.length_map]
    by_cases hl : (b.1.filter (K0.contains ·)).length = (b.2.filter (N0.contains ·)).length
    · simp only [hl, ↓reduceIte, Option.map_some, List.filter_cons, List.filter_nil, List.isEmpty_map]
      split <;> split <;> rfl
    · simp only [hl, ↓reduceIte, Option.map_none]
  simp only [refine1, map, List.mapM_map, Function.comp_def, hs, mapM_option_map, Option.map_map]
  cases P.blocks.mapM (splitBy K0 N0) <;> simp [List.map_flatten]

theorem refine1_append (A B : List (List κ × List ν)) (c : List κ × List ν) :
    (⟨A ++ B⟩ : Pool κ ν).refine1 c =
      ((Pool.refine1 ⟨A⟩ c).bind fun a => (Pool.refine1 ⟨B⟩ c).map fun b => ⟨a.blocks ++ b.blocks⟩) := by
  simp only [refine1, List.mapM_append]
  cases List.mapM (splitBy c.1 c.2) A <;> cases List.mapM (splitBy c.1 c.2) B <;> simp

omit [DecidableEq κ] [DecidableEq ν] [DecidableEq κ'] [DecidableEq ν'] in
theorem keys_map (f : κ → κ') (g : ν → ν') (P : Pool κ ν) : (P.map f g).keys = P.keys.map f := by
  simp [map, keys, List.map_flatMap, List.flatMap_map]

omit [DecidableEq κ] [DecidableEq ν] [DecidableEq κ'] [DecidableEq ν'] in
theorem names_map (f : κ → κ') (g : ν → ν') (P : Pool κ ν) : (P.map f g).names = P.names.map g := by
  simp [map, names, List.map_flatMap, List.flatMap_map]

omit [DecidableEq κ] [DecidableEq ν] [DecidableEq κ'] [DecidableEq ν'] in
theorem perm_map_iff_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) {l l' : List α} :
    (l.map f).Perm (l'.map f) ↔ l.Perm l' := by
  classical
  refine ⟨fun h => ?_, fun h => h.map f⟩
  cases l with
  | nil =>
    have := h.length_eq
    simp only [List.map_nil, List.length_nil, List.length_map] at this
    rw [List.eq_nil_of_length_eq_zero this.symm]
  | cons a t =>
    let g : β → α := fun y => if h : ∃ x, f x = y then h.choose else a
    have hgf : ∀ x, g (f x) = x := fun x => by
      have hx : ∃ x', f x' = f x := ⟨x, rfl⟩
      simp only [g, hx, dite_true]; exact hf _ _ hx.choose_spec
    have := h.map g
    simpa [Function.comp_def, hgf] using this

omit [DecidableEq κ] [DecidableEq ν] [DecidableEq κ'] [DecidableEq ν'] in
theorem ok_map {f : κ → κ'} {g : ν → ν'} (hf : ∀ a b, f a = f b → a = b) (hg : ∀ a b, g a = g b → a = b)
    {P : Pool κ ν} : (P.map f g).Ok ↔ P.Ok := by
  have hm : ∀ b, b ∈ (P.map f g).blocks ↔ ∃ b0 ∈ P.blocks, b = (b0.1.map f, b0.2.map g) := fun b => by
    simp [map, eq_comm]
  constructor
  · intro h
    refine ⟨?_, ?_, fun b hb => ?_⟩
    · have := h.keys; rw [keys_map] at this; exact List.Pairwise.of_map f (fun _ _ h e => h (congrArg f e)) this
    · have := h.names; rw [names_map] at this; exact List.Pairwise.of_map g (fun _ _ h e => h (congrArg g e)) this
    · simpa using h.len _ ((hm _).2 ⟨b, hb, rfl⟩)
  · intro h
    refine ⟨?_, ?_, fun b hb => ?_⟩
    · rw [keys_map]; exact nodup_map_of_inj h.keys fun a _ b _ => hf a b
    · rw [names_map]; exact nodup_map_of_inj h.names fun a _ b _ => hg a b
    · obtain ⟨b0, hb0, rfl⟩ := (hm b).1 hb; simpa using h.len b0 hb0

omit [DecidableEq κ] [DecidableEq ν] [DecidableEq κ'] [DecidableEq ν'] in
theorem has_map {f : κ → κ'} {g : ν → ν'} (hg : ∀ a b, g a = g b → a = b) {β' : κ' → ν'} {β : κ → ν}
    (hβ : ∀ k, β' (f k) = g (β k)) {P : Pool κ ν} : (P.map f g).Has β' ↔ P.Has β := by
  have e : ∀ l : List κ, (l.map f).map β' = (l.map β).map g := fun l => by simp [Function.comp_def, hβ]
  simp only [Has, map, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, e,
    perm_map_iff_of_inj hg]

omit [DecidableEq κ] [DecidableEq ν] in
theorem keys_append (A B : List (List κ × List ν)) : (⟨A ++ B⟩ : Pool κ ν).keys = Pool.keys ⟨A⟩ ++ Pool.keys ⟨B⟩ := by
  simp [keys]

omit [DecidableEq κ] [DecidableEq ν] in
theorem names_append (A B : List (List κ × List ν)) : (⟨A ++ B⟩ : Pool κ ν).names = Pool.names ⟨A⟩ ++ Pool.names ⟨B⟩ := by
  simp [names]

omit [DecidableEq κ] [DecidableEq ν] in
theorem has_append {β : κ → ν} (A B : List (List κ × List ν)) :
    (⟨A ++ B⟩ : Pool κ ν).Has β ↔ Pool.Has β ⟨A⟩ ∧ Pool.Has β ⟨B⟩ := by
  simp only [Has, List.mem_append]
  exact ⟨fun h => ⟨fun b hb => h b (.inl hb), fun b hb => h b (.inr hb)⟩, fun h b hb => hb.elim (h.1 b) (h.2 b)⟩

omit [DecidableEq κ] [DecidableEq ν] in
/-- Two pools of disjoint keys and disjoint names are in form together exactly when each is. -/
theorem ok_append {A B : List (List κ × List ν)} (hk : ∀ k ∈ Pool.keys ⟨A⟩, k ∉ Pool.keys ⟨B⟩)
    (hn : ∀ s ∈ Pool.names ⟨A⟩, s ∉ Pool.names ⟨B⟩) : (⟨A ++ B⟩ : Pool κ ν).Ok ↔ Pool.Ok ⟨A⟩ ∧ Pool.Ok ⟨B⟩ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [keys_append, List.nodup_append] at h1
    rw [names_append, List.nodup_append] at h2
    exact ⟨⟨h1.1, h2.1, fun b hb => h3 b (List.mem_append_left _ hb)⟩,
      ⟨h1.2.1, h2.2.1, fun b hb => h3 b (List.mem_append_right _ hb)⟩⟩
  · rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩
    refine ⟨?_, ?_, fun b hb => (List.mem_append.1 hb).elim (a3 b) (b3 b)⟩
    · rw [keys_append, List.nodup_append]
      exact ⟨a1, b1, fun x hx y hy e => hk x hx (e ▸ hy)⟩
    · rw [names_append, List.nodup_append]
      exact ⟨a2, b2, fun x hx y hy e => hn x hx (e ▸ hy)⟩

omit [DecidableEq κ] [DecidableEq ν] in
@[simp] theorem eta (P : Pool κ ν) : (⟨P.blocks⟩ : Pool κ ν) = P := rfl

/-- The decided bindings: each block of one key and one name. -/
def decided (P : Pool κ ν) : List (κ × ν) := P.blocks.filterMap fun
  | ([k], [s]) => some (k, s)
  | _ => none

omit [DecidableEq κ] [DecidableEq ν] in
theorem mem_decided {P : Pool κ ν} {k : κ} {s : ν} : (k, s) ∈ P.decided ↔ ([k], [s]) ∈ P.blocks := by
  simp only [decided, List.mem_filterMap]
  constructor
  · rintro ⟨b, hb, h⟩
    match b, h with
    | ([_], [_]), h => cases h; exact hb
  · intro h; exact ⟨_, h, rfl⟩

end Pool

end Tazuna.Trace
