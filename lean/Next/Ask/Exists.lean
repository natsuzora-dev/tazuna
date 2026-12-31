import Next.Ask.EvalSound
import Next.Ask.Unknown

/-! **There is a reading for every state.** For values of any types, each unknown under a name of
its own, one reading makes `unknown` stand for each of them at once. Without it `eval_sound` could
speak of nothing.

The names of an unknown's symbols are the way to a part of the value, with a dot between the steps;
`held` walks that way, and the arguments of the symbol are the keys and indexes on it. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

/-! ## A name, taken apart -/

/-- The pieces between the dots. -/
def pieces : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = '.' then [] :: pieces cs
    else match pieces cs with
      | [] => [[c]]
      | p :: ps => (c :: p) :: ps

def noDot (s : List Char) : Prop := ∀ c, c ∈ s → c ≠ '.'

/-- What follows a name where the way goes on. -/
def dotted (path : List (List Char)) : List Char := path.flatMap ('.' :: ·)

theorem pieces_dotted : ∀ {path : List (List Char)} {a : List Char}, noDot a →
    (∀ p, p ∈ path → noDot p) → pieces (a ++ dotted path) = a :: path
  | [], [], _, _ => rfl
  | q :: path, [], _, hp => by
      have := pieces_dotted (path := path) (hp q (by simp)) fun p h => hp p (by simp [h])
      simp only [dotted, List.flatMap_cons, List.nil_append, List.cons_append] at this ⊢
      rw [pieces, ite_eq_left rfl, this]
  | path, c :: a, ha, hp => by
      have := pieces_dotted (path := path) (a := a) (fun c h => ha c (by simp [h])) hp
      rw [List.cons_append, pieces, ite_eq_right (ha c (by simp)), this]

theorem noDot_toString (n : Nat) : noDot (toString n).toList := fun c hc he => by
  have := digit_of_repr hc
  rw [he] at this
  exact absurd this (by decide)

/-! ## What the symbols hold -/

mutual

/-- What the symbol at the end of this way into a value holds, at these keys and indexes. -/
def held : Ty → Val → List (List Char) → List SVal → SVal
  | .atom a, v, _, _ => toSVal (.atom a) v
  | .data dn cs, v, path, as =>
      if (Ty.data dn cs).simple then toSVal (.data dn cs) v
      else match v, path with
        | .con k xs, p :: path => if p = "ctor".toList then .num k else heldCtor cs k xs path as
        | _, _ => default
  | .list _, v, _, [] => .num v.elems.length
  | .list a, v, path, i :: as => match v.elems[i.toInt.toNat]? with
      | some u => held a u path.tail as
      | none => default
  | .bag _, v, _, [] => .num v.items.length
  | .bag a, v, path, i :: as => match v.items[i.toInt.toNat]? with
      | some u => held a u path.tail as
      | none => default
  | .table k v, t, p :: path, x :: as =>
      if p = "has".toList then .tf (rowAt k t.rows x).isSome
      else match rowAt k t.rows x with
        | some e => held v e.2 path as
        | none => default
  | .table _ _, _, _, _ => default

def heldCtor : Ctors → Nat → List Val → List (List Char) → List SVal → SVal
  | .nil, _, _, _, _ => default
  | .cons _ fs _, 0, xs, path, as => heldFields fs 0 xs path as
  | .cons _ _ r, k + 1, xs, path, as => heldCtor r k xs path as

/-- The field the way starts with, where the first of these is field `j`. -/
def heldFields : Fields → Nat → List Val → List (List Char) → List SVal → SVal
  | .cons _ t r, j, x :: xs, p :: path, as =>
      if p = (toString j).toList then held t x path as else heldFields r (j + 1) xs (p :: path) as
  | _, _, _, _, _ => default

end

/-! ## A reading that holds a value at a site -/

variable {I : Interp} {w : World}

/-- Below a site, given the values of its arguments, each symbol holds what `h` says of the rest of
the way, where that is of the symbol's sort; and which keys a table holds, where those are few. -/
structure Below (I : Interp) (name : String) (vals : List SVal)
    (h : List (List Char) → List SVal → SVal) : Prop where
  value : ∀ (path : List (List Char)) (full : String) (dom : List Srt) (cod : Srt)
    (more : List SVal), (∀ p, p ∈ path → noDot p) → full.toList = name.toList ++ dotted path →
    (h path more).Has cod → I.app (.fn full dom cod) (vals ++ more) = h path more
  keys : ∀ (path : List (List Char)) (full : String) (outer : List Srt) (key : Srt)
    (more : List SVal) (x : SVal), (∀ p, p ∈ path → noDot p) →
    full.toList = name.toList ++ dotted path → (h path (more ++ [x])).Has .bool →
    (Few fun v => (h path (more ++ [v])).toBool = true) →
    I.app (.keys full outer key) (vals ++ more ++ [x]) = h path (more ++ [x])

theorem Below.step {name : String} {vals ys : List SVal} {h g : List (List Char) → List SVal → SVal}
    (hb : Below I name vals h) (p : String) (hp : noDot p.toList)
    (hg : ∀ path more, h (p.toList :: path) (ys ++ more) = g path more) :
    Below I (name ++ "." ++ p) (vals ++ ys) g := by
  have hn : ∀ {path : List (List Char)}, (∀ q, q ∈ path → noDot q) →
      ∀ q, q ∈ p.toList :: path → noDot q := fun hn q hq =>
    (List.mem_cons.1 hq).elim (fun e => e ▸ hp) (hn q)
  have hf : ∀ {path : List (List Char)} {full : String},
      full.toList = (name ++ "." ++ p).toList ++ dotted path →
      full.toList = name.toList ++ dotted (p.toList :: path) := fun hf => by
    rw [hf]; simp [String.toList_append, dotted]
  constructor
  · intro path full dom cod more h₁ h₂ hh
    have := hb.value _ full dom cod (ys ++ more) (hn h₁) (hf h₂) (by rw [hg]; exact hh)
    rwa [hg, ← List.append_assoc] at this
  · intro path full outer key more x h₁ h₂ hh hk
    simp only [← hg, ← List.append_assoc] at hh hk ⊢
    rw [List.append_assoc vals ys more]
    exact hb.keys _ full outer key (ys ++ more) x (hn h₁) (hf h₂) hh hk

theorem Below.den {s : Site} {vals : List SVal} {h : List (List Char) → List SVal → SVal}
    {srt : Srt} (hb : Below I s.name vals h) (hs : DenL I w s.args vals)
    (hh : SVal.Has (h [] []) srt) : Den I w (s.value srt) (h [] []) := by
  have := hb.value [] s.name s.srts srt [] (by simp) (by simp [dotted]) hh
  rw [List.append_nil] at this
  exact this ▸ den_at hs

/-- The same one name further on. -/
theorem Below.part {s : Site} {vals : List SVal} {h : List (List Char) → List SVal → SVal}
    {srt : Srt} (hb : Below I s.name vals h) (hs : DenL I w s.args vals) (p : String)
    (hp : noDot p.toList) (hh : SVal.Has (h [p.toList] []) srt) :
    Den I w ((s.part p).value srt) (h [p.toList] []) := by
  have hb := hb.step (ys := []) (g := fun path => h (p.toList :: path)) p hp fun _ _ => rfl
  rw [List.append_nil] at hb
  exact Below.den (s := s.part p) hb hs hh

/-- An entry of an unknown value holds where its place is the one the number tells. -/
theorem entry_unknown {s : Site} {n j : Nat} {l : String} {fs : Fields} {r : Ctors}
    (ht : Den I w ((s.part "ctor").value .int) (.num n)) (hl : r = .nil → n ≤ j) :
    ∃ c, unknownEntries s (.cons l fs r) j =
        .present c (unknownFields (s.part (toString j)) fs 0) (unknownEntries s r (j + 1)) ∧
      Den I w c (.tf (n == j)) := by
  cases j with
  | zero =>
    cases r with
    | nil =>
      refine ⟨_, rfl, ?_⟩
      have := hl rfl
      rw [show (n == 0) = true from beq_iff_eq.2 (by omega)]
      exact den_bool _
    | cons _ _ _ =>
      refine ⟨_, rfl, ?_⟩
      have := den_le ht (den_int 0)
      rwa [show decide ((n : Int) ≤ 0) = (n == 0) by rw [Bool.eq_iff_iff]; simp] at this
  | succ j =>
    cases r with
    | nil =>
      refine ⟨_, rfl, ?_⟩
      have := den_le (den_int ((j + 1 : Nat) : Int)) ht
      have hl := hl rfl
      rwa [show decide (((j + 1 : Nat) : Int) ≤ n) = (n == j + 1) by
        rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]; omega] at this
    | cons _ _ _ =>
      refine ⟨_, rfl, ?_⟩
      exact den_eq ht (den_int _) (by rw [beq_iff_eq, SVal.num.injEq]; omega)

theorem noEntry_unknown {s : Site} {n : Nat}
    (ht : Den I w ((s.part "ctor").value .int) (.num n)) : ∀ {cs : Ctors} {j : Nat}, n < j →
    NoEntry I w (unknownEntries s cs j)
  | .nil, _, _ => by rw [unknownEntries]; trivial
  | .cons _ _ _, j, hj => by
      obtain ⟨c, he, hc⟩ := entry_unknown ht (l := _) (fs := _) (r := _) (j := j) fun _ => by omega
      rw [he]
      rw [show (n == j) = false from beq_eq_false_iff_ne.2 (by omega)] at hc
      exact ⟨hc, noEntry_unknown ht (by omega)⟩

private theorem dot_word {s : String} (h : s.toList.all (· != '.') = true) : noDot s.toList :=
  fun c hc he => by
    have := List.all_eq_true.1 h c hc
    rw [he] at this
    exact absurd this (by decide)

private theorem not_ctor (i : Nat) : (toString i).toList ≠ "ctor".toList := fun h => by
  have : 'c' ∈ (toString i).toList := h ▸ by decide
  exact absurd (digit_of_repr this) (by decide)

mutual

/-- **Where a reading holds a value at a site, `unknown` there stands for it.** -/
theorem rel_unknown : ∀ {t : Ty} {w : World} {v : Val} {s : Site}
    {vals : List SVal}, Val.Has t v → DenL I w s.args vals → Below I s.name vals (held t v) →
    Rel I t w v (unknown s t)
  | .atom a, _, _, s, _, hv, hs, hb => by
      rw [unknown]
      have := hb.den hs (srt := srtOf (.atom a))
        (by rw [held]; exact toSVal_has (simple_atom a) hv)
      rw [held] at this
      exact rel_opaque.2 this
  | .data dn cs, w, v, s, vals, hv, hs, hb => by
      rw [unknown]
      by_cases hsimple : (Ty.data dn cs).simple = true
      · have he : held (.data dn cs) v [] [] = toSVal (.data dn cs) v := by
          unfold held; rw [ite_eq_left hsimple]
        have := hb.den hs (srt := srtOf (.data dn cs))
          (by rw [he]; exact toSVal_has hsimple hv)
        rw [he] at this
        rw [dite_eq_left hsimple]
        exact rel_opaque.2 this
      · rw [dite_eq_right hsimple]
        obtain ⟨k, xs, rfl, hc⟩ := has_data hv
        have hh : ∀ p path as, held (.data dn cs) (.con k xs) (p :: path) as =
            if p = "ctor".toList then .num k else heldCtor cs k xs path as := fun p path as => by
          rw [held, ite_eq_right hsimple]
        have ht := hb.part hs (srt := .int) "ctor" (dot_word (by decide))
          (by rw [hh, ite_eq_left rfl]; trivial)
        rw [hh, ite_eq_left rfl] at ht
        refine ⟨k, xs, rfl, relEntries_unknown (j := 0) hc hs (by simpa using ht) fun i => ?_⟩
        have := hb.step (ys := []) (g := heldCtor cs k xs) (toString i) (noDot_toString i)
          fun path as => by rw [hh, ite_eq_right (not_ctor i)]; rfl
        rwa [List.append_nil] at this
  | .list a, w, v, s, vals, hv, hs, hb => by
      cases v <;> try (simp [Val.Has] at hv; done)
      rename_i xs
      rw [unknown]
      refine ⟨xs, rfl, relList_seq ▸ ⟨?_, fun w' x i u hw hi hx => ?_⟩⟩
      · have := hb.part hs (srt := .int) "len" (dot_word (by decide)) (by rw [held]; trivial)
        rw [held] at this; exact this
      · refine rel_unknown (has_list hv u (List.mem_of_getElem? hi))
          ((hs.mono hw).append (.cons hx .nil)) (hb.step "item" (dot_word (by decide)) ?_)
        intro path as
        rw [List.singleton_append, held]
        simp only [Val.elems, SVal.toInt, Int.toNat_natCast, hi, List.tail_cons]
  | .bag a, w, v, s, vals, hv, hs, hb => by
      cases v <;> try (simp [Val.Has] at hv; done)
      rename_i xs
      rw [unknown]
      refine ⟨xs, rfl, relParts_indexed (a := a) ⟨?_, fun w' x i u hw hi hx => ?_⟩⟩
      · have := hb.part hs (srt := .int) "size" (dot_word (by decide)) (by rw [held]; trivial)
        rw [held] at this; exact this
      · refine rel_unknown (has_bag hv u (List.mem_of_getElem? hi))
          ((hs.mono hw).append (.cons hx .nil)) (hb.step "item" (dot_word (by decide)) ?_)
        intro path as
        rw [List.singleton_append, held]
        simp only [Val.items, SVal.toInt, Int.toNat_natCast, hi, List.tail_cons]
  | .table k v, w, t, s, vals, hv, hs, hb => by
      cases t <;> try (simp [Val.Has] at hv; done)
      rename_i rows
      obtain ⟨_, hrow⟩ := has_rows hv
      rw [unknown]
      refine rel_table ((relTable_iff hrow).2 fun w' x sv hw hx => ?_)
      have hs' := (hs.mono hw).append (.cons hx .nil)
      have at_ : ∀ sv, held (.table k v) (.tbl rows) ["has".toList] [sv] =
          .tf (rowAt k rows sv).isSome := fun sv => by rw [held, ite_eq_left rfl, Val.rows]
      have hh : Den I w' (s.hasKey (srtOf k) x) (.tf (rowAt k rows sv).isSome) := by
        have := hb.keys ["has".toList] (s.part "has").name s.srts (srtOf k) [] sv
          (fun p hp => List.mem_singleton.1 hp ▸ dot_word (s := "has") (by decide)) (by simp [Site.part, String.toList_append, dotted])
          (by rw [List.nil_append, at_]; trivial) ⟨rows.map (toSVal k ·.1), fun u hu => by
            simp only [List.nil_append, at_] at hu
            obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hu
            exact List.mem_map.2 ⟨e, mem_of_rowAt he⟩⟩
        rw [List.nil_append, List.append_nil, at_] at this
        exact this ▸ den_at hs'
      cases hf : rowAt k rows sv with
      | none => rw [hf] at hh; exact hh
      | some e =>
        rw [hf] at hh
        refine ⟨hh, rel_unknown (hrow.value e (mem_of_rowAt hf).1) hs'
          (hb.step "at" (dot_word (by decide)) fun path as => ?_)⟩
        rw [List.singleton_append, held, ite_eq_right (by decide)]
        simp only [Val.rows, hf]

theorem relEntries_unknown : ∀ {cs : Ctors} {w : World} {k j : Nat}
    {xs : List Val} {s : Site} {vals : List SVal}, Val.HasCtors cs k xs → DenL I w s.args vals →
    Den I w ((s.part "ctor").value .int) (.num (j + k : Nat)) →
    (∀ i : Nat, Below I (s.part (toString i)).name vals (heldCtor cs k xs)) →
    RelEntries I cs w k xs (unknownEntries s cs j)
  | .nil, _, _, _, _, _, _, hc, _, _, _ => by simp [Val.HasCtors] at hc
  | .cons l fs r, w, 0, j, xs, s, vals, hc, hs, ht, hb => by
      obtain ⟨c, he, hd'⟩ := entry_unknown (l := l) (fs := fs) (r := r) (j := j) ht fun _ => Nat.le_refl _
      rw [he]
      rw [show (j + 0 == j) = true by simp] at hd'
      rw [Val.HasCtors] at hc
      refine ⟨hd', relFields_unknown (s := s.part (toString j)) hc hs fun i _ => ?_,
        noEntry_unknown ht (by omega)⟩
      have := (hb j).step (ys := []) (g := fun path => heldFields fs 0 xs ((toString i).toList :: path))
        (toString i) (noDot_toString i) fun _ _ => by rw [heldCtor]; rfl
      rwa [List.append_nil] at this
  | .cons l fs r, w, k + 1, j, xs, s, vals, hc, hs, ht, hb => by
      rw [Val.HasCtors] at hc
      obtain ⟨c, he, hd'⟩ := entry_unknown (l := l) (fs := fs) (r := r) (j := j) ht fun h => by
        subst h; simp [Val.HasCtors] at hc
      rw [he]
      rw [show (j + (k + 1) == j) = false from beq_eq_false_iff_ne.2 (by omega)] at hd'
      refine ⟨hd', relEntries_unknown hc hs
        (by rwa [show j + 1 + k = j + (k + 1) by omega]) fun i => ?_⟩
      have := hb i
      rwa [show heldCtor (.cons l fs r) (k + 1) xs = heldCtor r k xs by
        funext path as; rw [heldCtor]] at this

theorem relFields_unknown : ∀ {fs : Fields} {w : World} {j : Nat}
    {xs : List Val} {s : Site} {vals : List SVal}, Val.HasFields fs xs → DenL I w s.args vals →
    (∀ i : Nat, j ≤ i → Below I (s.part (toString i)).name vals
      (fun path => heldFields fs j xs ((toString i).toList :: path))) →
    RelFields I fs w xs (unknownFields s fs j)
  | .nil, _, _, [], _, _, _, _, _ => rfl
  | .nil, _, _, _ :: _, _, _, h, _, _ => by simp [Val.HasFields] at h
  | .cons _ _ _, _, _, [], _, _, h, _, _ => by simp [Val.HasFields] at h
  | .cons l t r, w, j, x :: xs, s, vals, h, hs, hb => by
      rw [Val.HasFields] at h
      rw [unknownFields]
      refine ⟨rel_unknown (s := s.part (toString j)) h.1 hs ?_, relFields_unknown h.2 hs fun i hi => ?_⟩
      · have := hb j (Nat.le_refl _)
        rwa [show (fun path => heldFields (.cons l t r) j (x :: xs) ((toString j).toList :: path)) =
          held t x by funext path as; rw [heldFields, ite_eq_left rfl]] at this
      · have := hb i (by omega)
        rwa [show (fun path => heldFields (.cons l t r) j (x :: xs) ((toString i).toList :: path)) =
          fun path => heldFields r (j + 1) xs ((toString i).toList :: path) by
            funext path as
            rw [heldFields, ite_eq_right fun h => by have := toString_inj h; omega]] at this

end

/-! ## A state -/

/-- What is not known, each under its name: a state, a message, the arguments of a function. -/
abbrev Unknowns := List (String × Ty)

namespace Unknowns

abbrev tys (us : Unknowns) : List Ty := us.map (·.2)

def shapes : (us : Unknowns) → Env Shape us.tys
  | [] => PUnit.unit
  | (n, t) :: us => (unknown ⟨n, [], []⟩ t, shapes us)

/-- Each has a name of its own, and none holds a dot, which parts the steps of a symbol's name. -/
def Named (us : Unknowns) : Prop := (us.map (·.1)).Nodup ∧ ∀ u, u ∈ us → noDot u.1.toList

/-- What the symbols hold, the first step the name of the unknown. -/
def held : (us : Unknowns) → Env Run us.tys → List (List Char) → List SVal → SVal
  | (n, t) :: us, e, p :: path, as =>
      if p = n.toList then Ask.held t e.1 path as else held us e.2 (p :: path) as
  | _, _, _, _ => default

end Unknowns

open Classical in
/-- The reading in which the unknowns are these values. A symbol asked for at a sort it does not
hold a value of, as one of a part that is not there may be, is a
fixed value of the sort. No table holds a key by it that is not among finitely many. -/
noncomputable def readingOf (us : Unknowns) (e : Env Run us.tys) : Interp where
  app
    | .fn name _ cod, xs =>
        let v := us.held e (pieces name.toList) xs
        if v.Has cod then v else cod.junk
    | .keys name _ _, xs =>
        let has := fun xs => (us.held e (pieces name.toList) xs).toBool
        .tf (has xs && decide (Few fun v => has (xs.dropLast ++ [v]) = true))
  has f xs := by
    cases f with
    | fn _ _ cod => dsimp only; split; assumption; exact cod.junk_has
    | keys _ _ _ => trivial
  few name _ _ xs := by
    by_cases h : Few fun v => (us.held e (pieces name.toList) (xs ++ [v])).toBool = true
    · exact h.imp fun ys hy v hv => hy v (by simp_all [SVal.toBool])
    · exact ⟨[], fun v hv => by simp_all [SVal.toBool]⟩

theorem envRel_shapes : ∀ {us : Unknowns} {e : Env Run us.tys},
    us.Named → EnvHas e →
    (∀ u, u ∈ us → Below I u.1 [] (fun path => us.held e (u.1.toList :: path))) →
    EnvRel I w e us.shapes
  | [], _, _, _, _ => trivial
  | (n, t) :: us, e, hn, he, hb => by
      refine ⟨rel_unknown (s := ⟨n, [], []⟩) he.1 .nil ?_,
        envRel_shapes ⟨(List.nodup_cons.1 hn.1).2, fun u hu => hn.2 u (by simp [hu])⟩ he.2
          fun u hu => ?_⟩
      · have := hb (n, t) (by simp)
        rwa [show (fun path => Unknowns.held ((n, t) :: us) e (n.toList :: path)) = held t e.1 by
          funext path as; rw [Unknowns.held, ite_eq_left rfl]] at this
      · have := hb u (by simp [hu])
        have hne : u.1.toList ≠ n.toList := fun h =>
          (List.nodup_cons.1 hn.1).1 (List.mem_map.2 ⟨u, hu, String.toList_inj.1 h⟩)
        rwa [show (fun path => Unknowns.held ((n, t) :: us) e (u.1.toList :: path)) =
            fun path => Unknowns.held us e.2 (u.1.toList :: path) by
          funext path as; rw [Unknowns.held, ite_eq_right hne]] at this

/-- **Every state has a reading**: for values of any types, each unknown under a name of its own,
there is one reading in which `unknown` stands for all of them at once. -/
theorem exists_reading {us : Unknowns} (hn : us.Named) {e : Env Run us.tys} (he : EnvHas e) :
    ∃ I : Interp, ∀ w, EnvRel I w e us.shapes := by
  refine ⟨readingOf us e, fun w => envRel_shapes hn he fun u hu => ?_⟩
  have names : ∀ {path : List (List Char)} {full : String}, (∀ p, p ∈ path → noDot p) →
      full.toList = u.1.toList ++ dotted path → pieces full.toList = u.1.toList :: path :=
    fun hp hf => by rw [hf, pieces_dotted (hn.2 u hu) hp]
  constructor
  · intro path full dom cod more hp hf hh
    dsimp only [readingOf]
    rw [names hp hf, List.nil_append]
    exact ite_eq_left hh
  · intro path full outer key more x hp hf hh hk
    dsimp only [readingOf]
    rw [names hp hf, List.nil_append, List.dropLast_concat]
    obtain ⟨b, hb⟩ := SVal.has_bool hh
    rw [hb]
    refine congrArg SVal.tf ?_
    cases b
    · rfl
    · exact @decide_eq_true _ (Classical.propDecidable _) hk

end Tazuna.Ask
