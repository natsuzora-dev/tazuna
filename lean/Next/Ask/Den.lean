import Next.Ask.Shape

/-! What an expression says at a place in a formula, whatever is written further in.

A shape holds expressions that are read under binders nobody has written yet. A binder is named by
how many stand outside it, so one written later names a deeper level: an expression keeps its value
wherever the levels above its own place keep theirs. `Den` says that at once, and so weakening is
one lemma (`Den.mono`) and not a substitution. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

/-- A place: how many binders stand outside, and what each holds. -/
structure World where
  d : Nat
  ρ : Asn

/-- `w'` is further in than `w`: the binders outside `w` hold the same. -/
def World.Le (w w' : World) : Prop := w.d ≤ w'.d ∧ ∀ m, m < w.d → w'.ρ m = w.ρ m

instance : LE World := ⟨World.Le⟩

theorem World.le_refl (w : World) : w ≤ w := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem World.le_trans {a b c : World} (h : a ≤ b) (g : b ≤ c) : a ≤ c :=
  ⟨Nat.le_trans h.1 g.1, fun m hm => (g.2 m (Nat.lt_of_lt_of_le hm h.1)).trans (h.2 m hm)⟩

/-- One binder further in, which holds this value. -/
def World.bind (w : World) (v : SVal) : World := ⟨w.d + 1, w.ρ.set w.d v⟩

theorem World.le_bind (w : World) (v : SVal) : w ≤ w.bind v :=
  ⟨Nat.le_succ _, fun _ hm => Asn.set_other _ _ (Nat.ne_of_lt hm)⟩

variable {I : Interp} {w : World}

/-- **The expression has this value here and at every place further in.** -/
def Den (I : Interp) (w : World) (e : Exp) (v : SVal) : Prop :=
  ∀ ρ : Asn, (∀ m, m < w.d → ρ m = w.ρ m) → evalE I ρ e = v

theorem Den.mono {w' : World} {e : Exp} {v : SVal} (h : Den I w e v) (hw : w ≤ w') :
    Den I w' e v :=
  fun ρ hρ => h ρ fun m hm => (hρ m (Nat.lt_of_lt_of_le hm hw.1)).trans (hw.2 m hm)

theorem Den.here {e : Exp} {v : SVal} (h : Den I w e v) : evalE I w.ρ e = v := h _ fun _ _ => rfl

/-! ## Equality of values -/

mutual

theorem eqv_iff : ∀ {a b : SVal}, a.eqv b = true ↔ a = b
  | .num _, b => by cases b <;> simp [SVal.eqv]
  | .tf _, b => by cases b <;> simp [SVal.eqv]
  | .txt _, b => by cases b <;> simp [SVal.eqv]
  | .dat _ _ fs, b => by
      cases b with
      | dat _ _ gs => simp [SVal.eqv, eqvL_iff (a := fs) (b := gs), and_assoc]
      | num _ | tf _ | txt _ => simp [SVal.eqv]

theorem eqvL_iff : ∀ {a b : List SVal}, SVal.eqvL a b = true ↔ a = b
  | [], b => by cases b <;> simp [SVal.eqvL]
  | x :: xs, b => by
      cases b with
      | nil => simp [SVal.eqvL]
      | cons y ys => simp [SVal.eqvL, eqv_iff (a := x) (b := y), eqvL_iff (a := xs) (b := ys)]

end

instance : DecidableEq SVal := fun _ _ => decidable_of_iff _ eqv_iff

/-! ## One lemma for each node -/

theorem den_int (n : Int) : Den I w (.int n) (.num n) := fun _ _ => by simp [evalE]
theorem den_bool (b : Bool) : Den I w (.bool b) (.tf b) := fun _ _ => by simp [evalE]
theorem den_txt (s : String) : Den I w (.txt s) (.txt s) := fun _ _ => by simp [evalE]

theorem den_bnd (v : SVal) (s : Srt) : Den I (w.bind v) (.bnd w.d s) v := fun ρ hρ => by
  rw [evalE, hρ _ (Nat.lt_succ_self _)]; exact Asn.set_self ..

theorem den_app1 {o : SOp} {a : Exp} {x : SVal} (ha : Den I w a x) :
    Den I w (.app o [a]) (sop o [x]) := fun ρ hρ => by rw [evalE_app1, ha ρ hρ]

theorem den_app2 {o : SOp} {a b : Exp} {x y : SVal} (ha : Den I w a x) (hb : Den I w b y) :
    Den I w (.app o [a, b]) (sop o [x, y]) := fun ρ hρ => by rw [evalE_app2, ha ρ hρ, hb ρ hρ]

/-- Each expression has its value. -/
inductive DenL (I : Interp) (w : World) : List Exp → List SVal → Prop where
  | nil : DenL I w [] []
  | cons {e es v vs} (h : Den I w e v) (hs : DenL I w es vs) : DenL I w (e :: es) (v :: vs)

theorem DenL.mono {w' : World} {es : List Exp} {vs : List SVal} (h : DenL I w es vs)
    (hw : w ≤ w') : DenL I w' es vs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.mono hw) ih

theorem DenL.append {es fs : List Exp} {vs us : List SVal} (h : DenL I w es vs)
    (g : DenL I w fs us) : DenL I w (es ++ fs) (vs ++ us) := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h ih

theorem DenL.eval {es : List Exp} {vs : List SVal} (h : DenL I w es vs) {ρ : Asn}
    (hρ : ∀ m, m < w.d → ρ m = w.ρ m) : evalEL I ρ es = vs := by
  induction h with
  | nil => simp [evalEL]
  | cons h _ ih => rw [evalEL, h ρ hρ, ih]

theorem den_app {o : SOp} {es : List Exp} {vs : List SVal} (h : DenL I w es vs) :
    Den I w (.app o es) (sop o vs) := fun ρ hρ => by rw [evalE, h.eval hρ]

theorem den_at {f : FSym} {es : List Exp} {vs : List SVal} (h : DenL I w es vs) :
    Den I w (.at f es) (I.app f vs) := fun ρ hρ => by rw [evalE, h.eval hρ]

/-! Arithmetic and comparison, where the arguments are the numbers they should be. -/

theorem den_eq {a b : Exp} {x y : SVal} {r : Bool} (ha : Den I w a x) (hb : Den I w b y)
    (hr : r = true ↔ x = y) : Den I w (Exp.eq a b) (.tf r) := by
  have h := den_app2 (o := .eq) ha hb
  have : x.eqv y = r := Bool.eq_iff_iff.2 (eqv_iff.trans hr.symm)
  simpa [sop, this, Exp.eq] using h

theorem den_le {a b : Exp} {x y : Int} (ha : Den I w a (.num x)) (hb : Den I w b (.num y)) :
    Den I w (Exp.le a b) (.tf (decide (x ≤ y))) := den_app2 (o := .le) ha hb

theorem den_lt {a b : Exp} {x y : Int} (ha : Den I w a (.num x)) (hb : Den I w b (.num y)) :
    Den I w (Exp.lt a b) (.tf (decide (x < y))) := den_app2 (o := .lt) ha hb

theorem den_add {a b : Exp} {x y : Int} (ha : Den I w a (.num x)) (hb : Den I w b (.num y)) :
    Den I w (Exp.add a b) (.num (x + y)) := den_app2 (o := .add) ha hb

theorem den_sub {a b : Exp} {x y : Int} (ha : Den I w a (.num x)) (hb : Den I w b (.num y)) :
    Den I w (.app .sub [a, b]) (.num (x - y)) := den_app2 (o := .sub) ha hb

/-! The short forms. The side that does not decide the answer may be anything, since the pieces of a
shape mean nothing where their condition is false. -/

theorem Den.lit {b x : Bool} {e : Exp} (h : Den I w e (.tf x)) (g : Exp.isLit b e = true) :
    x = b := by
  have := toBool_of_isLit g I w.ρ
  rw [h.here] at this; exact this

theorem den_andS {a b : Exp} {x y : Bool} (ha : Den I w a (.tf x))
    (hb : x = true → Den I w b (.tf y)) : Den I w (Exp.andS a b) (.tf (x && y)) := by
  unfold Exp.andS
  split
  · rename_i h; cases ha.lit h; simpa using hb rfl
  split
  · rename_i _ h; cases x
    · simpa using ha
    · cases (hb rfl).lit h; simpa using ha
  split
  · rename_i _ _ h
    have h : Exp.isLit false a = true ∨ Exp.isLit false b = true := by simpa using h
    cases x
    · exact den_bool _
    · rcases h with h | h
      · cases ha.lit h
      · cases (hb rfl).lit h; exact den_bool _
  · intro ρ hρ
    rw [evalE_app2, ha ρ hρ]
    cases x
    · simp [sop, SVal.toBool]
    · rw [hb rfl ρ hρ]; simp [sop, SVal.toBool]

theorem den_orS {a b : Exp} {x y : Bool} (ha : Den I w a (.tf x))
    (hb : x = false → Den I w b (.tf y)) : Den I w (Exp.orS a b) (.tf (x || y)) := by
  unfold Exp.orS
  split
  · rename_i h; cases ha.lit h; simpa using hb rfl
  split
  · rename_i _ h; cases x
    · cases (hb rfl).lit h; simpa using ha
    · simpa using ha
  split
  · rename_i _ _ h
    have h : Exp.isLit true a = true ∨ Exp.isLit true b = true := by simpa using h
    cases x
    · rcases h with h | h
      · cases ha.lit h
      · cases (hb rfl).lit h; exact den_bool _
    · exact den_bool _
  · intro ρ hρ
    rw [evalE_app2, ha ρ hρ]
    cases x
    · rw [hb rfl ρ hρ]; simp [sop, SVal.toBool]
    · simp [sop, SVal.toBool]

theorem den_negS {a : Exp} {x : Bool} (ha : Den I w a (.tf x)) :
    Den I w (Exp.negS a) (.tf (!x)) := by
  have hn : Den I w (.app .not [a]) (.tf (!x)) := den_app1 (o := .not) ha
  unfold Exp.negS
  split
  · rename_i h; cases ha.lit h; exact den_bool _
  split
  · rename_i _ h; cases ha.lit h; exact den_bool _
  split
  · split
    · rename_i e _ _ h
      intro ρ hρ
      obtain ⟨b, hb⟩ := isCond_tf I ρ h
      have := ha ρ hρ
      rw [evalE_app1, hb] at this
      simp only [sop, SVal.toBool, SVal.tf.injEq] at this
      rw [hb, ← this, Bool.not_not]
    · exact hn
  · exact hn

theorem den_impS {a b : Exp} {x y : Bool} (ha : Den I w a (.tf x))
    (hb : x = true → Den I w b (.tf y)) : Den I w (Exp.impS a b) (.tf (!x || y)) := by
  unfold Exp.impS
  split
  · rename_i h
    have h : Exp.isLit false a = true ∨ Exp.isLit true b = true := by simpa using h
    cases x
    · exact den_bool _
    · rcases h with h | h
      · cases ha.lit h
      · cases (hb rfl).lit h; exact den_bool _
  split
  · rename_i _ h; cases ha.lit h; simpa using hb rfl
  split
  · rename_i _ _ h; cases x
    · exact den_negS ha
    · cases (hb rfl).lit h; exact den_negS ha
  · intro ρ hρ
    rw [evalE_app2, ha ρ hρ]
    cases x
    · simp [sop, SVal.toBool]
    · rw [hb rfl ρ hρ]; simp [sop, SVal.toBool]

theorem den_iteV {c a b : Exp} {x : Bool} {v : SVal} (hc : Den I w c (.tf x))
    (ha : x = true → Den I w a v) (hb : x = false → Den I w b v) :
    Den I w (Exp.iteV c a b) v := fun ρ hρ => by
  rw [evalE_iteV, hc ρ hρ]
  cases x
  · exact hb rfl ρ hρ
  · exact ha rfl ρ hρ

theorem den_iteS {c a b : Exp} {x y : Bool} (hc : Den I w c (.tf x))
    (ha : x = true → Den I w a (.tf y)) (hb : x = false → Den I w b (.tf y)) :
    Den I w (Exp.iteS c a b) (.tf y) := by
  unfold Exp.iteS
  split
  · rename_i h; cases hc.lit h; exact ha rfl
  split
  · rename_i _ h; cases hc.lit h; exact hb rfl
  split
  · rename_i _ _ h
    have := den_andS (y := y) hc ha
    cases x
    · cases (hb rfl).lit h; simpa using this
    · simpa using this
  split
  · rename_i _ _ _ h
    have := den_orS (y := y) hc hb
    cases x
    · simpa using this
    · cases (ha rfl).lit h; simpa using this
  · intro ρ hρ
    rw [evalE_app3, hc ρ hρ]
    cases x
    · exact hb rfl ρ hρ
    · exact ha rfl ρ hρ

/-! ## Quantifiers and aggregates -/

theorem bind_agree {ρ : Asn} (hρ : ∀ m, m < w.d → ρ m = w.ρ m) (v : SVal) :
    ∀ m, m < (w.bind v).d → (ρ.set w.d v) m = (w.bind v).ρ m := fun m hm => by
  by_cases h : m = w.d
  · subst h; simp [World.bind, Asn.set]
  · have hlt : m < w.d := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hm) h
    simp [World.bind, Asn.set, h, hρ m hlt]

theorem boolVal_eq {P : Prop} {b : Bool} (h : b = true ↔ P) : boolVal P = .tf b := by
  cases b <;> simp_all [boolVal]

theorem den_all {s : Srt} {pool : String} {body : Exp} {q : SVal → Bool} {b : Bool}
    (h : ∀ v, SVal.Has I.sig v s → Den I (w.bind v) body (.tf (q v)))
    (hb : b = true ↔ ∀ v, SVal.Has I.sig v s → q v = true) :
    Den I w (.all w.d s pool body) (.tf b) := fun ρ hρ => by
  rw [evalE]
  refine boolVal_eq (hb.trans (forall_congr' fun v => forall_congr' fun hv => ?_))
  rw [h v hv _ (bind_agree hρ v)]; simp [SVal.toBool]

theorem den_ex {s : Srt} {pool : String} {body : Exp} {q : SVal → Bool} {b : Bool}
    (h : ∀ v, SVal.Has I.sig v s → Den I (w.bind v) body (.tf (q v)))
    (hb : b = true ↔ ∃ v, SVal.Has I.sig v s ∧ q v = true) :
    Den I w (.ex w.d s pool body) (.tf b) := fun ρ hρ => by
  rw [evalE]
  refine boolVal_eq (hb.trans (exists_congr fun v => and_congr_right fun hv => ?_))
  rw [h v hv _ (bind_agree hρ v)]; simp [SVal.toBool]

/-- These are the values of the sort that a condition holds for, each once. -/
structure Lists (I : Interp) (s : Srt) (q : SVal → Bool) (xs : List SVal) : Prop where
  nodup : xs.Nodup
  mem : ∀ v, (SVal.Has I.sig v s ∧ q v = true) ↔ v ∈ xs

theorem Lists.enumerates {s : Srt} {q : SVal → Bool} {xs : List SVal} {cond : Exp}
    (hx : Lists I s q xs) (h : ∀ v, SVal.Has I.sig v s → Den I (w.bind v) cond (.tf (q v)))
    {ρ : Asn} (hρ : ∀ m, m < w.d → ρ m = w.ρ m) :
    Enumerates (fun v => SVal.Has I.sig v s ∧ (evalE I (ρ.set w.d v) cond).toBool = true) xs :=
  ⟨hx.nodup, fun v => (and_congr_right fun hv => by
    rw [h v hv _ (bind_agree hρ v)]; simp [SVal.toBool]).trans (hx.mem v)⟩

theorem den_agg {s : Srt} {pool : String} {cond amount : Exp} {q : SVal → Bool} {f : SVal → Int}
    {xs : List SVal} (hx : Lists I s q xs)
    (h : ∀ v, SVal.Has I.sig v s → Den I (w.bind v) cond (.tf (q v)))
    (ha : ∀ v, v ∈ xs → Den I (w.bind v) amount (.num (f v))) :
    Den I w (.agg w.d s pool cond amount) (.num (xs.map f).sum) := fun ρ hρ => by
  rw [evalE, sumOver_eq (hx.enumerates h hρ)]
  congr 2
  exact List.map_congr_left fun v hv => by rw [ha v hv _ (bind_agree hρ v)]; rfl

theorem den_least {s : Srt} {pool : String} {cond key : Exp} {q : SVal → Bool} {f : SVal → Int}
    {xs : List SVal} {m : Int} (hx : Lists I s q xs)
    (h : ∀ v, SVal.Has I.sig v s → Den I (w.bind v) cond (.tf (q v)))
    (ha : ∀ v, v ∈ xs → Den I (w.bind v) key (.num (f v)))
    (hm : ∃ v, v ∈ xs ∧ f v = m) (hl : ∀ v, v ∈ xs → m ≤ f v) :
    Den I w (.least w.d s pool cond key) (.num m) := fun ρ hρ => by
  have he := hx.enumerates h hρ
  have hk : ∀ v, v ∈ xs → (evalE I (ρ.set w.d v) key).toInt = f v := fun v hv => by
    rw [ha v hv _ (bind_agree hρ v)]; rfl
  rw [evalE]
  congr 1
  refine leastOver_eq ⟨?_, fun v hv => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hm
    exact ⟨v, (he.2 v).2 hv, hk v hv⟩
  · have hv := (he.2 v).1 hv
    rw [hk v hv]; exact hl v hv

theorem den_theOne {s : Srt} {pool : String} {cond : Exp} {q : SVal → Bool} {u : SVal}
    (hx : Lists I s q [u])
    (h : ∀ v, SVal.Has I.sig v s → Den I (w.bind v) cond (.tf (q v))) :
    Den I w (.theOne w.d s pool cond) u := fun ρ hρ => by
  have he := hx.enumerates h hρ
  rw [evalE]
  exact theOnly_eq ((he.2 u).2 (by simp)) fun v hv => by simpa using (he.2 v).1 hv

/-! ## The one condition that holds -/

/-- Of these answers the first whose condition holds is a good one, and the conditions before it do
not hold. -/
def Picks {β : Type} (I : Interp) (w : World) (P : β → Prop) : List (Exp × β) → Prop
  | [] => False
  | e :: es => (Den I w e.1 (.tf true) ∧ P e.2) ∨ (Den I w e.1 (.tf false) ∧ Picks I w P es)

theorem Picks.choose {β : Type} {P : β → Prop} {join : Exp → β → β → β} {junk : β}
    (hj : ∀ {c a b} {x : Bool}, Den I w c (.tf x) → (x = true → P a) → (x = false → P b) →
      P (join c a b)) : ∀ {es : List (Exp × β)}, Picks I w P es → P (choose join junk es)
  | [], h => h.elim
  | [_], .inl h => h.2
  | _ :: _ :: _, .inl h => hj h.1 (fun _ => h.2) nofun
  | _ :: _ :: _, .inr h => hj h.1 nofun (fun _ => Picks.choose hj h.2)

end Tazuna.Ask
