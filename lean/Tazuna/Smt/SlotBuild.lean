import Tazuna.Smt.EncodeRelThm
import Tazuna.Smt.Slots

namespace Tazuna.Smt
open Tazuna.Ir (Forall2)

/-- Both parts of a pair are in `t`. -/
def BothIn {α β : Type} (V : TermTable → α → Prop) (W : TermTable → β → Prop) (t : TermTable) (p : α × β) : Prop :=
  V t p.1 ∧ W t p.2

instance {α β : Type} {V : TermTable → α → Prop} {W : TermTable → β → Prop} [Stays V] [Stays W] : Stays (BothIn V W) :=
  ⟨fun h hle => ⟨Stays.le h.1 hle, Stays.le h.2 hle⟩⟩

/-- Each of a list's pairs is in `t` where both lists' members are. -/
theorem zip_valid {α β : Type} {V : TermTable → α → Prop} {W : TermTable → β → Prop} {t : TermTable} {xs : List α}
    {ys : List β} (hx : AllIn V t xs) (hy : AllIn W t ys) : AllIn (BothIn V W) t (xs.zip ys) :=
  fun _ h => ⟨hx _ (List.of_mem_zip h).1, hy _ (List.of_mem_zip h).2⟩

/-- Code that builds: `ok` says in which tables it runs, those its own nodes are in. -/
structure Fn (A F : TermTable → Type) where
  ok : TermTable → Prop
  keep : ∀ {t u : TermTable}, ok t → t.Le u → ok u
  run : {t : TermTable} → ok t → A t → Build t F

abbrev FnIn (A F : TermTable → Type) := In (fun t (f : Fn A F) => f.ok t)

instance {A F : TermTable → Type} : Stays (fun t (f : Fn A F) => f.ok t) := ⟨fun {_ _ f} h hle => f.keep h hle⟩

@[inline] def In.app {A F : TermTable → Type} {t : TermTable} (f : FnIn A F t) (a : A t) : Build t F := f.val.run f.valid a

/-- A test of two terms of one sort. -/
abbrev EqIn (s : SmtSort) := FnIn (fun t => TmIn t s × TmIn t s) (TmIn · .bool)

/-- Terms of one sort in `t`. -/
abbrev TmsIn (s : SmtSort) := In (AllIn (@Tm.Valid s))

section
variable {X : TermTable} {M : SolverModel} {ss : List SmtSort}

theorem gate_true {f : Tm .bool} (hf : X.den M f.id = .bool true) : {S S' : List (Slot ss)} → Gated X f S S' →
    {sv : List (Bool × List Val)} → SlotsDen X M S sv → SlotsDen X M S' sv
  | [], [], _, [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨hx, hg⟩, hS⟩, (_, _) :: _, ⟨hgb, hxs, hS'⟩ =>
    ⟨hg M hf fun _ => hgb, by rw [hx]; exact hxs, gate_true hf hS hS'⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

theorem gate_false {f : Tm .bool} (hf : X.den M f.id = .bool false) : {S S' : List (Slot ss)} → Gated X f S S' →
    SlotsDen X M S' (S.map fun sl => (false, sl.2.dens X M))
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨hx, hg⟩, hS⟩ => ⟨hg M (q := false) hf (nomatch ·), by rw [hx], gate_false hf hS⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem occupied_false {α : Type} (g : α → List Val) (S : List α) : occupied (S.map fun a => (false, g a)) = [] := by
  induction S <;> simp [occupied]

end

theorem SlotsDen.holds2 {ss : List SmtSort} {T : TermTable} {M : SolverModel} {α : Type} {E : α → List Val → Prop}
    {ys : List α} {S : List (Slot ss)} {sv : List (Bool × List Val)}
    (h : ∃ sv', SlotsDen T M S sv' ∧ occupied sv' = occupied sv) (hh : Holds2 E ys sv) :
    ∃ sv', SlotsDen T M S sv' ∧ Holds2 E ys sv' := by
  obtain ⟨sv', h1, h2⟩ := h
  exact ⟨sv', h1, by unfold Holds2 at hh ⊢; rw [h2]; exact hh⟩

namespace G
variable {ss : List SmtSort} {t : TermTable} {s r : SmtSort} {β : Type}

/-- `op` over what `one` builds of each member, the last with `base`. -/
def foldT {V : TermTable → β → Prop} [Stays V] (one : {u : TermTable} → In V u → Build u (TmIn · r))
    (op : {u : TermTable} → TmIn u r → TmIn u r → Build u (TmIn · r)) (base : {u : TermTable} → Build u (TmIn · r)) :
    {t : TermTable} → (xs : List β) → AllIn V t xs → Build t (TmIn · r)
  | _, [], _ => base
  | _, x :: xs, h =>
    (one ⟨x, h x (.head _)⟩).bind fun h1 a =>
    (foldT one op base xs (Stays.le (V := AllIn V) (fun y hy => h y (.tail _ hy)) h1)).bind fun h2 b => op (a.lift h2) b

theorem foldT_keeps {V : TermTable → β → Prop} [Stays V] {one : {u : TermTable} → In V u → Build u (TmIn · r)}
    {op : {u : TermTable} → TmIn u r → TmIn u r → Build u (TmIn · r)} {base : {u : TermTable} → Build u (TmIn · r)}
    {ζ γ : Type} {One : TermTable → SolverModel → β → ζ → Prop} {Z : Val → ζ → Prop} {A : Val → γ → Prop} {c : ζ → γ → γ}
    {k : γ} (hone : ∀ {u} (x : In V u), (one x).Keeps fun X a => ∀ M z, One X M x.val z → Z (X.den M a.id) z)
    (hop : ∀ {u} (a b : TmIn u r), (op a b).Keeps fun X v => ∀ M z n, Z (X.den M a.id) z → A (X.den M b.id) n →
      A (X.den M v.id) (c z n))
    (hbase : ∀ {u}, (base (u := u)).Keeps fun X b => ∀ M, A (X.den M b.id) k) :
    {t : TermTable} → (xs : List β) → (h : AllIn V t xs) →
    (foldT one op base xs h).Keeps fun X a => ∀ M zs, Forall2 (One X M) xs zs → A (X.den M a.id) (zs.foldr c k)
  | _, [], _ => hbase.mono fun _ _ h M zs hz => match zs, hz with | [], _ => h M
  | _, _ :: xs, _ => .bind (hone _) fun _ _ ha => .bind (foldT_keeps hone hop hbase xs _) fun h2 _ hb X hX M zs hz =>
      match zs, hz with
      | _ :: _, ⟨hx, hz⟩ => hop _ _ X hX M _ _ (ha X (h2.trans ((Build.le _).trans hX)) M _ hx) (hb X ((Build.le _).trans hX) M _ hz)

def foldSlots (one : {u : TermTable} → TmIn u .bool → TmIn u s → Build u (TmIn · r))
    (op : {u : TermTable} → TmIn u r → TmIn u r → Build u (TmIn · r)) (base : {u : TermTable} → Build u (TmIn · r))
    (S : SlotsIn t ss) (qs : TmsIn s t) : Build t (TmIn · r) :=
  foldT (V := BothIn (SlotValid) (@Tm.Valid s))
    (fun x => one ⟨x.val.1.1.id, x.valid.1.1⟩ ⟨x.val.2.id, x.valid.2⟩) op base (S.val.zip qs.val)
    (zip_valid S.valid qs.valid)

def SlotStands {α : Type} (V : α → Val → Prop) (X : TermTable) (M : SolverModel) (p : Slot ss × Tm s) : Option α → Prop
  | none => X.den M p.1.1.id = .bool false
  | some y => X.den M p.1.1.id = .bool true ∧ V y (X.den M p.2.id)

theorem aligned_stands {α γ : Type} {X : TermTable} {M : SolverModel} {E : α → List Val → Prop} {V : α → Val → Prop}
    (c : α → γ → γ) (k : γ) : {S : List (Slot ss)} → {qs : List (Tm s)} → {sv : List (Bool × List Val)} → {ys : List α} →
    AlignedV X M E V S qs sv ys → ∃ os, Forall2 (SlotStands V X M) (S.zip qs) os ∧
      os.foldr (fun o n => o.elim n (c · n)) k = ys.foldr c k
  | [], [], [], [], _ => ⟨[], trivial, rfl⟩
  | (_, _) :: _, _ :: _, (false, _) :: _, _, ⟨hf, _, hA⟩ =>
    have ⟨os, h, e⟩ := aligned_stands c k hA; ⟨none :: os, ⟨hf, h⟩, e⟩
  | (_, _) :: _, _ :: _, (true, _) :: _, y :: _, ⟨hf, _, _, hq, hA⟩ =>
    have ⟨os, h, e⟩ := aligned_stands c k hA; ⟨some y :: os, ⟨⟨hf, hq⟩, h⟩, congrArg (c y) e⟩

theorem foldSlots_keeps {α γ : Type} {E : α → List Val → Prop} {V : α → Val → Prop}
    {one : {u : TermTable} → TmIn u .bool → TmIn u s → Build u (TmIn · r)}
    {op : {u : TermTable} → TmIn u r → TmIn u r → Build u (TmIn · r)} {base : {u : TermTable} → Build u (TmIn · r)}
    {φ : γ → Val} (Z : Option α → Val) (c : α → γ → γ) (k : γ)
    (free : ∀ {u} (f : TmIn u .bool) (q : TmIn u s), (one f q).Keeps fun X a => ∀ M, X.den M f.id = .bool false →
      X.den M a.id = Z none)
    (occ : ∀ {u} (f : TmIn u .bool) (q : TmIn u s), (one f q).Keeps fun X a => ∀ M y, X.den M f.id = .bool true →
      V y (X.den M q.id) → X.den M a.id = Z (some y))
    (hop : ∀ {u} (a b : TmIn u r), (op a b).Keeps fun X v => ∀ M o n, X.den M a.id = Z o → X.den M b.id = φ n →
      X.den M v.id = φ (o.elim n (c · n)))
    (hbase : ∀ {u}, (base (u := u)).Keeps fun X b => ∀ M, X.den M b.id = φ k) (S : SlotsIn t ss) (qs : TmsIn s t) :
    (foldSlots one op base S qs).Keeps fun X a => ∀ M sv ys, AlignedV X M E V S.val qs.val sv ys →
      X.den M a.id = φ (ys.foldr c k) :=
  (foldT_keeps (V := BothIn (SlotValid) (@Tm.Valid s)) (One := SlotStands V) (Z := fun v o => v = Z o)
    (A := fun v n => v = φ n)
    (fun x X hX M o ho => match o, ho with
      | none, hf => free _ _ X hX M hf
      | some y, ⟨hf, hq⟩ => occ _ _ X hX M y hf hq) hop hbase _ (zip_valid S.valid qs.valid)).mono
    fun X _ h M sv ys hA => by
      obtain ⟨os, ho, e⟩ := aligned_stands c k hA
      exact (h M os ho).trans (congrArg φ e)

def anySlotT (S : SlotsIn t ss) (qs : TmsIn .bool t) : Build t (TmIn · .bool) :=
  foldSlots and or (lit false) S qs

section
variable {S : SlotsIn t ss}

theorem anySlotT_keeps (qs : TmsIn .bool t) : (anySlotT S qs).Keeps fun X r => ∀ {α : Type} {E : α → List Val → Prop} {P : α → Bool} M sv ys,
    Aligned X M E P S.val qs.val sv ys → X.den M r.id = .bool (ys.any P) := fun X hX _ E P M sv ys hA =>
  (foldSlots_keeps (E := E) (V := fun y v => v = .bool (P y)) (φ := .bool) (fun o => .bool (o.any P))
    (fun y b => P y || b) false (fun _ _ X hX M hf => and_keeps _ _ X hX M (q := false) hf (nomatch ·))
    (fun _ _ X hX M y hf hq => and_keeps _ _ X hX M hf fun _ => hq)
    (fun _ _ X hX M o n ha hb => (or_keeps _ _ X hX M ha fun _ => hb).trans (by cases o <;> rfl))
    (lit_keeps false) S qs X hX M sv ys hA).trans
    (congrArg _ (by clear hA; induction ys with
        | nil => rfl
        | cons y ys ih => rw [List.foldr_cons, ih, List.any_cons]))

end

/-- A slot as a term of the slot datatype `dt`. -/
def slotTerm (dt : Nat) (sl : Slot ss) (h : sl.1.Valid t ∧ sl.2.Valid t) : Build t (TmIn · (.dt dt)) :=
  ctor dt 0 ⟨⟨.bool, sl.1⟩ :: sl.2.sigmas, List.forall_mem_cons.2 ⟨h.1, SlotItems.allValid_sigmas h.2⟩⟩

/-- What `slotTerm` stands for. -/
theorem slotTerm_keeps {dt : Nat} {sl : Slot ss} (h : sl.1.Valid t ∧ sl.2.Valid t) : (slotTerm dt sl h).Keeps fun X r =>
    ∀ M, X.den M r.id = .ctor dt 0 (X.den M sl.1.id :: sl.2.dens X M) := fun X hX M => by
  have hle := (slotTerm dt sl h).le.trans hX
  rw [TmIn.den_at _ hX, Build.val_den]; unfold slotTerm
  rw [ctor_den]
  simp only [TermTable.dens, List.map_cons, SlotItems.map_sigmas, SlotItems.dens_le hle M h.2, TermTable.den_le hle M h.1.1]

/-- The collection of datatype `d` whose slots are `S`. -/
def slotsTerm (d dt : Nat) (S : SlotsIn t ss) : Build t (TmIn · (.dt d)) :=
  (mapT TmIn.plain S.val fun h sl hsl => slotTerm dt sl (Stays.le (V := SlotValid) (S.valid sl hsl) h)).bind
    fun _ r => ctor d 0 ⟨r.val.map fun x => ⟨.dt dt, x⟩, fun _ hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact r.valid y hy⟩

theorem slotsTerm_keeps {d dt : Nat} (S : SlotsIn t ss) : (slotsTerm d dt S).Keeps fun X r => ∀ M sv,
    SlotsDen X M S.val sv → X.den M r.id = slotsVal d dt sv := by
  refine .bind (mapT_keeps (R := fun sl X x => ∀ M, X.den M x.id = .ctor dt 0 (X.den M sl.1.id :: sl.2.dens X M)) _ _
    fun sl hsl _ h => slotTerm_keeps _) fun h1 r hr X hX M sv hsv => ?_
  have h2 := (Build.le _).trans hX
  rw [TmIn.den_at _ hX, Build.val_den, ctor_den, slotsVal, ← TermTable.dens_le h2 M (fun _ hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact r.valid y hy)]
  have hr := hr X h2
  refine congrArg _ ?_
  dsimp only
  generalize r.val = xs at hr; generalize S.val = S at hr hsv
  induction S generalizing xs sv with
  | nil => match xs, sv, hr, hsv with | [], [], _, _ => rfl
  | cons sl S ih => match xs, sv, hr, hsv with
    | x :: xs, (b, vs) :: sv, ⟨hx, hr⟩, ⟨hf, hv, hsv⟩ =>
      simp only [TermTable.dens, List.map_cons] at ih ⊢
      rw [hx M, hf, hv]; exact congrArg _ (ih sv xs (by assumption) (by assumption))

end G

section
variable {α : Type} {ss : List SmtSort} {slot : α → Slot ss} {t u : TermTable}

/-- The values' slots. -/
def slotsBy (S : SlotsBy slot t) : SlotsIn t ss := ⟨S.val.map slot, List.forall_mem_map.2 S.valid⟩

/-- One of the values, in a later table. -/
def slotMem (S : SlotsBy slot t) (h : t.Le u) {x : α} (hx : x ∈ S.val) : In (SlotOf slot) u :=
  ⟨x, Stays.le (V := SlotOf slot) (S.valid x hx) h⟩

/-- The values' slots, item by item, as one list. -/
def slotsFlat (S : In (AllIn (AllIn (SlotOf slot))) t) : SlotsBy slot t :=
  ⟨S.val.flatten, fun _ hx => have ⟨xs, hxs, hx⟩ := List.mem_flatten.1 hx; S.valid xs hxs _ hx⟩

/-- The values of both, in the later one's table. -/
def slotsAppend (S : SlotsBy slot t) (h : t.Le u) (S' : SlotsBy slot u) : SlotsBy slot u :=
  ⟨S.val ++ S'.val, AllIn.append_iff.2 ⟨Stays.le S.valid h, S'.valid⟩⟩

end

namespace G
variable {ss : List SmtSort} {t : TermTable} {s : SmtSort}

/-- The slots' first items. -/
def firstT {t : TermTable} (sl : Slot (s :: ss)) (h : SlotOf (fun sl : Slot (s :: ss) => sl) t sl) : TmIn t s := ⟨sl.2.1.id, h.2.1⟩

/-- Of each slot, whether its first item equals `key`. -/
def keyQs (eq : EqIn s t) (S : SlotsIn t (s :: ss)) (key : TmIn t s) : Build t (TmsIn .bool) :=
  mapT TmIn.plain S.val fun h sl hsl => (eq.lift h).app (firstT sl (Stays.le (V := SlotOf _) (S.valid sl hsl) h), key.lift h)

section
variable {α : Type}

/-- What `R` reads of the first occupied slot whose `q` holds, else `dflt`. -/
def pickT {s : SmtSort} (R : {u : TermTable} → (sl : Slot ss) → SlotOf (fun sl : Slot ss => sl) u sl → TmIn u s) :
    {t : TermTable} → TmIn t s → (S : List (Slot ss)) → SlotsValid t S → (qs : List (Tm .bool)) →
    AllIn (@Tm.Valid .bool) t qs → Build t (TmIn · s)
  | _, dflt, sl :: S, hS, q :: qs, hq =>
    (and ⟨sl.1.id, (hS sl (.head _)).1⟩ ⟨q.id, hq q (.head _)⟩).bind fun h1 c =>
    (pickT R (dflt.lift h1) S (fun x hx => ⟨(hS x (.tail _ hx)).1.le h1, (hS x (.tail _ hx)).2.le h1⟩) qs
      (fun x hx => (hq x (.tail _ hx)).le h1)).bind fun h2 r =>
    ite (c.lift h2) ((R sl (hS sl (.head _))).lift (by le_chain)) r
  | _, dflt, [], _, _, _ | _, dflt, _ :: _, _, [], _ => .pure dflt

theorem pickT_keeps {M : SolverModel} {s : SmtSort} {E : α → List Val → Prop} {P : α → Bool} {V : α → Val → Prop}
    {R : {u : TermTable} → (sl : Slot ss) → SlotOf (fun sl : Slot ss => sl) u sl → TmIn u s}
    (hR : ∀ {u X : TermTable} (_ : u.Le X) (sl : Slot ss) (h : SlotOf (fun sl : Slot ss => sl) u sl) y,
      E y (sl.2.dens X M) → V y (X.den M (R sl h).id)) :
    {t : TermTable} → (dflt : TmIn t s) → (S : List (Slot ss)) → (hS : SlotsValid t S) → (qs : List (Tm .bool)) →
    (hq : AllIn (@Tm.Valid .bool) t qs) → (pickT R dflt S hS qs hq).Keeps fun X r => ∀ sv ys, Aligned X M E P S qs sv ys →
      ∀ y, ys.find? P = some y → V y (X.den M r.id)
  | _, dflt, sl :: S, hS, q :: qs, hq => by
    rw [pickT]
    refine .bind (and_keeps _ _) fun h1 c hc => .bind (pickT_keeps (E := E) (P := P) (V := V) hR _ S _ qs _)
      fun h2 r hr X hX sv ys hA y hy => ?_
    have h3 := (Build.le _).trans hX
    rw [ite_keeps _ _ _ X hX M, TmIn.lift_id]
    have hc := @hc X (by le_chain) M
    match sv, ys, hA with
    | (false, vs) :: sv, ys, ⟨hf, _, hA⟩ =>
      rw [hc (q := false) hf (nomatch ·)]
      exact hr X h3 sv ys hA y hy
    | (true, vs) :: sv, y' :: ys, ⟨hf, hx, he, hqy, hA⟩ =>
      rw [hc hf fun _ => hqy, toBool_bool, Bool.true_and]
      rw [List.find?_cons] at hy
      cases hp : P y' with
      | true =>
        simp only [hp, Option.some.injEq] at hy ⊢; subst hy
        exact hR (h1.trans (h2.trans h3)) sl _ _ (hx ▸ he)
      | false => simp only [hp] at hy ⊢; exact hr X h3 sv ys hA y hy
  | _, dflt, [], _, qs, _ => fun X _ sv ys hA y hy => by
    match qs, sv, ys, hA with
    | [], [], [], _ => simp at hy
  | _, dflt, _ :: _, _, [], _ => fun X _ sv ys hA y hy => by
    match sv, hA with
    | [], h => exact h.elim
    | (false, _) :: _, h => exact h.elim
    | (true, _) :: _, h => exact (by cases ys <;> exact h.elim)

/-- A slot's second item. -/
def secondT {u : TermTable} {s s' : SmtSort} (sl : Slot (s :: s' :: ss))
    (h : SlotOf (fun sl : Slot (s :: s' :: ss) => sl) u sl) : TmIn u s' := ⟨sl.2.2.1.id, h.2.2.1⟩

end

def liveSlots (S : SlotsIn t ss) : SlotsIn t ss :=
  ⟨S.val.filter fun sl => t.litAt? sl.1.id ≠ some (.bool false), fun sl h => S.valid sl (List.mem_filter.1 h).1⟩

theorem liveSlots_den {T : TermTable} (hle : t.Le T) {M : SolverModel} {sv : List (Bool × List Val)} (S : SlotsIn t ss)
    (h : SlotsDen T M S.val sv) : ∃ sv', SlotsDen T M (liveSlots S).val sv' ∧ occupied sv' = occupied sv := by
  dsimp only [liveSlots]
  generalize S.val = S at h
  let rec go : {S : List (Slot ss)} → {sv : List (Bool × List Val)} → SlotsDen T M S sv →
      ∃ sv', SlotsDen T M (S.filter fun sl => t.litAt? sl.1.id ≠ some (.bool false)) sv' ∧ occupied sv' = occupied sv
    | [], [], _ => ⟨[], trivial, rfl⟩
    | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hx, h⟩ => by
      obtain ⟨sv', h1, h2⟩ := go h
      rw [List.filter_cons]
      by_cases hl : t.litAt? f.id = some (.bool false)
      · simp only [hl, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
        obtain rfl : b = false := by have := hf.symm.trans (TermTable.litAt?_den hle hl M); cases this; rfl
        exact ⟨sv', h1, by simpa [occupied] using h2⟩
      · simp only [hl, ne_eq, not_false_eq_true, decide_true, ite_true]
        exact ⟨(b, vs) :: sv', ⟨hf, hx, h1⟩, by cases b <;> simpa [occupied] using h2⟩
  exact go h

/-- `heldSlots`, the ones whose flag is the literal `false` left out. -/
def knownSlots (d dt n : Nat) (ss : List SmtSort) (lst : TmIn t (.dt d)) : Build t (SlotsIn · ss) :=
  (heldSlots d dt n ss lst).bind fun _ S => .pure (liveSlots S)

theorem knownSlots_keeps {d dt n : Nat} (lst : TmIn t (.dt d)) :
    (knownSlots d dt n ss lst).Keeps fun X S => ∀ M sv, X.den M lst.id = slotsVal d dt sv → sv.length = n →
      (∀ p ∈ sv, p.2.length = ss.length) → ∃ sv', SlotsDen X M S.val sv' ∧ occupied sv' = occupied sv :=
  .bind (heldSlots_keeps _) fun _ S hS X hX M sv hv hn hw => by
    obtain ⟨sv1, h1, e1⟩ := slotReads_den ((hS X hX).2 M sv hv hn hw)
    obtain ⟨sv2, h2, e2⟩ := liveSlots_den hX S h1
    exact ⟨sv2, h2, e2.trans e1⟩

/-- `S`, each flag also requiring `f`. -/
def gateSlots (f : TmIn t .bool) (S : SlotsIn t ss) : Build t (SlotsIn · ss) :=
  gate (fun sl => sl) (fun sl g => (g, sl.2)) (fun _ _ => rfl) f S

theorem gateSlots_keeps (f : TmIn t .bool) (S : SlotsIn t ss) :
    (gateSlots f S).Keeps fun X r => Gated X f.tm S.val r.val :=
  (gate_keeps _ _ _ f S).mono fun _ _ h => by rwa [List.map_id', List.map_id'] at h

/-- The `n` slots of the collection (datatype `dl`, slots of datatype `dt`) that constructor 0 of `r` (datatype `d`)
holds first, each flag also requiring that constructor, read as `knownSlots` reads. -/
def knownOkSlots (d dl dt n : Nat) (ss : List SmtSort) (r : TmIn t (.dt d)) : Build t (SlotsIn · ss) :=
  (is d 0 r).bind fun h0 ok => (field d 0 0 (r.lift h0)).bind fun h1 c =>
  (heldSlots dl dt n ss c).bind fun h2 S => (gateSlots (ok.lift (h1.trans h2)) S).bind fun _ S => .pure (liveSlots S)

theorem knownOkSlots_keeps {d dl dt n : Nat} (r : TmIn t (.dt d)) :
    (knownOkSlots d dl dt n ss r).Keeps fun X S => ∀ M,
      ((X.den M r.id).is d 0 = false → ∃ sv', SlotsDen X M S.val sv' ∧ occupied sv' = []) ∧
      ∀ sv, M.sel d 0 0 (X.den M r.id) = slotsVal dl dt sv → sv.length = n → (∀ p ∈ sv, p.2.length = ss.length) →
        (X.den M r.id).is d 0 = true → ∃ sv', SlotsDen X M S.val sv' ∧ occupied sv' = occupied sv := by
  refine .bind (is_keeps _) fun h0 ok hok => .bind (field_keeps _) fun h1 c hc => .bind (heldSlots_keeps _) fun h2 S hS =>
    .bind (gateSlots_keeps _ _) fun h3 S' hS' X hX M => ?_
  have eok := hok X (by le_chain) M
  have hg := hS' X hX
  refine ⟨fun hf => ?_, fun sv hv hl hw ht => ?_⟩
  · obtain ⟨sv', h, e⟩ := liveSlots_den hX S' (gate_false (eok.trans (congrArg _ hf)) hg)
    exact ⟨sv', h, e.trans (occupied_false _ _)⟩
  · obtain ⟨sv1, a1, e1⟩ := slotReads_den ((hS X (h3.trans hX)).2 M sv ((hc X (by le_chain) M ht).trans hv) hl hw)
    obtain ⟨sv2, a2, e2⟩ := liveSlots_den hX S' (gate_true (eok.trans (congrArg _ ht)) hg a1)
    exact ⟨sv2, a2, e2.trans e1⟩

def oneIf (f : TmIn t .bool) : Build t (TmIn · .int) :=
  (int 1).bind fun h1 o => (int 0).bind fun h2 z => ite (f.lift (by le_chain)) (o.lift h2) z

theorem oneIf_keeps (f : TmIn t .bool) :
    (oneIf f).Keeps fun X r => ∀ M, X.den M r.id = .int (if (X.den M f.id).toBool then 1 else 0) :=
  .bind (int_keeps 1) fun h1 o ho => .bind (int_keeps 0) fun h2 z hz X hX M => by
    have h3 := (Build.le _).trans hX
    rw [ite_keeps _ _ _ X hX M, TmIn.lift_id, TmIn.lift_id, ho X (by le_chain) M, hz X h3 M]; split <;> rfl

theorem flags_den {X : TermTable} {M : SolverModel} : {S : List (Slot ss)} → {sv : List (Bool × List Val)} →
    SlotsDen X M S sv → Forall2 (fun sl b => X.den M sl.1.id = .bool b) S (sv.map (·.1))
  | [], [], _ => trivial
  | _ :: _, (_, _) :: _, ⟨hf, _, h⟩ => ⟨hf, flags_den h⟩

/-- How many slots are occupied. -/
def sizeT (S : SlotsIn t ss) : Build t (TmIn · .int) :=
  foldT (V := SlotValid) (fun x => oneIf ⟨x.val.1.id, x.valid.1⟩) add (int 0) S.val S.valid

theorem sizeT_keeps (S : SlotsIn t ss) : (sizeT S).Keeps fun X r => ∀ M sv, SlotsDen X M S.val sv →
    X.den M r.id = .int (occupied sv).length :=
  (foldT_keeps (V := SlotValid) (One := fun X M sl b => X.den M sl.1.id = .bool b)
    (Z := fun v b => v = .int (if b then 1 else 0)) (A := fun v n => v = .int (n : Nat)) (c := fun b n => n + if b then 1 else 0)
    (k := 0) (fun _ X hX M b hb => by rw [oneIf_keeps _ X hX M, hb]; rfl)
    (fun _ _ X hX M b n ha hb => by rw [add_keeps _ _ X hX M, ha, hb]; cases b <;> simp [Val.toInt]; omega)
    (int_keeps 0) _ S.valid).mono fun X _ h M sv hS => by
      rw [h M (sv.map (·.1)) (flags_den hS)]
      congr 2
      clear hS h
      induction sv with
      | nil => rfl
      | cons p sv ih => obtain ⟨b, _⟩ := p; cases b <;> simp_all [occupied]

def sumT (as : TmsIn .int t) : Build t (TmIn · .int) :=
  foldT (V := @Tm.Valid .int) (fun x => .pure ⟨x.val.id, x.valid⟩) add (int 0) as.val as.valid

theorem sumT_keeps (as : TmsIn .int t) : (sumT as).Keeps fun X r => ∀ M,
    X.den M r.id = .int (as.val.map fun a => (X.den M a.id).toInt).sum :=
  (foldT_keeps (V := @Tm.Valid .int) (One := fun X M a n => (X.den M a.id).toInt = n) (Z := fun v n => v.toInt = n)
    (A := fun v n => v = .int n) (c := (· + ·)) (k := 0) (fun _ _ _ _ _ h => h)
    (fun _ _ X hX M z n ha hb => by rw [add_keeps _ _ X hX M, ha, hb]; rfl) (int_keeps 0) _ as.valid).mono
    fun X _ h M => h M _ (Ir.forall2_map_right (R := Eq) _ (fun _ _ h => h ▸ rfl) (Ir.forall2_refl_of fun _ _ => rfl))

/-- The number after `n` where `f` takes `n`, else `n`. -/
def nextT (n : TmIn t .int) (f : TmIn t .bool) : Build t (TmIn · .int) := (oneIf f).bind fun h i => add (n.lift h) i

theorem nextT_keeps (n : TmIn t .int) (f : TmIn t .bool) : (nextT n f).Keeps fun X r => ∀ M (k : Nat) (b : Bool),
    X.den M f.id = .bool b → X.den M n.id = .int k → X.den M r.id = .int ((k + (if b then 1 else 0) : Nat) : Int) :=
  .bind (oneIf_keeps _) fun _ i hi X hX M k b hf hn => by
    rw [add_keeps _ _ X hX M, hi X ((Build.le _).trans hX) M, TmIn.lift_id, hn, hf]
    cases b <;> simp [Val.toBool, Val.toInt]

end G

/-- What `o` holds, if anything, is in `t`. -/
abbrev OptIn {α : Type} (V : TermTable → α → Prop) (t : TermTable) (o : Option α) : Prop := ∀ a ∈ o, V t a

instance {α : Type} {V : TermTable → α → Prop} [Stays V] : Stays (OptIn V) := ⟨fun h hle a ha => Stays.le (h a ha) hle⟩

end Tazuna.Smt
