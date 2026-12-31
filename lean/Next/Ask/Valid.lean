import Next.Ask.Exists

/-! **What a solver's answer says of the spec.** Where the formula of a condition is true in every
reading its facts and premises are true in, the condition runs to true on every state the premises
run to true on. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

/-! ## What is known of every value

A reading may give a length below zero, which no list has. So each length on the way into an unknown
is asked to be none, at every key and index that leads there. -/

/-- True for every value of a sort; nothing where there is nothing to say. -/
def allS (n : Nat) (s : Srt) (pool : String) (body : Exp) : Exp :=
  if Exp.isLit true body then .bool true else .all n s pool body

def factsParts {a : Ty} (f : Nat → Shape a → Exp) (n : Nat) : Parts a → Exp
  | .nil => .bool true
  | .cons (.one c x) ps => Exp.andS (Exp.impS c (f n x)) (factsParts f n ps)
  | .cons (.over s pool c x) ps =>
      Exp.andS (allS n s pool (Exp.impS (c (n + 1) (.bnd n s)) (f (n + 1) (x (n + 1) (.bnd n s)))))
        (factsParts f n ps)

mutual

/-- **The facts of a shape `unknown` made.** -/
def facts : (t : Ty) → Nat → Shape t → Exp
  | .data _ cs, n, .data es => factsEntries cs n es
  | .list a, n, .seq len at_ =>
      Exp.andS (Exp.le (.int 0) len) (allS n .int (poolOf (.list a))
        (Exp.impS (inRange len (.bnd n .int)) (facts a (n + 1) (at_ (n + 1) (.bnd n .int)))))
  | .table k v, n, .table has at_ =>
      allS n (srtOf k) (poolOf k) (Exp.impS (has (n + 1) (.bnd n (srtOf k)))
        (facts v (n + 1) (at_ (n + 1) (.bnd n (srtOf k)))))
  | .bag a, n, .bag ps => factsParts (facts a) n ps
  | _, _, _ => .bool true

def factsEntries : (cs : Ctors) → Nat → Entries cs → Exp
  | .cons _ fs r, n, .present c ys es =>
      Exp.andS (Exp.impS c (factsFields fs n ys)) (factsEntries r n es)
  | .cons _ _ r, n, .absent es => factsEntries r n es
  | .nil, _, _ => .bool true

def factsFields : (fs : Fields) → Nat → FieldShapes fs → Exp
  | .cons _ t r, n, .cons y ys => Exp.andS (facts t n y) (factsFields r n ys)
  | .nil, _, _ => .bool true

end

/-- The facts of all the unknowns. -/
def Unknowns.facts : (us : Unknowns) → Exp
  | [] => .bool true
  | (n, t) :: us => Exp.andS (Ask.facts t 0 (unknown ⟨n, [], []⟩ t)) (facts us)

variable {I : Interp} {w : World}

private theorem both {a b : Exp} (ha : Den I w a (.tf true)) (hb : Den I w b (.tf true)) :
    Den I w (Exp.andS a b) (.tf true) := den_andS ha fun _ => hb

private theorem where_ {c b : Exp} {x : Bool} (hc : Den I w c (.tf x))
    (hb : x = true → Den I w b (.tf true)) : Den I w (Exp.impS c b) (.tf true) := by
  simpa using den_impS hc hb

private theorem every {s : Srt} {pool : String} {body : Exp}
    (h : ∀ v, SVal.Has v s → Den I (w.bind v) body (.tf true)) :
    Den I w (allS w.d s pool body) (.tf true) := by
  unfold allS
  split
  · exact den_bool true
  · exact den_all (q := fun _ => true) h (by simp)

private theorem parts_true {a : Ty} {f : Nat → Shape a → Exp}
    (hf : ∀ {w v s}, Rel I a w v s → Den I w (f w.d s) (.tf true)) :
    ∀ {ps : Parts a} {xs : List Val}, RelParts I (Rel I a) w xs ps →
      Den I w (factsParts f w.d ps) (.tf true)
  | .nil, _, _ => by rw [factsParts]; exact den_bool true
  | .cons (.one c x) ps, _, ⟨_, _, _, h, hs⟩ => by
      rw [factsParts]
      refine both ?_ (parts_true hf hs)
      rcases h with ⟨u, _, hc, hx⟩ | ⟨_, hc⟩
      · exact where_ hc fun _ => hf hx
      · exact where_ hc nofun
  | .cons (.over s pool c x) ps, _, ⟨_, _, _, ⟨us, _, _, _, h⟩, hs⟩ => by
      rw [factsParts]
      refine both (every fun v hv => ?_) (parts_true hf hs)
      rcases h _ _ v (w.le_bind v) hv (den_bnd v s) with ⟨u, _, _, hc, hx⟩ | ⟨_, hc⟩
      · exact where_ hc fun _ => hf hx
      · exact where_ hc nofun

private theorem noEntry_true : ∀ {cs : Ctors} {n : Nat} {es : Entries cs}, NoEntry I w es →
    Den I w (factsEntries cs n es) (.tf true)
  | .nil, _, .nil, _ => by rw [factsEntries]; exact den_bool true
  | .cons _ _ _, _, .absent es, h => by rw [factsEntries]; exact noEntry_true (es := es) h
  | .cons _ _ _, _, .present _ _ es, h => by
      rw [factsEntries]; exact both (where_ h.1 nofun) (noEntry_true (es := es) h.2)

mutual

/-- The facts are true of whatever stands for a value. -/
theorem facts_true : ∀ {t : Ty} {w : World} {v : Val} {s : Shape t}, Rel I t w v s →
    Den I w (facts t w.d s) (.tf true)
  | .atom _, _, _, .opaque _ _, _ => den_bool true
  | .data _ _, _, _, .opaque _ _, _ => den_bool true
  | .data _ _, _, _, .data es, h => by
      obtain ⟨_, _, _, h⟩ := h
      rw [facts]; exact entries_true h
  | .list _, _, _, .list _, _ => den_bool true
  | .list _, _, _, .either _ _ _, _ => den_bool true
  | .list _, _, _, .opaque hs _, _ => absurd hs (simple_list _)
  | .list a, w, _, .seq len at_, ⟨xs, _, h⟩ => by
      rw [relList_seq] at h
      rw [facts]
      refine both ?_ (every fun v hv => ?_)
      · have := den_le (den_int 0) h.1
        rwa [show decide ((0 : Int) ≤ xs.length) = true from decide_eq_true (by omega)] at this
      · obtain ⟨j, rfl⟩ := SVal.has_int hv
        have hb := den_bnd (I := I) (w := w) (.num j) .int
        refine where_ (den_inRange (h.1.mono (w.le_bind _)) hb) fun hj => ?_
        rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hj
        obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj.1
        exact facts_true (h.2 _ _ i _ (w.le_bind _)
          (List.getElem?_eq_getElem (by have := hj.2; omega)) hb)
  | .table _ _, _, _, .opaque hs _, _ => absurd hs (simple_table _ _)
  | .table k v, w, _, .table has at_, ⟨rows, _, h⟩ => by
      rw [facts]
      refine every fun sv _ => ?_
      rcases h _ _ sv (w.le_bind sv) (den_bnd sv (srtOf k)) with ⟨e, _, _, hc, hx⟩ | ⟨_, hc⟩
      · exact where_ hc fun _ => facts_true hx
      · exact where_ hc nofun
  | .bag _, _, _, .opaque hs _, _ => absurd hs (simple_bag _)
  | .bag a, _, _, .bag ps, ⟨_, _, h⟩ => by rw [facts]; exact parts_true facts_true h

theorem entries_true : ∀ {cs : Ctors} {w : World} {k : Nat} {xs : List Val} {es : Entries cs},
    RelEntries I cs w k xs es → Den I w (factsEntries cs w.d es) (.tf true)
  | .nil, _, _, _, _, h => h.elim
  | .cons _ _ _, _, 0, _, .present _ _ es, h => by
      rw [factsEntries]
      exact both (where_ h.1 fun _ => fields_true h.2.1) (noEntry_true (es := es) h.2.2)
  | .cons _ _ _, _, 0, _, .absent _, h => h.elim
  | .cons _ _ _, _, _ + 1, _, .present _ _ es, h => by
      rw [factsEntries]; exact both (where_ h.1 nofun) (entries_true (es := es) h.2)
  | .cons _ _ _, _, _ + 1, _, .absent es, h => by
      rw [factsEntries]; exact entries_true (es := es) h

theorem fields_true : ∀ {fs : Fields} {w : World} {xs : List Val} {ys : FieldShapes fs},
    RelFields I fs w xs ys → Den I w (factsFields fs w.d ys) (.tf true)
  | .nil, _, _, _, _ => by rw [factsFields]; exact den_bool true
  | .cons _ _ _, _, _ :: _, .cons _ _, h => by
      rw [factsFields]; exact both (facts_true h.1) (fields_true h.2)
  | .cons _ _ _, _, [], .cons _ _, h => h.elim

end

theorem unknowns_true {ρ : Asn} : ∀ {us : Unknowns} {e : Env Run us.tys},
    EnvRel I ⟨0, ρ⟩ e us.shapes → Den I ⟨0, ρ⟩ us.facts (.tf true)
  | [], _, _ => den_bool true
  | (_, _) :: _, _, h => both (facts_true (w := ⟨0, ρ⟩) h.1) (unknowns_true h.2)

/-! ## From the formulas to the runs -/

/-- The formula of a condition on the unknowns. -/
def Unknowns.formula (us : Unknowns) (x : Term us.tys .bool) : Exp := (ask x 0 us.shapes).toExp

/-- What each of these is, and no more. -/
def Unknowns.eachFacts (us : Unknowns) : List Exp := us.map fun (n, t) => Ask.facts t 0 (unknown ⟨n, [], []⟩ t)

theorem facts_append {I : Interp} {ρ : Asn} {us : Unknowns} : ∀ {front : Unknowns}, Holds I ρ (front ++ us).facts →
    Holds I ρ us.facts ∧ ∀ f, f ∈ front.eachFacts → Holds I ρ f
  | [], h => ⟨h, fun _ hf => nomatch hf⟩
  | (n, t) :: front, h => by
      have h : Holds I ρ (Exp.andS _ (Unknowns.facts (front ++ us))) := h
      unfold Holds at h
      rw [evalE_andS] at h
      replace h := (Bool.and_eq_true _ _).mp h
      have ih := facts_append h.2
      exact ⟨ih.1, fun f hf => (List.mem_cons.1 hf).elim (fun e => e ▸ h.1) (ih.2 f)⟩

/-- An unknown has the name of its symbols wherever it stands, so a renamed condition has the formula that it had. -/
theorem formula_ren {us us' : Unknowns} {r : Ren us.tys us'.tys} (h : Follows r us.shapes us'.shapes)
    (x : Term us.tys .bool) : us'.formula (x.ren r) = us.formula x := congrArg Shape.toExp (eval_ren x h)

/-- In every reading, where the facts and the premises hold the goal does.
That no reading makes the premises true and the goal false is what a solver answers. -/
def Valid (us : Unknowns) (ps : List (Term us.tys .bool)) (g : Term us.tys .bool) : Prop :=
  ∀ (I : Interp) (ρ : Asn), Holds I ρ us.facts →
    (∀ p, p ∈ ps → Holds I ρ (us.formula p)) → Holds I ρ (us.formula g)

/-- In a reading of a state, a condition's formula holds exactly where the condition runs to true. -/
theorem formula_iff {us : Unknowns} {e : Env Run us.tys} {ρ : Asn}
    (he : EnvHas e) (h : EnvRel I ⟨0, ρ⟩ e us.shapes) (x : Term us.tys .bool) :
    Holds I ρ (us.formula x) ↔ run x e = .b true := by
  have hb := run_has x he
  have hx := ((eval_sound x he h).tf hb).here
  unfold Holds Unknowns.formula
  dsimp only at hx
  rw [hx]
  unfold run at hb ⊢
  cases hv : eval x () e <;> simp_all [Val.Has, SVal.toBool, Val.toBool]

/-- **A valid question is a true one**: the goal runs to true on every state, of values of the
unknowns' types, on which the premises do. -/
theorem runs_true {us : Unknowns} (hn : us.Named) {ps : List (Term us.tys .bool)}
    {g : Term us.tys .bool} (h : Valid us ps g) (e : Env Run us.tys) (he : EnvHas e)
    (hp : ∀ p, p ∈ ps → run p e = .b true) : run g e = .b true := by
  obtain ⟨I, hr⟩ := exists_reading hn he
  have hr := hr ⟨0, fun _ => default⟩
  refine (formula_iff he hr g).1 (h I _ ?_ fun p hm => (formula_iff he hr p).2 (hp p hm))
  unfold Holds
  rw [(unknowns_true hr).here]; rfl

end Tazuna.Ask
