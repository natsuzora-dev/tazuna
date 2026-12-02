import Tazuna.Linter

/-! One-step diamonds give every order of the steps one result. A system runs enabled steps one at a time, any enabled
step next, until none is enabled, a step faults, or the fuel runs out. When every two distinct enabled steps close in
one step each, up to an equivalence the steps respect, every run ends in equivalent results or every run faults
(`runs_agree`). This is the diamond lemma of abstract rewriting in its strong, one-step form (Newman 1942, Huet 1980),
which partial-order reduction rests on when it checks that two transitions are independent (both enabled, neither
disables the other, both orders reach the same state).

A fault ends a run where it happens, so which fault a faulting run reports can depend on the order: with one step of
fuel left and two steps enabled, one of them faulting, one order reports that fault and the other runs out of fuel.
The theorem therefore says "equivalent, or both fault", and says nothing about which fault. -/

namespace Tazuna.Ir.Diamond

/-- A system of steps: `len a` steps are enabled at `a`, `pick a i` runs the `i`-th of them, and `limit` is the fault of
running out of fuel. -/
structure StepSystem (α ε : Type) where
  len : α → Nat
  pick : (a : α) → Fin (len a) → Except ε α
  limit : ε

variable {α ε : Type} (S : StepSystem α ε)

/-- The results a run with `fuel` steps can end in, picking any enabled step each time. -/
inductive Runs : Nat → α → Except ε α → Prop
  | done {n : Nat} {a : α} : S.len a = 0 → Runs n a (.ok a)
  | limit {a : α} : S.len a ≠ 0 → Runs 0 a (.error S.limit)
  | fault {n : Nat} {a : α} {e : ε} (i : Fin (S.len a)) : S.pick a i = .error e → Runs (n + 1) a (.error e)
  | next {n : Nat} {a b : α} {r : Except ε α} (i : Fin (S.len a)) : S.pick a i = .ok b → Runs n b r → Runs (n + 1) a r

/-- Results that are equivalent states, or the same fault. -/
def Lift (E : α → α → Prop) : Except ε α → Except ε α → Prop
  | .ok a, .ok b => E a b
  | .error e, .error e' => e = e'
  | _, _ => False

def Faults : Except ε α → Prop
  | .error _ => True
  | .ok _ => False

/-- What two runs of a system whose steps commute end in: equivalent results, or a fault each. -/
def Agree (E : α → α → Prop) (x y : Except ε α) : Prop := Lift E x y ∨ (Faults x ∧ Faults y)

/-- Steps respect `E`: equivalent states enable as many steps, and each step of one has a step of the other that ends
in an equivalent state or also faults. Which fault may differ: a step that starts several effects reports the first
that fails, in an order a renaming of ids can change. -/
def Simulates (E : α → α → Prop) : Prop :=
  ∀ a a', E a a' → S.len a = S.len a' ∧ ∀ i, ∃ j, Agree E (S.pick a i) (S.pick a' j)

/-- At every state where `I` holds, two distinct enabled steps commute in one step each: when both succeed, each
leaves the other enabled and running it gives equivalent results or a fault each; when the second faults, the first
leaves it enabled and faulting. One order faulting and the other not is not commuting. -/
def Commutes (I : α → Prop) (E : α → α → Prop) : Prop :=
  ∀ a, I a → ∀ i j : Fin (S.len a), i ≠ j → ∀ b, S.pick a i = .ok b →
    (∀ c, S.pick a j = .ok c → ∃ j' i', Agree E (S.pick b j') (S.pick c i')) ∧
    (∀ e, S.pick a j = .error e → ∃ j', Faults (S.pick b j'))

/-- Steps that succeed keep `I`. -/
def Preserved (I : α → Prop) : Prop := ∀ a i b, I a → S.pick a i = .ok b → I b

/-- How the run that always picks the first enabled step ends. -/
def first : Nat → α → Except ε α
  | n, a => if h : S.len a = 0 then .ok a else match n with
    | 0 => .error S.limit
    | n + 1 => match S.pick a ⟨0, Nat.pos_of_ne_zero h⟩ with
      | .error e => .error e
      | .ok b => first n b

/-- The states the runs from `a` with `n` steps of fuel pass, picking any enabled step each time, listed once per order
that reaches them (`mem_reachRun`), how the run that always picks the first enabled step ends (`reachRun_first`), and
how many orders there are: runs that differ in some pick, each ending where no step is enabled, the fuel ends or a
step faults. -/
def reachRun : Nat → α → List α × Except ε α × Nat
  | n, a => if h : S.len a = 0 then ([a], .ok a, 1) else match n with
    | 0 => ([a], .error S.limit, 1)
    | n + 1 =>
      let rs := List.ofFn fun i => match S.pick a i with
        | .ok b => reachRun n b
        | .error e => ([], .error e, 1)
      (a :: rs.flatMap (·.1), (rs[0]'(by simp only [rs, List.length_ofFn]; omega)).2.1, (rs.map (·.2.2)).sum)

/-- `c` is a state a run from `a` with `n` steps of fuel passes, picking any enabled step each time. -/
inductive Within : Nat → α → α → Prop
  | refl {n : Nat} {a : α} : Within n a a
  | step {n : Nat} {a b c : α} (i : Fin (S.len a)) : S.pick a i = .ok b → Within n b c → Within (n + 1) a c

theorem runs_first : (n : Nat) → (a : α) → Runs S n a (first S n a)
  | n, a => by
    unfold first
    by_cases h : S.len a = 0
    · simp only [h, ↓reduceDIte]; exact .done h
    · simp only [h, ↓reduceDIte]
      match n with
      | 0 => exact .limit h
      | n + 1 =>
        dsimp only
        split
        · next e he => exact .fault _ he
        · next b hb => exact .next _ hb (runs_first n b)

variable {S}

theorem ne0 {n : Nat} (i : Fin n) : n ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.zero_lt_of_lt i.2)

theorem reachRun_first : (n : Nat) → (a : α) → (reachRun S n a).2.1 = first S n a
  | n, a => by
    unfold reachRun first
    by_cases h : S.len a = 0
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      match n with
      | 0 => rfl
      | n + 1 =>
        simp only [List.getElem_ofFn]
        split
        · next b hb => simp only [hb]; exact reachRun_first n b
        · next e he => simp only [he]

theorem mem_reachRun : (n : Nat) → (a b : α) → (b ∈ (reachRun S n a).1 ↔ Within S n a b)
  | n, a, b => by
    unfold reachRun
    by_cases h : S.len a = 0
    · simp only [h, ↓reduceDIte, List.mem_singleton]
      refine ⟨fun e => e ▸ .refl, fun hw => ?_⟩
      cases hw with
      | refl => rfl
      | step i _ _ => exact absurd h (ne0 i)
    · simp only [h, ↓reduceDIte]
      match n with
      | 0 =>
        simp only [List.mem_singleton]
        refine ⟨fun e => e ▸ .refl, fun hw => ?_⟩
        cases hw with
        | refl => rfl
      | n + 1 =>
        simp only [List.mem_cons, List.mem_flatMap, List.mem_ofFn]
        constructor
        · rintro (rfl | ⟨_, ⟨i, rfl⟩, hb⟩)
          · exact .refl
          · revert hb
            split
            · next c hc => exact fun hb => .step i hc ((mem_reachRun n c b).1 hb)
            · exact fun hb => by simp at hb
        · intro hw
          cases hw with
          | refl => exact .inl rfl
          | step i hc hw => exact .inr ⟨_, ⟨i, rfl⟩, by simp only [hc]; exact (mem_reachRun n _ b).2 hw⟩

theorem runs_limit {a : α} {r : Except ε α} (h : S.len a ≠ 0) (hr : Runs S 0 a r) : r = .error S.limit := by
  cases hr with
  | done h' => exact absurd h' h
  | limit _ => rfl

theorem Agree.ok_left {E : α → α → Prop} {a : α} : {y : Except ε α} → Agree E (.ok a) y → ∃ b, y = .ok b ∧ E a b
  | .ok _, .inl h => ⟨_, rfl, h⟩
  | .error _, .inl h => h.elim
  | _, .inr ⟨h, _⟩ => h.elim

theorem Agree.error_left {E : α → α → Prop} {e : ε} : {y : Except ε α} → Agree E (.error e) y → ∃ e', y = .error e'
  | .error _, _ => ⟨_, rfl⟩
  | .ok _, .inl h => h.elim
  | .ok _, .inr ⟨_, h⟩ => h.elim

theorem runs_sim {E : α → α → Prop} (hS : Simulates S E) {n : Nat} {a : α} {x : Except ε α} (hx : Runs S n a x) :
    ∀ a', E a a' → ∃ x', Runs S n a' x' ∧ Agree E x x' := by
  induction hx with
  | done h => intro a' ha; exact ⟨_, .done ((hS _ _ ha).1 ▸ h), .inl ha⟩
  | limit h => intro a' ha; exact ⟨_, .limit ((hS _ _ ha).1 ▸ h), .inl rfl⟩
  | fault i he =>
    intro a' ha
    obtain ⟨j, hl⟩ := (hS _ _ ha).2 i
    rw [he] at hl
    obtain ⟨e', hp⟩ := hl.error_left
    exact ⟨_, .fault j hp, .inr ⟨trivial, trivial⟩⟩
  | next i hb _ ih =>
    intro a' ha
    obtain ⟨j, hl⟩ := (hS _ _ ha).2 i
    rw [hb] at hl
    obtain ⟨b', hp, hbb⟩ := hl.ok_left
    obtain ⟨x', hx', hxx⟩ := ih b' hbb
    exact ⟨x', .next j hp hx', hxx⟩

variable {E : α → α → Prop}

theorem Lift.symm (hE : Equivalence E) : {x y : Except ε α} → Lift E x y → Lift E y x
  | .ok _, .ok _, h => hE.symm h
  | .error _, .error _, h => Eq.symm h
  | .ok _, .error _, h => h.elim
  | .error _, .ok _, h => h.elim

theorem Lift.trans (hE : Equivalence E) : {x y z : Except ε α} → Lift E x y → Lift E y z → Lift E x z
  | .ok _, .ok _, .ok _, h, h' => hE.trans h h'
  | .error _, .error _, .error _, h, h' => Eq.trans h h'
  | .ok _, .error _, _, h, _ => h.elim
  | .error _, .ok _, _, h, _ => h.elim
  | .ok _, .ok _, .error _, _, h' => h'.elim
  | .error _, .error _, .ok _, _, h' => h'.elim

theorem Lift.faults : {x y : Except ε α} → Lift E x y → Faults x → Faults y
  | .error _, .error _, _, _ => trivial
  | .ok _, _, _, h => h.elim
  | .error _, .ok _, h, _ => h.elim

theorem Agree.symm (hE : Equivalence E) {x y : Except ε α} : Agree E x y → Agree E y x
  | .inl h => .inl (h.symm hE)
  | .inr ⟨hx, hy⟩ => .inr ⟨hy, hx⟩

theorem Agree.trans (hE : Equivalence E) {x y z : Except ε α} : Agree E x y → Agree E y z → Agree E x z
  | .inl h, .inl h' => .inl (h.trans hE h')
  | .inl h, .inr ⟨hy, hz⟩ => .inr ⟨(h.symm hE).faults hy, hz⟩
  | .inr ⟨hx, hy⟩, .inl h' => .inr ⟨hx, h'.faults hy⟩
  | .inr ⟨hx, _⟩, .inr ⟨_, hz⟩ => .inr ⟨hx, hz⟩

theorem Agree.faults (hE : Equivalence E) {x y : Except ε α} (h : Agree E x y) (hy : Faults y) : Faults x := by
  rcases h with h | ⟨hx, _⟩
  · exact (h.symm hE).faults hy
  · exact hx

/-- Every two runs of a system whose distinct enabled steps commute in one step agree. The steps need commute only
where a run with fuel left can be: `I n` holds where `n` steps of fuel are left, and a step takes one. -/
theorem runs_agree {I : Nat → α → Prop} (hE : Equivalence E) (hS : Simulates S E) (hD : ∀ n, Commutes S (I (n + 1)) E)
    (hI : ∀ n a i b, I (n + 1) a → S.pick a i = .ok b → I n b) :
    (n : Nat) → (a : α) → I n a → {r r' : Except ε α} → Runs S n a r → Runs S n a r' → Agree E r r' := by
  intro n
  induction n with
  | zero =>
    intro a _ r r' hr hr'
    cases hr with
    | done h => cases hr' with
      | done _ => exact .inl (hE.refl a)
      | limit h' => exact absurd h h'
    | limit h => cases hr' with
      | done h' => exact absurd h' h
      | limit _ => exact .inl rfl
  | succ n ih =>
    intro a ha r r' hr hr'
    have faulty : ∀ b, I n b → ∀ j, Faults (S.pick b j) → ∀ {r}, Runs S n b r → Faults r := by
      intro b hb j hf r hr
      cases n with
      | zero => rw [runs_limit (ne0 j) hr]; trivial
      | succ m =>
        revert hf
        cases hp : S.pick b j with
        | ok _ => intro hf; exact hf.elim
        | error e => intro _; exact (ih b hb hr (.fault j hp)).faults hE trivial
    have mixed : ∀ (i j : Fin (S.len a)) b e, i ≠ j → S.pick a i = .ok b → S.pick a j = .error e → I (n + 1) a →
        ∀ {r}, Runs S n b r → Faults r := by
      intro i j b e hij hb he ha r hr
      obtain ⟨j', hf⟩ := (hD n a ha i j hij b hb).2 e he
      exact faulty b (hI n a i b ha hb) j' hf hr
    cases hr with
    | done h => cases hr' with
      | done _ => exact .inl (hE.refl a)
      | fault j _ => exact absurd h (ne0 j)
      | next j _ _ => exact absurd h (ne0 j)
    | @fault _ _ e i he => cases hr' with
      | done h => exact absurd h (ne0 i)
      | fault _ _ => exact .inr ⟨trivial, trivial⟩
      | @next _ _ b _ j hb hrb =>
        have hij : j ≠ i := fun h => by subst h; rw [he] at hb; cases hb
        exact .inr ⟨trivial, mixed j i b e hij hb he ha hrb⟩
    | @next _ _ b _ i hb hrb =>
      cases hr' with
      | done h => exact absurd h (ne0 i)
      | @fault _ _ e j he =>
        have hij : i ≠ j := fun h => by subst h; rw [he] at hb; cases hb
        exact .inr ⟨mixed i j b e hij hb he ha hrb, trivial⟩
      | @next _ _ c _ j hc hrc =>
        by_cases hij : i = j
        · subst hij
          rw [hb] at hc
          cases hc
          exact ih b (hI n a i b ha hb) hrb hrc
        obtain ⟨j', i', hl⟩ := (hD n a ha i j hij b hb).1 c hc
        have hIb := hI n a i b ha hb
        have hIc := hI n a j c ha hc
        cases n with
        | zero =>
          rw [runs_limit (ne0 j') hrb, runs_limit (ne0 i') hrc]
          exact .inl rfl
        | succ m =>
          revert hl
          cases hpb : S.pick b j' with
          | error e =>
            cases hpc : S.pick c i' with
            | ok _ => intro hl; exact ((hl.symm hE).faults hE trivial).elim
            | error e' =>
              intro hl
              have h1 := ih b hIb hrb (.fault j' hpb)
              have h2 := ih c hIc (.fault i' hpc) hrc
              exact h1.trans hE ((Agree.trans hE hl h2))
          | ok d =>
            cases hpc : S.pick c i' with
            | error _ => intro hl; exact (hl.faults hE trivial).elim
            | ok d' =>
              intro hl
              obtain ⟨_, hd, hdd⟩ := hl.ok_left
              cases hd
              have hx := runs_first S m d
              obtain ⟨x', hx', hxx⟩ := runs_sim hS hx d' hdd
              have h1 := ih b hIb hrb (.next j' hpb hx)
              have h2 := ih c hIc (.next i' hpc hx') hrc
              exact h1.trans hE ((Agree.trans hE hxx h2))

/-- The equivalence `B` generates: what states are once every renaming and reordering `B` allows is chained. -/
inductive EqvGen (B : α → α → Prop) : α → α → Prop
  | base {a b : α} : B a b → EqvGen B a b
  | refl (a : α) : EqvGen B a a
  | symm {a b : α} : EqvGen B a b → EqvGen B b a
  | trans {a b c : α} : EqvGen B a b → EqvGen B b c → EqvGen B a c

theorem EqvGen.equiv {B : α → α → Prop} : Equivalence (EqvGen B) := ⟨.refl, .symm, .trans⟩

theorem Agree.mono {E E' : α → α → Prop} (h : ∀ {a b}, E a b → E' a b) : {x y : Except ε α} → Agree E x y → Agree E' x y
  | .ok _, .ok _, .inl hl => .inl (h hl)
  | .error _, .error _, .inl hl => .inl hl
  | .ok _, .error _, .inl hl | .error _, .ok _, .inl hl => hl.elim
  | _, _, .inr hf => .inr hf

theorem Agree.refl (hE : Equivalence E) : (x : Except ε α) → Agree E x x
  | .ok a => .inl (hE.refl a)
  | .error _ => .inl rfl

/-- Steps that respect a symmetric relation respect the equivalence it generates, so a simulation needs proving only
for one renaming at a time. -/
theorem Simulates.closure {B : α → α → Prop} (hB : ∀ {a b}, B a b → B b a) (hS : Simulates S B) :
    Simulates S (EqvGen B) := by
  have both : ∀ {a b}, EqvGen B a b →
      (S.len a = S.len b ∧ ∀ i, ∃ j, Agree (EqvGen B) (S.pick a i) (S.pick b j)) ∧
      (∀ j, ∃ i, Agree (EqvGen B) (S.pick b j) (S.pick a i)) := by
    intro a b h
    induction h with
    | base h =>
      refine ⟨⟨(hS _ _ h).1, fun i => ?_⟩, fun j => ?_⟩
      · obtain ⟨j, hl⟩ := (hS _ _ h).2 i
        exact ⟨j, hl.mono .base⟩
      · obtain ⟨i, hl⟩ := (hS _ _ (hB h)).2 j
        exact ⟨i, hl.mono .base⟩
    | refl a => exact ⟨⟨rfl, fun i => ⟨i, .refl EqvGen.equiv _⟩⟩, fun j => ⟨j, .refl EqvGen.equiv _⟩⟩
    | symm _ ih => exact ⟨⟨ih.1.1.symm, ih.2⟩, ih.1.2⟩
    | trans _ _ ih1 ih2 =>
      refine ⟨⟨ih1.1.1.trans ih2.1.1, fun i => ?_⟩, fun k => ?_⟩
      · obtain ⟨j, h1⟩ := ih1.1.2 i
        obtain ⟨k, h2⟩ := ih2.1.2 j
        exact ⟨k, h1.trans EqvGen.equiv h2⟩
      · obtain ⟨j, h2⟩ := ih2.2 k
        obtain ⟨i, h1⟩ := ih1.2 j
        exact ⟨i, h2.trans EqvGen.equiv h1⟩
  exact fun a b h => (both h).1

variable (S) in
/-- The states runs from `a` pass through, picking any enabled step each time. -/
inductive Reach (a : α) : α → Prop
  | refl : Reach a a
  | step {b c : α} (i : Fin (S.len b)) : Reach a b → S.pick b i = .ok c → Reach a c

end Tazuna.Ir.Diamond
