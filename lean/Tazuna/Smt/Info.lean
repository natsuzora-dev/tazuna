import Tazuna.Smt.Graph

/-! What can be told of each part of a graph from the way it is written: the variables it reads, its
sort, and which of its variables it holds only few values of.

It is told once for each part, from what is told of the parts it names. -/

namespace Tazuna.Smt

/-- Where a condition holds, the variable of this level is one of few values once the others are
given. -/
structure Tie where
  level : Nat
  given : List Nat

structure Info where
  /-- the levels of the variables it reads -/
  free : List Nat
  /-- none where an operator or a symbol is given what is not of its sorts -/
  srt : Option Srt
  /-- none where it is never true -/
  ties : Option (List Tie)

/-! ## What it means -/

/-- What `Tie` says of a condition. -/
def Tie.Holds (d : Worth) (t : Tie) : Prop :=
  ∀ ρ : Asn, Few fun v => ∃ ρ' : Asn, (∀ m, m ∈ t.given → ρ' m = ρ m) ∧ ρ' t.level = v ∧
    (d ρ').toBool = true

structure Info.Says (d : Worth) (i : Info) : Prop where
  free : ∀ ρ ρ' : Asn, (∀ l, l ∈ i.free → ρ l = ρ' l) → d ρ = d ρ'
  srt : ∀ s, i.srt = some s → i.free = [] → ∀ ρ, (d ρ).Has s
  never : i.ties = none → ∀ ρ, (d ρ).toBool = false
  ties : ∀ ts, i.ties = some ts → ∀ t, t ∈ ts → t.Holds d

theorem Few.mono {P Q : SVal → Prop} (h : Few Q) (hp : ∀ v, P v → Q v) : Few P :=
  h.imp fun _ hx v hv => hx v (hp v hv)

theorem Few.or {P Q : SVal → Prop} (hp : Few P) (hq : Few Q) : Few fun v => P v ∨ Q v := by
  obtain ⟨xs, hx⟩ := hp
  obtain ⟨ys, hy⟩ := hq
  exact ⟨xs ++ ys, fun v hv => List.mem_append.2 (hv.imp (hx v) (hy v))⟩

theorem Few.each {Q : SVal → SVal → Prop} (hq : ∀ u, Few (Q u)) :
    ∀ xs : List SVal, Few fun v => ∃ u, u ∈ xs ∧ Q u v
  | [] => ⟨[], fun _ ⟨_, h, _⟩ => by cases h⟩
  | x :: xs => ((hq x).or (Few.each hq xs)).mono fun v ⟨u, hu, h⟩ => by
      rcases List.mem_cons.1 hu with rfl | hu
      · exact .inl h
      · exact .inr ⟨u, hu, h⟩

/-- Few values, and few for each of them. -/
theorem Few.bind {P : SVal → Prop} {Q : SVal → SVal → Prop} (hp : Few P) (hq : ∀ u, Few (Q u)) :
    Few fun v => ∃ u, P u ∧ Q u v := by
  obtain ⟨xs, hx⟩ := hp
  exact (Few.each hq xs).mono fun v ⟨u, hu, h⟩ => ⟨u, hx u hu, h⟩

theorem few_eq (u : SVal) : Few fun v => v = u := ⟨[u], fun v hv => by simp [hv]⟩

theorem few_between (a b : Int) : Few fun v => ∃ n, v = .num n ∧ a ≤ n ∧ n < b :=
  ⟨(List.range (b - a).toNat).map fun i => .num (a + (i : Nat)), fun v ⟨n, hv, h₁, h₂⟩ =>
    List.mem_map.2 ⟨(n - a).toNat, by rw [List.mem_range]; omega, by rw [hv]; congr 1; omega⟩⟩

/-! ## Telling it -/

/-- These and those, each once. -/
def join' (a b : List Nat) : List Nat := a ++ b.filter (!a.contains ·)

theorem mem_join' {a b : List Nat} {l : Nat} : l ∈ join' a b ↔ l ∈ a ∨ l ∈ b := by
  simp only [join', List.mem_append, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not]
  by_cases h : l ∈ a <;> simp [h]

namespace Tie

/-- One tie for each level is kept, the one that needs the fewest others. -/
def add (t : Tie) (ts : List Tie) : List Tie :=
  if ts.any fun u => u.level == t.level && u.given.length ≤ t.given.length then ts
  else t :: ts.filter (·.level != t.level)

theorem mem_add {t u : Tie} {ts : List Tie} (h : u ∈ t.add ts) : u = t ∨ u ∈ ts := by
  unfold add at h
  split at h
  · exact .inr h
  · exact (List.mem_cons.1 h).imp id fun h => (List.mem_filter.1 h).1

def both : Option (List Tie) → Option (List Tie) → Option (List Tie)
  | some a, some b => some (a.foldr add b)
  | _, _ => none

def either : Option (List Tie) → Option (List Tie) → Option (List Tie)
  | none, b => b
  | a, none => a
  | some a, some b => some <| a.flatMap fun t =>
      (b.filter (·.level == t.level)).map fun u => ⟨t.level, join' t.given u.given⟩

/-- Under a binder that says there is a value, what is given that value is given what ties it. -/
def under (m : Nat) (ts : List Tie) : List Tie :=
  ts.flatMap fun t =>
    if t.level == m then []
    else if t.given.contains m then
      (ts.filter fun u => u.level == m && !u.given.contains m).map fun u =>
        ⟨t.level, join' (t.given.filter (· != m)) u.given⟩
    else [t]

end Tie

variable {I : Interp} {G : Graph}

theorem Tie.Holds.mono {d e : Worth} {t : Tie} (h : t.Holds e)
    (hd : ∀ ρ, (d ρ).toBool = true → (e ρ).toBool = true) : t.Holds d :=
  fun ρ => (h ρ).mono fun _ ⟨ρ', h₁, h₂, h₃⟩ => ⟨ρ', h₁, h₂, hd ρ' h₃⟩

/-- What is said of a condition's ties. -/
def Tied (d : Worth) (o : Option (List Tie)) : Prop :=
  (o = none → ∀ ρ, (d ρ).toBool = false) ∧ ∀ ts, o = some ts → ∀ t, t ∈ ts → t.Holds d

theorem Tied.nothing {d : Worth} : Tied d (some []) :=
  ⟨nofun, fun _ h _ ht => by cases h; cases ht⟩

theorem Tied.one {d : Worth} {t : Tie} (h : t.Holds d) : Tied d (some [t]) :=
  ⟨nofun, fun _ hs u hu => by cases hs; cases List.mem_singleton.1 hu; exact h⟩

theorem Tied.both {a b d : Worth} {x y : Option (List Tie)} (ha : Tied a x) (hb : Tied b y)
    (h : ∀ ρ, (d ρ).toBool = true → (a ρ).toBool = true ∧ (b ρ).toBool = true) :
    Tied d (Tie.both x y) := by
  have no : ∀ ρ, (a ρ).toBool = false ∨ (b ρ).toBool = false → (d ρ).toBool = false := fun ρ g => by
    cases hd : (d ρ).toBool
    · rfl
    · have := h ρ hd; rcases g with g | g <;> simp_all
  match x, y with
  | none, _ => exact ⟨fun _ ρ => no ρ (.inl (ha.1 rfl ρ)), nofun⟩
  | some _, none => exact ⟨fun _ ρ => no ρ (.inr (hb.1 rfl ρ)), nofun⟩
  | some xs, some ys =>
    refine ⟨nofun, fun ts hs t ht => ?_⟩
    cases hs
    have : t ∈ xs ∨ t ∈ ys := by
      have ha := ha.2 xs rfl
      clear ha
      induction xs with
      | nil => exact .inr ht
      | cons z zs ih =>
        rcases Tie.mem_add ht with rfl | ht
        · exact .inl (List.mem_cons_self ..)
        · exact (ih ⟨nofun, fun _ h t ht => by
            cases h; exact ha.2 _ rfl t (List.mem_cons_of_mem _ ht)⟩ ht).imp
              (List.mem_cons_of_mem _) id
    rcases this with ht | ht
    · exact (ha.2 _ rfl t ht).mono fun ρ hd => (h ρ hd).1
    · exact (hb.2 _ rfl t ht).mono fun ρ hd => (h ρ hd).2

theorem Tied.either {a b d : Worth} {x y : Option (List Tie)} (ha : Tied a x) (hb : Tied b y)
    (h : ∀ ρ, (d ρ).toBool = true → (a ρ).toBool = true ∨ (b ρ).toBool = true) :
    Tied d (Tie.either x y) := by
  match x, y with
  | none, y =>
    have hd : ∀ ρ, (d ρ).toBool = true → (b ρ).toBool = true := fun ρ hd =>
      (h ρ hd).elim (fun g => by rw [ha.1 rfl ρ] at g; cases g) id
    refine ⟨fun hy ρ => ?_, fun ts hs t ht => (hb.2 ts hs t ht).mono hd⟩
    cases g : (d ρ).toBool
    · rfl
    · have := hd ρ g; rw [hb.1 hy ρ] at this; cases this
  | some xs, none =>
    exact ⟨nofun, fun ts hs t ht => (ha.2 ts hs t ht).mono fun ρ hd =>
      (h ρ hd).elim id (fun g => by rw [hb.1 rfl ρ] at g; cases g)⟩
  | some xs, some ys =>
    refine ⟨nofun, fun ts hs t ht ρ => ?_⟩
    cases hs
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ht
    obtain ⟨hz, hl⟩ := List.mem_filter.1 hz
    have hl := beq_iff_eq.1 hl
    refine ((ha.2 xs rfl u hu ρ).or (hb.2 ys rfl z hz ρ)).mono fun v ⟨ρ', h₁, h₂, h₃⟩ => ?_
    exact (h ρ' h₃).imp (fun g => ⟨ρ', fun m hm => h₁ m (mem_join'.2 (.inl hm)), h₂, g⟩)
      (fun g => ⟨ρ', fun m hm => h₁ m (mem_join'.2 (.inr hm)), by rw [hl]; exact h₂, g⟩)

theorem Tied.under {d e : Worth} {m : Nat} {o : Option (List Tie)} (hd : Tied d o)
    (h : ∀ ρ, (e ρ).toBool = true → ∃ v, (d (ρ.set m v)).toBool = true) :
    Tied e (o.map (Tie.under m)) := by
  match o with
  | none =>
    refine ⟨fun _ ρ => ?_, nofun⟩
    cases g : (e ρ).toBool
    · rfl
    · obtain ⟨v, hv⟩ := h ρ g; rw [hd.1 rfl] at hv; cases hv
  | some us =>
    refine ⟨nofun, fun ts hs t ht ρ => ?_⟩
    cases hs
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
    split at ht
    · cases ht
    rename_i hl
    have hl : u.level ≠ m := by simpa using hl
    split at ht
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ht
      obtain ⟨hz, hz'⟩ := List.mem_filter.1 hz
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at hz'
      refine ((hd.2 us rfl z hz ρ).bind fun x => hd.2 us rfl u hu (ρ.set m x)).mono
        fun v ⟨ρ', h₁, h₂, h₃⟩ => ?_
      obtain ⟨x, hx⟩ := h ρ' h₃
      refine ⟨x, ⟨ρ'.set m x, fun k hk => ?_, by rw [hz'.1, Asn.set_self], hx⟩,
        ρ'.set m x, fun k hk => ?_, by rw [Asn.set_other _ _ hl]; exact h₂, hx⟩
      · rw [Asn.set_other _ _ (by rintro rfl; exact hz'.2 hk)]
        exact h₁ k (mem_join'.2 (.inr hk))
      · by_cases g : k = m
        · rw [g, Asn.set_self, Asn.set_self]
        · rw [Asn.set_other _ _ g, Asn.set_other _ _ g]
          exact h₁ k (mem_join'.2 (.inl (List.mem_filter.2 ⟨hk, by simpa using g⟩)))
    · rename_i hm
      have hm : m ∉ u.given := by simpa using hm
      obtain rfl := List.mem_singleton.1 ht
      refine (hd.2 us rfl t hu ρ).mono fun v ⟨ρ', h₁, h₂, h₃⟩ => ?_
      obtain ⟨x, hx⟩ := h ρ' h₃
      exact ⟨ρ'.set m x, fun k hk => by rw [Asn.set_other _ _ (by rintro rfl; exact hm hk)]; exact h₁ k hk,
        by rw [Asn.set_other _ _ hl]; exact h₂, hx⟩

/-! ## The table -/

/-- What is told of the first `k` parts. -/
structure Infos (G : Graph) (k : Nat) where
  arr : Layers Info
  size : arr.size = k
  says : ∀ (i : Nat) (info : Info), arr[i]? = some info → ∀ I, info.Says (G.worth I i)

namespace Infos

variable {k : Nat}

def look (s : Infos G k) (j : Nat) : Info :=
  if h : j < s.arr.size then s.arr[j] else ⟨[], none, some []⟩

theorem look_says (s : Infos G k) {j : Nat} (h : j < k) (I : Interp) :
    (s.look j).Says (G.worth I j) := by
  have h : j < s.arr.size := by rw [s.size]; exact h
  rw [look, dite_eq_left h]
  exact s.says j _ (Layers.getElem?_eq_getElem h) I

def frees (s : Infos G k) (as : List Nat) : List Nat :=
  as.foldr (fun a acc => join' (s.look a).free acc) []

def srts (s : Infos G k) : List Nat → Option (List Srt)
  | [] => some []
  | a :: as => match (s.look a).srt, s.srts as with
    | some x, some xs => some (x :: xs)
    | _, _ => none

/-- The level of the variable a part is, where it is one. -/
def _root_.Tazuna.Smt.Graph.var? (G : Graph) (i : Nat) : Option Nat :=
  match G.nodes[i]? with
  | some (.bnd l _) => some l
  | _ => none

/-- A variable equal to `b`. -/
def eqTie (s : Infos G k) (a b : Nat) : Option (List Tie) :=
  match G.var? a with
  | some l => some [⟨l, (s.look b).free⟩]
  | none => some []

/-- A whole number from one bound up to another. -/
def rangeTie (s : Infos G k) (a b : Nat) : Option (List Tie) :=
  match G.nodes[a]?, G.nodes[b]? with
  | some (.app .le [lo, x]), some (.app .lt [y, hi]) =>
      if x = y then match G.var? x with
        | some l => some [⟨l, join' (s.look lo).free (s.look hi).free⟩]
        | none => some []
      else some []
  | _, _ => some []

/-- The key a table is asked for. -/
def keyTie (s : Infos G k) (as : List Nat) : Option (List Tie) :=
  match as.getLast?.bind G.var? with
  | some l => some [⟨l, s.frees as.dropLast⟩]
  | none => some []

def appTies (s : Infos G k) : SOp Alts → List Nat → Option (List Tie)
  | .and, [a, b] => Tie.both (s.rangeTie a b) (Tie.both (s.look a).ties (s.look b).ties)
  | .or, [a, b] | .ite, [_, a, b] => Tie.either (s.look a).ties (s.look b).ties
  | .eq, [a, b] => Tie.both (s.eqTie a b) (s.eqTie b a)
  | _, _ => some []

/-- What is told of a part over parts that are told of. -/
def tell (s : Infos G k) : Node → Info
  | .bnd l t => ⟨[l], some t, some []⟩
  | .int _ => ⟨[], some .int, some []⟩
  | .bool b => ⟨[], some .bool, if b then some [] else none⟩
  | .txt _ => ⟨[], some .str, some []⟩
  | .at f as =>
      ⟨s.frees as, if s.srts as = some f.dom then some f.cod else none,
        match f with | .keys .. => s.keyTie as | .fn .. => some []⟩
  | .app o as => ⟨s.frees as, (s.srts as).bind o.srt, s.appTies o as⟩
  | .quant q l t _ b =>
      ⟨(s.look b).free.filter (· != l), some (match q with | .that => t | .all | .ex => .bool),
        match q with | .ex => (s.look b).ties.map (Tie.under l) | .all | .that => some []⟩
  | .fold _ l _ _ c a =>
      ⟨(join' (s.look c).free (s.look a).free).filter (· != l), some .int, some []⟩

/-! ### It is so -/

theorem mem_frees {s : Infos G k} {l : Nat} : ∀ {as : List Nat},
    l ∈ s.frees as ↔ ∃ a, a ∈ as ∧ l ∈ (s.look a).free
  | [] => by simp [frees]
  | a :: as => by
      have := mem_frees (s := s) (l := l) (as := as)
      simp only [frees, List.foldr_cons] at this ⊢
      rw [mem_join', this]; simp

theorem frees_says {s : Infos G k} {as : List Nat} (h : ∀ a, a ∈ as → a < k) {ρ ρ' : Asn}
    (hr : ∀ l, l ∈ s.frees as → ρ l = ρ' l) :
    (as.map fun a => G.worth I a ρ) = as.map fun a => G.worth I a ρ' :=
  List.map_congr_left fun a ha => (s.look_says (h a ha) I).free ρ ρ' fun l hl =>
    hr l (mem_frees.2 ⟨a, ha, hl⟩)

theorem srts_says {s : Infos G k} : ∀ {as : List Nat} {ts : List Srt}, (∀ a, a ∈ as → a < k) →
    s.srts as = some ts → s.frees as = [] → ∀ ρ, SVal.HasL (as.map fun a => G.worth I a ρ) ts
  | [], _, _, h, _, _ => by cases h; exact trivial
  | a :: as, ts, ha, h, hf, ρ => by
      rw [srts] at h
      split at h <;> cases h
      rename_i h₁ h₂
      have none_ : ∀ b, b ∈ a :: as → (s.look b).free = [] := fun b hb =>
        List.eq_nil_iff_forall_not_mem.2 fun l hl => by
          have := mem_frees.2 ⟨b, hb, hl⟩; rw [hf] at this; cases this
      refine ⟨(s.look_says (ha a (by simp)) I).srt _ h₁ (none_ a (by simp)) ρ,
        srts_says (fun b hb => ha b (by simp [hb])) h₂ (List.eq_nil_iff_forall_not_mem.2 fun l hl => ?_) ρ⟩
      obtain ⟨b, hb, hl⟩ := mem_frees.1 hl
      rw [none_ b (by simp [hb])] at hl; cases hl

theorem var_worth {i l : Nat} (h : G.var? i = some l) (ρ : Asn) : G.worth I i ρ = ρ l := by
  unfold Graph.var? at h
  split at h <;> cases h
  rename_i hn
  rw [Graph.worth_node hn]; rfl

theorem look_tied (s : Infos G k) {j : Nat} (h : j < k) (I : Interp) :
    Tied (G.worth I j) (s.look j).ties :=
  ⟨(s.look_says h I).never, (s.look_says h I).ties⟩

theorem eqTie_says {s : Infos G k} {a b : Nat} (hb : b < k) {d : Worth}
    (h : ∀ ρ, (d ρ).toBool = true → G.worth I a ρ = G.worth I b ρ) : Tied d (s.eqTie a b) := by
  unfold eqTie
  split
  · rename_i l hl
    refine .one fun ρ => (few_eq (G.worth I b ρ)).mono fun v ⟨ρ', h₁, h₂, h₃⟩ => ?_
    rw [← h₂, ← var_worth hl ρ', h ρ' h₃]
    exact (s.look_says hb I).free ρ' ρ h₁
  · exact .nothing

theorem rangeTie_says {s : Infos G k} {a b : Nat} (ha : a < k) (hb : b < k) {d : Worth}
    (h : ∀ ρ, (d ρ).toBool = true → (G.worth I a ρ).toBool = true ∧ (G.worth I b ρ).toBool = true) :
    Tied d (s.rangeTie a b) := by
  unfold rangeTie
  split
  · rename_i lo x y hi hna hnb
    split
    · rename_i hxy
      subst hxy
      split
      · rename_i l hl
        have hlo := G.below a _ hna lo (by simp [Node.kids])
        have hhi := G.below b _ hnb hi (by simp [Node.kids])
        refine .one fun ρ => (few_between (G.worth I lo ρ).toInt (G.worth I hi ρ).toInt).mono
          fun v ⟨ρ', h₁, h₂, h₃⟩ => ?_
        have e₁ : G.worth I lo ρ' = G.worth I lo ρ := (s.look_says (Nat.lt_trans hlo ha) I).free _ _
          fun m hm => h₁ m (mem_join'.2 (.inl hm))
        have e₂ : G.worth I hi ρ' = G.worth I hi ρ := (s.look_says (Nat.lt_trans hhi hb) I).free _ _
          fun m hm => h₁ m (mem_join'.2 (.inr hm))
        obtain ⟨g₁, g₂⟩ := h ρ' h₃
        rw [Graph.worth_node hna] at g₁
        rw [Graph.worth_node hnb] at g₂
        simp only [Node.worth, List.map_cons, List.map_nil, var_worth hl, h₂, e₁, e₂, sop] at g₁ g₂
        clear h h₁ h₂ h₃ e₁ e₂
        generalize G.worth I hi ρ = u at g₂ ⊢
        match v, u, g₂ with
        | .num _, .num _, g₂ => exact ⟨_, rfl, of_decide_eq_true g₁, of_decide_eq_true g₂⟩
      · exact .nothing
    · exact .nothing
  · exact .nothing

theorem keyTie_says {s : Infos G k} {as : List Nat} (ha : ∀ a, a ∈ as → a < k) {n : String}
    {outer : List Srt} {key : Srt} {d : Worth}
    (h : ∀ ρ, d ρ = I.app (.keys n outer key) (as.map fun a => G.worth I a ρ)) :
    Tied d (s.keyTie as) := by
  unfold keyTie
  split
  · rename_i l hl
    obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.1 hx
    rw [List.dropLast_concat]
    refine .one fun ρ => (I.few n outer key (pre.map fun a => G.worth I a ρ)).mono
      fun v ⟨ρ', h₁, h₂, h₃⟩ => ?_
    rw [h, List.map_append, List.map_cons, List.map_nil, var_worth hv, h₂,
      frees_says (s := s) (fun a h => ha a (by simp [h])) h₁] at h₃
    exact h₃
  · exact .nothing

theorem appTies_says {s : Infos G k} {o : SOp Alts} {as : List Nat}
    (ha : ∀ a, a ∈ as → a < k) :
    Tied (fun ρ => sop o (as.map fun a => G.worth I a ρ)) (s.appTies o as) := by
  unfold appTies
  split
  · rename_i a b
    have h : ∀ ρ, (sop .and ([a, b].map fun a => G.worth I a ρ)).toBool = true →
        (G.worth I a ρ).toBool = true ∧ (G.worth I b ρ).toBool = true := fun ρ h => by
      simpa [sop, SVal.toBool] using h
    exact .both (a := fun ρ => sop .and ([a, b].map fun a => G.worth I a ρ))
      (rangeTie_says (ha a (by simp)) (ha b (by simp)) h)
      (.both (s.look_tied (ha a (by simp)) I) (s.look_tied (ha b (by simp)) I) h)
      fun ρ h => ⟨h, h⟩
  · rename_i a b
    refine .either (s.look_tied (ha a (by simp)) I) (s.look_tied (ha b (by simp)) I) fun ρ h => ?_
    simpa [sop, SVal.toBool] using h
  · rename_i c a b
    refine .either (s.look_tied (ha a (by simp)) I) (s.look_tied (ha b (by simp)) I) fun ρ h => ?_
    simp only [List.map_cons, List.map_nil, sop] at h
    split at h
    · exact .inl h
    · exact .inr h
  · rename_i a b
    have h : ∀ ρ, (sop .eq ([a, b].map fun a => G.worth I a ρ)).toBool = true →
        G.worth I a ρ = G.worth I b ρ := fun ρ h => by
      simpa [sop, SVal.toBool, SVal.eqv_iff] using h
    exact .both (a := fun ρ => sop .eq ([a, b].map fun a => G.worth I a ρ))
      (eqTie_says (ha b (by simp)) h) (eqTie_says (ha a (by simp)) fun ρ g => (h ρ g).symm)
      fun ρ h => ⟨h, h⟩
  · exact .nothing

theorem tell_says (s : Infos G k) {n : Node} (h : ∀ j, j ∈ n.kids → j < k)
    (I : Interp) : (s.tell n).Says (n.worth I (G.worth I)) := by
  have mk : ∀ {i : Info} {d : Worth}, (∀ ρ ρ' : Asn, (∀ l, l ∈ i.free → ρ l = ρ' l) → d ρ = d ρ') →
      (∀ s, i.srt = some s → i.free = [] → ∀ ρ, (d ρ).Has s) → Tied d i.ties → i.Says d :=
    fun h₁ h₂ h₃ => ⟨h₁, h₂, h₃.1, h₃.2⟩
  have set_ : ∀ {l : Nat} {xs : List Nat} {ρ ρ' : Asn} {v : SVal},
      (∀ m, m ∈ xs.filter (· != l) → ρ m = ρ' m) → ∀ m, m ∈ xs → ρ.set l v m = ρ'.set l v m :=
    fun {l xs ρ ρ' v} hr m hm => by
      by_cases g : m = l
      · rw [g, Asn.set_self, Asn.set_self]
      · rw [Asn.set_other _ _ g, Asn.set_other _ _ g]
        exact hr m (List.mem_filter.2 ⟨hm, by simpa using g⟩)
  cases n with
  | bnd l t => exact mk (fun ρ ρ' g => g l (by simp [tell])) (fun _ _ g => by simp [tell] at g) .nothing
  | int n => exact mk (fun _ _ _ => rfl) (fun _ g _ _ => by cases g; trivial) .nothing
  | bool b =>
    refine mk (fun _ _ _ => rfl) (fun _ g _ _ => by cases g; trivial) ?_
    cases b
    · exact ⟨fun _ _ => rfl, nofun⟩
    · exact .nothing
  | txt t => exact mk (fun _ _ _ => rfl) (fun _ g _ _ => by cases g; trivial) .nothing
  | «at» f as =>
    refine mk (fun ρ ρ' g => congrArg (I.app f) (frees_says h g)) (fun t g _ ρ => ?_) ?_
    · simp only [tell] at g
      split at g <;> cases g
      exact I.has f _
    · cases f with
      | fn _ _ _ => exact .nothing
      | keys n o x => exact keyTie_says h fun ρ => rfl
  | app o as =>
    refine mk (fun ρ ρ' g => congrArg (sop o) (frees_says h g)) (fun t g hf ρ => ?_)
      (appTies_says h)
    obtain ⟨ts, h₁, h₂⟩ := Option.bind_eq_some_iff.1 g
    exact sop_has h₂ (srts_says h h₁ hf ρ)
  | quant q l t p b =>
    have hb : b < k := h b (by simp [Node.kids])
    refine mk (fun ρ ρ' g => ?_) (fun u g _ ρ => ?_) ?_
    · have : (fun v => (G.worth I b (ρ.set l v)).toBool = true) =
          fun v => (G.worth I b (ρ'.set l v)).toBool = true := funext fun v => by
        rw [(s.look_says hb I).free _ _ (set_ g)]
      exact congrArg (q.over t) this
    · cases q <;> cases g
      · trivial
      · trivial
      · show (thatOver t _).Has t
        unfold thatOver
        split
        · rename_i g; exact g.choose_spec.1
        · exact t.junk_has
    · cases q
      · exact .nothing
      · refine (s.look_tied hb I).under fun ρ g => ?_
        obtain ⟨v, _, hv⟩ := toBool_boolVal.1 g
        exact ⟨v, hv⟩
      · exact .nothing
  | fold g l t p c a =>
    have hc := s.look_says (h c (by simp [Node.kids])) I
    have ha := s.look_says (h a (by simp [Node.kids])) I
    refine mk (fun ρ ρ' e => ?_) (fun u e _ ρ => ?_) .nothing
    · have e₁ : (fun v => G.worth I c (ρ.set l v)) = fun v => G.worth I c (ρ'.set l v) :=
        funext fun v => hc.free _ _ fun m hm => set_ e m (mem_join'.2 (.inl hm))
      have e₂ : (fun v => G.worth I a (ρ.set l v)) = fun v => G.worth I a (ρ'.set l v) :=
        funext fun v => ha.free _ _ fun m hm => set_ e m (mem_join'.2 (.inr hm))
      simp only [Node.worth]
      rw [show (fun v : SVal => v.Has t ∧ (G.worth I c (ρ.set l v)).toBool = true) =
          fun v => v.Has t ∧ (G.worth I c (ρ'.set l v)).toBool = true from
            funext fun v => by rw [congrFun e₁ v],
        show (fun v => (G.worth I a (ρ.set l v)).toInt) = fun v => (G.worth I a (ρ'.set l v)).toInt from
            funext fun v => by rw [congrFun e₂ v]]
    · cases e; cases g <;> trivial

def push (s : Infos G k) {n : Node} (h : G.nodes[k]? = some n) : Infos G (k + 1) where
  arr := s.arr.push (s.tell n)
  size := by rw [Layers.size_push, s.size]
  says i info hi I := by
    rw [Layers.getElem?_push, s.size] at hi
    split at hi
    · rename_i he
      cases hi; subst he
      rw [Graph.worth_node h]
      exact s.tell_says (G.below _ _ h) I
    · exact s.says i info hi I

/-- The rest of the table. What is told already is kept, so a part is told of once. -/
def rest {k : Nat} (s : Infos G k) (hk : k ≤ G.size) : Infos G G.size :=
  if h : k < G.size then (s.push (Layers.getElem?_eq_getElem h)).rest h
  else ⟨s.arr, s.size.trans (by omega), s.says⟩
  termination_by G.size - k

def settled (s : Infos G k) : Infos G k :=
  ⟨s.arr.settled, by rw [Layers.size_settled, s.size], fun i info h => s.says i info (by rwa [Layers.getElem?_settled] at h)⟩

/-- The table of a graph that holds every part of this one. -/
def onto {H : Graph} (s : Infos G G.size) (h : G.Ext H) : Infos H H.size :=
  have le : G.size ≤ H.size := by
    cases hs : G.size with
    | zero => omega
    | succ n => have := h.size (i := n) (by omega); omega
  let t : Infos H G.size := ⟨s.arr, s.size, fun i info hi I => by
    have : i < G.size := by rw [← s.size]; exact (Layers.getElem?_eq_some_iff.1 hi).1
    rw [h.worth this]; exact s.says i info hi I⟩
  t.rest le

def of (G : Graph) : Infos G G.size := (⟨{}, rfl, by simp [Layers.getElem?_def]⟩ : Infos G 0).rest (Nat.zero_le _)

end Infos

end Tazuna.Smt
