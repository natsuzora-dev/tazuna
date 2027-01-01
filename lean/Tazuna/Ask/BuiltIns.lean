import Tazuna.Ask.Tables

/-! Each form and each built-in, asked, stands for what it gives when run. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

variable {I : Interp} {w : World} {a b k v : Ty}

/-! ## Values of a context -/

/-- Each shape stands for its value. -/
def EnvRel (I : Interp) (w : World) : {ts : List Ty} → Env Run ts → Env Shape ts → Prop
  | [], _, _ => True
  | t :: _, e, s => Rel I t w e.1 s.1 ∧ EnvRel I w e.2 s.2

/-- Each function asked, at whatever place it is read, stands for the function run. -/
def FunsRel (I : Interp) (w : World) : {as : List Arg} → Funs Unit Run as → Funs Nat Shape as →
    Prop
  | [], _, _ => True
  | a :: _, f, g => (∀ w' (xs : Env Run a.under) (ss : Env Shape a.under), w ≤ w' → EnvHas xs →
      EnvRel I w' xs ss → Rel I a.ty w' (f.1 () xs) (g.1 w'.d ss)) ∧ FunsRel I w f.2 g.2

theorem EnvRel.mono {w' : World} (hw : w ≤ w') : ∀ {ts : List Ty} {e : Env Run ts}
    {s : Env Shape ts}, EnvRel I w e s → EnvRel I w' e s
  | [], _, _, _ => trivial
  | _ :: _, _, _, h => ⟨h.1.mono hw, EnvRel.mono hw h.2⟩

theorem EnvRel.lookup : ∀ {ctx : List Ty} {t : Ty} (x : Var ctx t) {e : Env Run ctx}
    {s : Env Shape ctx}, EnvRel I w e s → Rel I t w (Env.lookup x e) (Env.lookup x s)
  | _, _, .here, _, _, h => h.1
  | _, _, .there x, _, _, h => EnvRel.lookup x h.2

theorem EnvRel.append : ∀ {bs ctx : List Ty} {x : Env Run bs} {e : Env Run ctx}
    {y : Env Shape bs} {s : Env Shape ctx}, EnvRel I w x y → EnvRel I w e s →
    EnvRel I w (Env.append x e) (Env.append y s)
  | [], _, _, _, _, _, _, h => h
  | _ :: _, _, _, _, _, _, h, g => ⟨h.1, EnvRel.append h.2 g⟩

theorem relFields_ofEnv : ∀ {fs : Fields} {e : Env Run fs.tys} {s : Env Shape fs.tys},
    EnvRel I w e s → RelFields I fs w (Run.list fs e) (fieldsOfEnv fs s)
  | .nil, _, _, _ => rfl
  | .cons _ _ _, _, _, h => ⟨h.1, relFields_ofEnv h.2⟩

theorem envRel_ofFields : ∀ {fs : Fields} {xs : List Val} {ys : FieldShapes fs},
    RelFields I fs w xs ys → EnvRel I w (Run.fill fs xs) (envOfFields ys)
  | .nil, _, .nil, _ => trivial
  | .cons _ _ _, _ :: _, .cons _ _, h => ⟨h.1, envRel_ofFields h.2⟩
  | .cons _ _ _, [], .cons _ _, h => h.elim

/-! ## `case` -/

theorem picks_arms {t : Ty} {P : Shape t → Prop} : ∀ {cs : Ctors} {i : Nat} {xs : List Val}
    {es : Entries cs} {arms : Arms Shape cs t} {fs : Fields} (h : cs.at? i = some fs),
    RelEntries I cs w i xs es →
    (∀ ys, EnvRel I w (Run.fill fs xs) ys → P (arms i h ys)) → Picks I w P (armsOf es arms)
  | .cons _ _ _, 0, _, .present _ _ _, _, _, h, hr, hp => by
      cases h; exact .inl ⟨hr.1, hp _ (envRel_ofFields hr.2.1)⟩
  | .cons _ _ _, 0, _, .absent _, _, _, _, hr, _ => hr.elim
  | .cons _ _ _, _ + 1, _, .present _ _ es, _, _, h, hr, hp =>
      .inr ⟨hr.1, picks_arms (es := es) h hr.2 hp⟩
  | .cons _ _ _, _ + 1, _, .absent es, _, _, h, hr, hp => picks_arms (es := es) h hr hp

theorem rel_case {t : Ty} {dn : String} {cs : Ctors} {i : Nat} {xs : List Val} {fs : Fields}
    {u : Val} {x : Shape (.data dn cs)} {arms : Arms Shape cs t} (hu : Val.Has t u)
    (hx : Val.HasCtors cs i xs) (h : cs.at? i = some fs) (hr : Rel I (.data dn cs) w (.con i xs) x)
    (ha : ∀ ys, EnvRel I w (Run.fill fs xs) ys → Rel I t w u (arms i h ys)) :
    Rel I t w u (shapeCase x arms) :=
  (picks_arms h (hr.entriesOf hx) ha).choose (P := Rel I t w u) (Rel.merge hu)

theorem rel_withPair {t : Ty} {x y u : Val} {p : Shape (.pair k v)}
    {f : Shape k → Shape v → Shape t} (hu : Val.Has t u) (hp : Val.Has (.pair k v) (.con 0 [x, y]))
    (hr : Rel I (.pair k v) w (.con 0 [x, y]) p)
    (hf : ∀ s₁ s₂, Rel I k w x s₁ → Rel I v w y s₂ → Rel I t w u (f s₁ s₂)) :
    Rel I t w u (withPair f p) :=
  rel_case (i := 0) (fs := .cons none k (.cons none v .nil)) hu
    (by simpa only [Val.Has] using hp) rfl hr fun ys h => hf ys.1 ys.2.1 h.1 h.2.1

/-! ## Lists -/

theorem rel_onParts {t : Ty} {u : Val} {xs : List Val} {s : Shape (.list a)} {f : Parts a → Shape t}
    (hu : Val.Has t u) (h : RelList I (Rel I a) w xs s)
    (hf : ∀ ps, RelParts I (Rel I a) w xs ps → Rel I t w u (f ps)) :
    Rel I t w u (onParts f s) :=
  RelList.on (P := Rel I t w u) (Rel.merge hu) (fun _ h => hf _ (relParts_items h))
    (fun _ _ h => hf _ (relParts_indexed h)) h

theorem rel_cons {x : Val} {xs : List Val} {s : Shape a} {ss : Shape (.list a)}
    (hv : ∀ u, u ∈ x :: xs → Val.Has a u) (hx : Rel I a w x s) (h : RelList I (Rel I a) w xs ss) :
    Rel I (.list a) w (.lst (x :: xs)) (consS s ss) := by
  refine RelList.on (P := Rel I (.list a) w (.lst (x :: xs)))
    (Rel.merge (by simpa only [Val.Has] using hv)) (fun is hi => ⟨_, rfl, ?_⟩)
    (fun len at_ hs => ⟨_, rfl, ?_⟩) h
  · rw [relList_list]; exact ⟨hx, hi⟩
  · rw [relList_seq]
    refine ⟨?_, fun w' y i u hw hi hd => ?_⟩
    · have := den_add (den_int 1) hs.1
      rwa [show (1 : Int) + xs.length = ((x :: xs).length : Nat) by simp; omega] at this
    · have he := den_eq (r := i == 0) hd (den_int 0) (by simp)
      refine Rel.merge (hv u (List.mem_of_getElem? hi)) he (fun h => ?_) fun h => ?_
      · rw [beq_iff_eq] at h; subst h
        cases (by simpa using hi : x = u)
        exact hx.mono hw
      · cases i with
        | zero => simp at h
        | succ i =>
          refine hs.2 w' _ i u hw (by simpa using hi) ?_
          have := den_sub hd (den_int 1)
          rwa [show ((i + 1 : Nat) : Int) - 1 = i by omega] at this

theorem relItems_map {f : Shape a → Shape b} {g : Val → Val} : ∀ {xs : List Val} {ys : Items a},
    RelItems (Rel I a) w xs ys → (∀ u s, u ∈ xs → Rel I a w u s → Rel I b w (g u) (f s)) →
    RelItems (Rel I b) w (xs.map g) (ys.map f)
  | [], .nil, _, _ => trivial
  | _ :: _, .cons _ _, h, hf => ⟨hf _ _ (by simp) h.1, relItems_map h.2 fun u s hu => hf u s (by simp [hu])⟩
  | [], .cons .., h, _ | _ :: _, .nil, h, _ => h.elim

theorem rel_map {f : Nat → Shape a → Shape b} {g : Val → Val} {xs : List Val}
    {s : Shape (.list a)} (hv : ∀ u, u ∈ xs → Val.Has b (g u)) (h : RelList I (Rel I a) w xs s)
    (hf : Gives w (Rel I a) (Rel I b) xs f g) :
    Rel I (.list b) w (.lst (xs.map g)) (mapS w.d f s) := by
  refine RelList.on (P := Rel I (.list b) w (.lst (xs.map g)))
    (Rel.merge (by simpa only [Val.Has, List.forall_mem_map] using hv)) (fun is hi => ⟨_, rfl, ?_⟩)
    (fun len at_ hs => ⟨_, rfl, ?_⟩) h
  · rw [relList_list]
    exact relItems_map hi fun u s hu => hf w u s w.le_refl hu
  · rw [relList_seq]
    refine ⟨by simpa using hs.1, fun w' y i u hw hi hd => ?_⟩
    rw [List.getElem?_map] at hi
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hi
    exact hf w' x _ hw (List.mem_of_getElem? hx) (hs.2 w' y i x hw hx hd)

theorem rel_table {rows : List (Val × Val)} {has : Nat → Exp → Exp} {at_ : Nat → Exp → Shape v}
    (h : RelTable I (Rel I v) k w rows has at_) :
    Rel I (.table k v) w (.tbl rows) (.table has at_) := ⟨_, rfl, h⟩

theorem rel_bag {xs : List Val} {ps : Parts a} (h : RelParts I (Rel I a) w xs ps) :
    Rel I (.bag a) w (.bag xs) (.bag ps) := ⟨_, rfl, h⟩

/-! ## `table.from_list` -/

theorem rel_insertAll (hk : k.simple = true) : ∀ {ps : List Val} {is : Items (.pair k v)}
    {rows : List (Val × Val)} {acc : Shape (.table k v)},
    (∀ p, p ∈ ps → Val.Has (.pair k v) p) → Rows k v rows → RelItems (Rel I (.pair k v)) w ps is →
    Rel I (.table k v) w (.tbl rows) acc →
    Rel I (.table k v) w
      (.tbl ((ps.map rowOf).foldl (fun es e => Table.insert (Val.eqvAt k) e.1 e.2 es) rows))
      (insertAll is acc)
  | [], .nil, _, _, _, _, _, hr => by rw [insertAll]; exact hr
  | p :: ps, .cons s is, rows, acc, hp, h, hi, hr => by
      have hv := hp p (by simp)
      obtain ⟨x, y, rfl, hx, hy⟩ := has_pair hv
      have hi' := h.insert hx hy
      rw [insertAll, List.map_cons, List.foldl_cons]
      refine rel_insertAll hk (ps := ps) (fun p h => hp p (by simp [h])) hi' hi.2 ?_
      refine rel_withPair (rows_iff.2 hi') hv hi.1 fun s₁ s₂ h₁ h₂ => ?_
      obtain ⟨_, he, hr⟩ := hr
      cases he
      cases acc with
      | «opaque» hs _ => exact absurd hs (simple_table k v)
      | table has at_ => exact rel_table (rel_insertS h hx hy (h₁.toExp hk hx) h₂ hr)
  | [], .cons .., _, _, _, _, h, _ | _ :: _, .nil, _, _, _, _, h, _ => h.elim

theorem rel_lastPairs (hk : k.simple = true) {ps : List Val} {len : Exp}
    {at_ : Nat → Exp → Shape (.pair k v)} (hp : ∀ p, p ∈ ps → Val.Has (.pair k v) p)
    (hr : RelSeq I (Rel I (.pair k v)) w ps len at_) :
    Rel I (.table k v) w
      (.tbl ((ps.map rowOf).foldl (fun es e => Table.insert (Val.eqvAt k) e.1 e.2 es) []))
      (lastPairs len at_) := by
  have hall := has_rowOf hp
  have h0 : Rows k v [] := .nil hk
  refine rel_table ((relTable_iff (.insertAll _ hall h0)).2 fun w' x sv hw hd => ?_)
  rw [rowAt_insertAll sv _ hall h0]
  let q : Val → Bool := fun p => decide (toSVal k (rowOf p).1 = sv)
  let at? : Nat → Bool := fun i => match ps[i]? with | some p => q p | none => false
  have hrow : (rowAt k (ps.map rowOf).reverse sv).or (rowAt k [] sv) =
      (ps.reverse.find? q).map rowOf := by
    unfold rowAt
    rw [← List.map_reverse, List.find?_map, List.find?_nil, Option.or_none]; rfl
  rw [hrow]
  have item : ∀ {w'' y} {i : Nat} {p}, w ≤ w'' → ps[i]? = some p → Den I w'' y (.num i) →
      ∃ a b, p = .con 0 [a, b] ∧ Val.Has k a ∧ Val.Has v b ∧ Val.Has (.pair k v) p ∧
        Rel I (.pair k v) w'' p (at_ w''.d y) := fun hw hi hd => by
    have hv := hp _ (List.mem_of_getElem? hi)
    obtain ⟨a, b, he, ha, hb⟩ := has_pair hv
    exact ⟨a, b, he, ha, hb, hv, hr.2 _ _ _ _ hw hi hd⟩
  have holds : ∀ j, SVal.Has j .int → Den I (w'.bind j)
      (Exp.andS (inRange len (.bnd w'.d .int))
        (Exp.eq x (withPair (fun key _ => key) (at_ (w'.d + 1) (.bnd w'.d .int))).toExp))
      (.tf (decide (0 ≤ j.toInt) && decide (j.toInt < ps.length) && at? j.toInt.toNat)) := by
    intro sj hj
    obtain ⟨j, rfl⟩ := SVal.has_int hj
    have hb := den_bnd (I := I) (w := w') (.num j) .int
    have hw' := World.le_trans hw (w'.le_bind (.num j))
    refine den_andS (den_inRange (hr.1.mono hw') hb) fun hin => ?_
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hin
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hin.1
    have hin := hin.2
    simp only [SVal.toInt] at hin
    have hi := List.getElem?_eq_getElem (l := ps) (i := i) (by omega)
    obtain ⟨a, b, he, ha, hv, hpv, hrel⟩ := item hw' hi hb
    have hkey : Rel I k (w'.bind (.num i)) a (withPair (fun key _ => key) (at_ (w'.d + 1) (.bnd w'.d .int))) := by
      rw [he] at hrel hpv
      exact rel_withPair ha hpv hrel fun _ _ h _ => h
    refine den_eq (hd.mono (w'.le_bind _)) (hkey.toExp hk ha) ?_
    simp only [at?, SVal.toInt, Int.toNat_natCast, hi, q, he, rowOf]
    exact decide_eq_true_iff.trans eq_comm
  have hl := lists_indexes (I := I) ps.length at?
  have onEx := fun (b : Bool) hb => den_ex (pool := poolOf (.list (.pair k v))) (b := b) holds hb
  rcases last_index q ps with ⟨hn, hnone⟩ | ⟨i, p, hi, hq, hf, hlast⟩
  · rw [hn]
    refine onEx false ?_
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨sj, hj, h⟩
    rw [Bool.and_eq_true] at h
    have h := h.2
    simp only [at?] at h
    split at h
    · rename_i p hp; rw [hnone _ p hp] at h; simp at h
    · simp at h
  · rw [hf]
    have hlt := (List.getElem?_eq_some_iff.1 hi).1
    have hq' : at? i = true := by simp only [at?, hi]; exact hq
    have hmem : SVal.num (i : Int) ∈ ((List.range ps.length).filter at?).map
        fun i : Nat => SVal.num (i : Int) :=
      List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_range.2 hlt, hq'⟩, rfl⟩
    refine ⟨onEx true ?_, ?_⟩
    · simp only [true_iff]
      exact ⟨.num i, (hl.mem _).2 hmem⟩
    · have hm := den_least (pool := poolOf (.list (.pair k v))) (m := 0 - i)
        (f := fun sj => 0 - sj.toInt) hl holds
        (key := .app .sub [.int 0, .bnd w'.d .int]) (fun sj hj => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.1 hj
          exact den_sub (den_int 0) (den_bnd _ _))
        ⟨_, hmem, rfl⟩ (fun sj hj => by
          obtain ⟨j, hj', rfl⟩ := List.mem_map.1 hj
          obtain ⟨_, hqj⟩ := List.mem_filter.1 hj'
          simp only [at?] at hqj
          split at hqj
          · rename_i p' hp'
            have := hlast j p' hp' hqj
            simp only [SVal.toInt]; omega
          · simp at hqj)
      have hneg := den_sub (den_int 0) hm
      rw [show (0 : Int) - (0 - i) = i by omega] at hneg
      obtain ⟨a, b, he, ha, hv, hpv, hrel⟩ := item hw hi hneg
      rw [he] at hrel hpv ⊢
      exact rel_withPair hv hpv hrel fun _ _ _ h => h

/-! ## The built-ins -/

/-- The atoms a whole number stands for. -/
def Num (a : Atom) : Prop := a = .int ∨ a = .instant ∨ a = .duration ∨ a = .date ∨ a = .fresh

theorem Rel.num {a : Atom} {u : Val} {s : Shape (.atom a)} (ha : Num a) (hu : Val.Has (.atom a) u)
    (h : Rel I (.atom a) w u s) : Den I w s.toExp (.num u.toInt) := by
  have := h.toExp (simple_atom a) hu
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> cases u <;>
    (simp only [toSVal] at this; exact this)

theorem Rel.tf {u : Val} {s : Shape .bool} (hu : Val.Has .bool u) (h : Rel I .bool w u s) :
    Den I w s.toExp (.tf u.toBool) := by
  have := h.toExp (simple_atom .bool) hu
  cases u <;> first | (simp only [toSVal] at this; exact this) | simp [Val.Has] at hu

theorem Rel.txt {u : Val} {s : Shape .str} (hu : Val.Has .str u) (h : Rel I .str w u s) :
    Den I w s.toExp (.txt u.toStr) := by
  have := h.toExp (simple_atom .str) hu
  cases u <;> first | (simp only [toSVal] at this; exact this) | simp [Val.Has] at hu

theorem rel_num {a : Atom} {e : Exp} {n : Int} (ha : Num a) (h : Den I w e (.num n)) :
    Rel I (.atom a) w (.n n) (atomS e) :=
  rel_opaque.2 (by rcases ha with rfl | rfl | rfl | rfl | rfl <;> simpa only [toSVal] using h)

theorem rel_tf {e : Exp} {x : Bool} (h : Den I w e (.tf x)) : Rel I .bool w (.b x) (atomS e) :=
  rel_opaque.2 (by simpa only [toSVal] using h)

theorem rel_txt {e : Exp} {x : Gleam.Str} (h : Den I w e (.txt x)) : Rel I .str w (.s x) (atomS e) :=
  rel_opaque.2 (by simpa only [toSVal] using h)

private theorem den_guarded {a b q r : Exp} {x y m n : Int} (ha : Den I w a (.num x))
    (hb : Den I w b (.num y)) (hq : Den I w q (.num m)) (hr : Den I w r (.num n)) :
    Den I w (.ite (Exp.eq b (.int 0)) (.int 0) (.ite (Exp.le (.int 0) a) q (.app .sub [.int 0, r])))
      (.num (if y = 0 then 0 else if 0 ≤ x then m else 0 - n)) := fun ρ hρ => by
  rw [Exp.ite, evalE_app3, den_eq (r := decide (y = 0)) hb (den_int 0) (by simp) ρ hρ, Exp.ite,
    evalE_app3, den_le (den_int 0) ha ρ hρ, hq ρ hρ, den_sub (den_int 0) hr ρ hρ, evalE_int]
  by_cases h₁ : y = 0 <;> by_cases h₂ : 0 ≤ x <;> simp [sop, SVal.toBool, h₁, h₂]

theorem den_divS {a b : Exp} {x y : Int} (ha : Den I w a (.num x)) (hb : Den I w b (.num y)) :
    Den I w (divS a b) (.num (Gleam.div x y)) := by
  rw [Gleam.div_eq]
  exact den_guarded ha hb (den_app2 (o := .div) ha hb)
    (den_app2 (o := .div) (den_sub (den_int 0) ha) hb)

theorem den_modS {a b : Exp} {x y : Int} (ha : Den I w a (.num x)) (hb : Den I w b (.num y)) :
    Den I w (modS a b) (.num (Gleam.mod x y)) := by
  rw [Gleam.mod_eq]
  exact den_guarded ha hb (den_app2 (o := .mod) ha hb)
    (den_app2 (o := .mod) (den_sub (den_int 0) ha) hb)

theorem foldl_sum (xs : List Int) : ∀ i, xs.foldl (· + ·) i = i + xs.sum := by
  induction xs with
  | nil => intro i; simp
  | cons x xs ih => intro i; simp only [List.foldl_cons, List.sum_cons, ih]; omega

private theorem lst_of {xs : Val} {s : Shape (.list a)} (hx : Val.Has (.list a) xs)
    (h : Rel I (.list a) w xs s) : (∀ u, u ∈ xs.elems → Val.Has a u) ∧
      RelList I (Rel I a) w xs.elems s := by
  obtain ⟨_, rfl, h⟩ := h
  exact ⟨has_list hx, h⟩

private theorem bag_of {xs : Val} {s : Shape (.bag a)} (hx : Val.Has (.bag a) xs)
    (h : Rel I (.bag a) w xs s) : ∃ ps, s = .bag ps ∧ (∀ u, u ∈ xs.items → Val.Has a u) ∧
      RelParts I (Rel I a) w xs.items ps := by
  obtain ⟨_, rfl, h⟩ := h
  cases s with
  | «opaque» hs _ => exact absurd hs (simple_bag a)
  | bag ps => exact ⟨ps, rfl, has_bag hx, h⟩

private theorem table_of {x : Val} {s : Shape (.table k v)} (hx : Val.Has (.table k v) x)
    (h : Rel I (.table k v) w x s) : ∃ has at_, s = .table has at_ ∧ Rows k v x.rows ∧
      RelTable I (Rel I v) k w x.rows has at_ := by
  obtain ⟨_, rfl, h⟩ := h
  cases s with
  | «opaque» hs _ => exact absurd hs (simple_table k v)
  | table has at_ => exact ⟨has, at_, rfl, rows_iff.1 hx, h⟩

section Funs

variable {t : Ty} {f : Funs Unit Run [⟨[a], t⟩]} {g : Funs Nat Shape [⟨[a], t⟩]} {xs : List Val}

private theorem gives (hx : ∀ u, u ∈ xs → Val.Has a u) (h : FunsRel I w f g) :
    Gives w (Rel I a) (Rel I t) xs (fun n z => g.1 n (z, PUnit.unit))
      (fun u => f.1 () (u, PUnit.unit)) :=
  fun w' _ _ hw hu hr => h.1 w' _ _ hw ⟨hx _ hu, trivial⟩ ⟨hr, trivial⟩

end Funs

private theorem says_tf {f : Funs Unit Run [⟨[a], .bool⟩]} {g : Funs Nat Shape [⟨[a], .bool⟩]}
    {xs : List Val} (hx : ∀ u, u ∈ xs → Val.Has a u) (hf : FunsHas f) (h : FunsRel I w f g) :
    Says I w (Rel I a) xs (fun n z => (g.1 n (z, PUnit.unit)).toExp)
      (fun u => .tf (f.1 () (u, PUnit.unit)).toBool) :=
  fun w' u s hw hu hr => (gives hx h w' u s hw hu hr).tf (hf.1 _ ⟨hx _ hu, trivial⟩)

private theorem says_num {f : Funs Unit Run [⟨[a], .int⟩]} {g : Funs Nat Shape [⟨[a], .int⟩]}
    {xs : List Val} (hx : ∀ u, u ∈ xs → Val.Has a u) (hf : FunsHas f) (h : FunsRel I w f g) :
    Says I w (Rel I a) xs (fun n z => (g.1 n (z, PUnit.unit)).toExp)
      (fun u => .num (f.1 () (u, PUnit.unit)).toInt) :=
  fun w' u s hw hu hr => (gives hx h w' u s hw hu hr).num (.inl rfl) (hf.1 _ ⟨hx _ hu, trivial⟩)

private theorem says_same {x : Val} {s : Shape a} {xs : List Val}
    (hx : ∀ u, u ∈ xs → Val.Has a u) (hv : Val.Has a x) (h : Rel I a w x s) :
    Says I w (Rel I a) xs (fun n z => sameExp n s z) (fun u => .tf (Val.eqvAt a x u)) :=
  fun _ _ _ hw hu hr => Rel.same hv (hx _ hu) (h.mono hw) hr

private theorem gives_row {t : Ty} (hk : k.simple = true) {f : Funs Unit Run [⟨[k, v], t⟩]}
    {g : Funs Nat Shape [⟨[k, v], t⟩]} {rows : List (Val × Val)} {at_ : Nat → Exp → Shape v}
    (hr : Rows k v rows) (h : FunsRel I w f g) :
    ∀ w' x e, w ≤ w' → e ∈ rows → Den I w' x (toSVal k e.1) → Rel I v w' e.2 (at_ w'.d x) →
      Rel I t w' (f.1 () (e.1, e.2, PUnit.unit))
        (g.1 w'.d (.opaque hk x, at_ w'.d x, PUnit.unit)) :=
  fun w' _ e hw he hd hv => h.1 w' _ _ hw ⟨hr.key e he, hr.value e he, trivial⟩
    ⟨rel_opaque.2 hd, hv, trivial⟩

private theorem says_row (hk : k.simple = true) {f : Funs Unit Run [⟨[k, v], .bool⟩]}
    {g : Funs Nat Shape [⟨[k, v], .bool⟩]} {rows : List (Val × Val)} {at_ : Nat → Exp → Shape v}
    (hr : Rows k v rows) (hf : FunsHas f) (h : FunsRel I w f g) :
    SaysRow I w (Rel I v) k rows at_
      (g.1 (w.d + 1) (.opaque hk (.bnd w.d (srtOf k)), at_ (w.d + 1) (.bnd w.d (srtOf k)),
        PUnit.unit)).toExp
      (fun e => (f.1 () (e.1, e.2, PUnit.unit)).toBool) :=
  fun e he hv => (gives_row hk hr h _ _ e (w.le_bind _) he (den_bnd _ _) hv).tf
    (hf.1 _ ⟨hr.key e he, hr.value e he, trivial⟩)

/-- **Every built-in asked stands for the built-in run.** -/
theorem bi_rel : ∀ {ins : List Ty} {fns : List Arg} {out : Ty}
    (b : Bi ins fns out) {e : Env Run ins} {s : Env Shape ins} {f : Funs Unit Run fns}
    {g : Funs Nat Shape fns}, EnvHas e → EnvRel I w e s → FunsHas f → FunsRel I w f g →
    Rel I out w (Run.bi b e f) (biS b w.d s g) := by
  intro ins fns out b e s f g he hr hf hg
  have hv := bi_has b he hf
  have int : Num .int := .inl rfl
  have inst : Num .instant := .inr (.inl rfl)
  have dur : Num .duration := .inr (.inr (.inl rfl))
  have date : Num .date := .inr (.inr (.inr (.inl rfl)))
  have fresh : Num .fresh := .inr (.inr (.inr (.inr rfl)))
  cases b
  case add | instantAdd | durationAdd | dateAddDays =>
    exact rel_num (by simp [Num]) (den_add (hr.1.num (by simp [Num]) he.1)
      (hr.2.1.num (by simp [Num]) he.2.1))
  case sub =>
    exact rel_num int (den_sub (hr.1.num int he.1) (hr.2.1.num int he.2.1))
  case instantDiff =>
    exact rel_num dur (den_sub (hr.2.1.num inst he.2.1) (hr.1.num inst he.1))
  case dateDaysBetween =>
    exact rel_num int (den_sub (hr.2.1.num date he.2.1) (hr.1.num date he.1))
  case mul =>
    exact rel_num int (den_app2 (o := .mul) (hr.1.num int he.1) (hr.2.1.num int he.2.1))
  case div =>
    exact rel_num int (den_divS (hr.1.num int he.1) (hr.2.1.num int he.2.1))
  case mod =>
    exact rel_num int (den_modS (hr.1.num int he.1) (hr.2.1.num int he.2.1))
  case lt => exact rel_tf (den_lt (hr.1.num int he.1) (hr.2.1.num int he.2.1))
  case le => exact rel_tf (den_le (hr.1.num int he.1) (hr.2.1.num int he.2.1))
  case instantIsBefore => exact rel_tf (den_lt (hr.1.num inst he.1) (hr.2.1.num inst he.2.1))
  case instantIsAfter => exact rel_tf (den_lt (hr.2.1.num inst he.2.1) (hr.1.num inst he.1))
  case not => exact rel_tf (den_negS (hr.1.tf he.1))
  case eq t => exact rel_tf (Rel.same he.1 he.2.1 hr.1 hr.2.1)
  case strLength => exact rel_num int (den_app1 (o := .strLen) (hr.1.txt he.1))
  case strAppend =>
    exact rel_txt (den_app2 (o := .strApp) (hr.1.txt he.1) (hr.2.1.txt he.2.1))
  case newId l =>
    refine rel_opaque.2 ?_
    have := den_app2 (o := .mk idAlts 0) (hr.1.num fresh he.1) (den_txt l)
    simp only [Run.bi, toSVal]; exact this
  case durationMilliseconds => exact rel_num dur (hr.1.num int he.1)
  case dateFromEpochDay => exact rel_num date (hr.1.num int he.1)
  case durationSeconds | durationMinutes | durationHours | durationDays =>
    exact rel_num dur (den_app2 (o := .mul) (hr.1.num int he.1) (den_int _))
  case listNil a => exact ⟨[], rfl, relList_list ▸ trivial⟩
  case listCons a =>
    obtain ⟨hx, h⟩ := lst_of he.2.1 hr.2.1
    exact rel_cons (fun u hu => (List.mem_cons.1 hu).elim (fun h => h ▸ he.1) (hx u)) hr.1 h
  case listLength a =>
    obtain ⟨hx, h⟩ := lst_of he.1 hr.1
    refine RelList.on (P := Rel I .int w (.n e.1.elems.length)) (Rel.merge hv)
      (fun is hi => ?_) (fun _ _ hs => rel_num int hs.1) h
    rw [← hi.len]; exact rel_num int (den_int _)
  case listContains a =>
    obtain ⟨hx, h⟩ := lst_of he.1 hr.1
    exact rel_onParts hv h fun ps hp => rel_tf (den_anyBy hp (says_same hx he.2.1 hr.2.1))
  case listAny a =>
    obtain ⟨hx, h⟩ := lst_of he.1 hr.1
    exact rel_onParts hv h fun ps hp => rel_tf (den_anyBy hp (says_tf hx hf hg))
  case listAll a =>
    obtain ⟨hx, h⟩ := lst_of he.1 hr.1
    exact rel_onParts hv h fun ps hp => rel_tf (den_allBy hp (says_tf hx hf hg))
  case listMap a b =>
    obtain ⟨hx, h⟩ := lst_of he.1 hr.1
    exact rel_map (fun u hu => hf.1 _ ⟨hx u hu, trivial⟩) h (gives hx hg)
  case listSum a =>
    obtain ⟨hx, h⟩ := lst_of he.1 hr.1
    refine rel_onParts hv h fun ps hp => rel_num int ?_
    rw [foldl_sum, Int.zero_add]
    exact den_sumBy hp (says_num hx hf hg)
  case tableNew k v hk => exact rel_table relTable_empty
  case tableFromList k v hk =>
    obtain ⟨hx, h⟩ := lst_of he.1 hr.1
    have hfl := fromList_eq (k := k) (v := v) (rows := []) hx
    have h0 : Rows k v [] := .nil hk
    simp only [Run.bi] at hv ⊢
    rw [show List.foldl (Table.insertPair (Val.eqvAt k)) [] (Val.elems e.1) = _ from hfl] at hv ⊢
    exact RelList.on (P := Rel I (.table k v) w _) (Rel.merge hv)
      (fun is hi => rel_insertAll hk hx h0 hi (rel_table relTable_empty))
      (fun _ _ hs => rel_lastPairs hk hx hs) h
  case tableInsert k v hk =>
    obtain ⟨x, y, z, _⟩ := s
    obtain ⟨has, at_, rfl, hrow, h⟩ := table_of he.1 hr.1
    exact rel_table (rel_insertS hrow he.2.1 he.2.2.1 (hr.2.1.toExp hk he.2.1) hr.2.2.1 h)
  case tableDelete k v hk =>
    obtain ⟨x, y, _⟩ := s
    obtain ⟨has, at_, rfl, hrow, h⟩ := table_of he.1 hr.1
    exact rel_table (rel_deleteS hrow he.2.1 (hr.2.1.toExp hk he.2.1) h)
  case tableGet k v hk =>
    obtain ⟨x, y, _⟩ := s
    obtain ⟨has, at_, rfl, hrow, h⟩ := table_of he.1 hr.1
    have hrr := (relTable_iff hrow).1 h w _ _ w.le_refl (hr.2.1.toExp hk he.2.1)
    simp only [Run.bi, table_get hk he.2.1 hrow] at hv ⊢
    cases hf : rowAt k (Val.rows e.1) (toSVal k e.2.1) with
    | some r =>
      rw [hf] at hrr hv
      exact Rel.merge hv hrr.1 (fun _ => rel_ok hrr.2) nofun
    | none =>
      rw [hf] at hrr hv
      exact Rel.merge hv hrr nofun fun _ => rel_err (rel_con _ rfl)
  case tableMerge k v hk =>
    obtain ⟨x, y, _⟩ := s
    obtain ⟨has, at_, rfl, hrow, h⟩ := table_of he.1 hr.1
    obtain ⟨has', at_', rfl, hrow', h'⟩ := table_of he.2.1 hr.2.1
    exact rel_table (rel_mergeS hrow hrow' h h')
  case tableSize k v hk =>
    obtain ⟨x, _⟩ := s
    obtain ⟨has, at_, rfl, hrow, h⟩ := table_of he.1 hr.1
    exact rel_num int (den_tableSize hk hrow h)
  case tableKeys k v hk =>
    obtain ⟨x, _⟩ := s
    obtain ⟨has, at_, rfl, hrow, h⟩ := table_of he.1 hr.1
    exact rel_bag (relParts_table hk hrow h fun _ _ _ _ _ hx _ => rel_opaque.2 hx)
  case tableValues k v hk =>
    obtain ⟨x, _⟩ := s
    obtain ⟨has, at_, rfl, hrow, h⟩ := table_of he.1 hr.1
    exact rel_bag (relParts_table hk hrow h fun _ _ _ _ _ _ hx => hx)
  case tableFilter k v hk =>
    obtain ⟨x, _⟩ := s
    obtain ⟨has, at_, rfl, hrow, h⟩ := table_of he.1 hr.1
    exact rel_table (rel_filterS hrow h fun w' x e hw hm hx hv =>
      (gives_row hk hrow hg w' x e hw hm hx hv).tf
        (hf.1 _ ⟨hrow.key e hm, hrow.value e hm, trivial⟩))
  case tableMapValues k v u hk =>
    obtain ⟨x, _⟩ := s
    obtain ⟨has, at_, rfl, hrow, h⟩ := table_of he.1 hr.1
    exact rel_table (rel_mapValuesS h (gives_row hk hrow hg))
  case tableCount k v hk =>
    obtain ⟨x, _⟩ := s
    obtain ⟨has, at_, rfl, hrow, h⟩ := table_of he.1 hr.1
    exact rel_num int (den_tableCount hk hrow h (says_row hk hrow hf hg))
  case tableAny k v hk =>
    obtain ⟨x, _⟩ := s
    obtain ⟨has, at_, rfl, hrow, h⟩ := table_of he.1 hr.1
    exact rel_tf (den_tableAny hk hrow h (says_row hk hrow hf hg))
  case tableAll k v hk =>
    obtain ⟨x, _⟩ := s
    obtain ⟨has, at_, rfl, hrow, h⟩ := table_of he.1 hr.1
    exact rel_tf (den_tableAll hk hrow h (says_row hk hrow hf hg))
  case bagFromList a =>
    obtain ⟨hx, h⟩ := lst_of he.1 hr.1
    exact rel_onParts hv h fun ps hp => rel_bag hp
  case bagInsert a =>
    obtain ⟨x, y, _⟩ := s
    obtain ⟨ps, rfl, hx, h⟩ := bag_of he.1 hr.1
    exact rel_bag (⟨[e.2.1], _, .refl _, .inl ⟨_, rfl, den_bool _, hr.2.1⟩, h⟩)
  case bagAppend a =>
    obtain ⟨x, y, _⟩ := s
    obtain ⟨ps, rfl, hx, h⟩ := bag_of he.1 hr.1
    obtain ⟨qs, rfl, hy, h'⟩ := bag_of he.2.1 hr.2.1
    exact rel_bag (RelParts.app h h')
  case bagSize a =>
    obtain ⟨x, _⟩ := s
    obtain ⟨ps, rfl, hx, h⟩ := bag_of he.1 hr.1
    exact rel_num int (den_size h)
  case bagContains a =>
    obtain ⟨x, y, _⟩ := s
    obtain ⟨ps, rfl, hx, h⟩ := bag_of he.1 hr.1
    exact rel_tf (den_anyBy h (says_same hx he.2.1 hr.2.1))
  case bagFilter a =>
    obtain ⟨x, _⟩ := s
    obtain ⟨ps, rfl, hx, h⟩ := bag_of he.1 hr.1
    exact rel_bag (relParts_filterBy h (says_tf hx hf hg))
  case bagMap a b =>
    obtain ⟨x, _⟩ := s
    obtain ⟨ps, rfl, hx, h⟩ := bag_of he.1 hr.1
    exact rel_bag (relParts_mapBy h (gives hx hg))
  case bagCount a =>
    obtain ⟨x, _⟩ := s
    obtain ⟨ps, rfl, hx, h⟩ := bag_of he.1 hr.1
    exact rel_num int (den_countBy h (says_tf hx hf hg))
  case bagSum a =>
    obtain ⟨x, _⟩ := s
    obtain ⟨ps, rfl, hx, h⟩ := bag_of he.1 hr.1
    refine rel_num int ?_
    rw [foldl_sum, Int.zero_add]
    exact den_sumBy h (says_num hx hf hg)
  case bagAny a =>
    obtain ⟨x, _⟩ := s
    obtain ⟨ps, rfl, hx, h⟩ := bag_of he.1 hr.1
    exact rel_tf (den_anyBy h (says_tf hx hf hg))
  case bagAll a =>
    obtain ⟨x, _⟩ := s
    obtain ⟨ps, rfl, hx, h⟩ := bag_of he.1 hr.1
    exact rel_tf (den_allBy h (says_tf hx hf hg))
  case bagMinBy a =>
    obtain ⟨x, _⟩ := s
    obtain ⟨ps, rfl, hx, h⟩ := bag_of he.1 hr.1
    exact rel_pickS hx h (says_num hx hf hg)
  case bagMaxBy a =>
    obtain ⟨x, _⟩ := s
    obtain ⟨ps, rfl, hx, h⟩ := bag_of he.1 hr.1
    simp only [Run.bi]
    rw [pickBy_neg]
    exact rel_pickS hx h fun w' u s hw hu hr =>
      den_sub (den_int 0) (says_num hx hf hg w' u s hw hu hr)

end Tazuna.Ask
