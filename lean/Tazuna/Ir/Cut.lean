import Tazuna.Ir.Retable
import Tazuna.Ir.TypeTextLe

/-! The part of a program that some of its definitions reach, with the types it names, as a program of its own. -/

namespace Tazuna.Ir

section
variable {T : Signatures}

/-- A definition with its place and its signature. -/
abbrev Entry (T : Signatures) : Type := (k : Nat) × (s : Signature) × s.Def T k

def Entry.def : (x : Entry T) → {k : Nat} → {s : Signature} → x.1 = k → x.2.1 = s → s.Def T k
  | ⟨_, _, d⟩, _, _, rfl, rfl => d

theorem Entry.def_of {P : {k : Nat} → {s : Signature} → s.Def T k → Prop} : (x : Entry T) → P x.2.2 → {k : Nat} → {s : Signature} →
    (h1 : x.1 = k) → (h2 : x.2.1 = s) → P (x.def h1 h2)
  | ⟨_, _, _⟩, h, _, _, rfl, rfl => h

/-- The code of one entry for each signature, each made once. -/
def Code.ofEntries (n : Nat) (f : Fin n → Entry T)
    (h : ∀ (k : Nat) (s : Signature), T.signatures[k]? = some s → ∃ hk : k < n, (f ⟨k, hk⟩).1 = k ∧ (f ⟨k, hk⟩).2.1 = s) : Code T :=
  let xs := Array.ofFn f
  { definition := fun k s hs =>
      have hk : k < xs.size := by simpa [xs] using (h k s hs).1
      have e : xs[k] = f ⟨k, (h k s hs).1⟩ := Array.getElem_ofFn _
      xs[k].def ((congrArg (·.1) e).trans (h k s hs).2.1) ((congrArg (·.2.1) e).trans (h k s hs).2.2) }

theorem Code.ofEntries_of {n : Nat} {f : Fin n → Entry T}
    {h : ∀ (k : Nat) (s : Signature), T.signatures[k]? = some s → ∃ hk : k < n, (f ⟨k, hk⟩).1 = k ∧ (f ⟨k, hk⟩).2.1 = s}
    {P : {k : Nat} → {s : Signature} → s.Def T k → Prop} (hP : ∀ k, P (f k).2.2) {k : Nat} {s : Signature}
    (hs : T.signatures[k]? = some s) : P ((Code.ofEntries n f h).definition k s hs) := by
  refine Entry.def_of (P := P) _ ?_ _ _
  rw [Array.getElem_ofFn]
  exact hP _

end

section
variable {T : Signatures} {U : TypeTable} (hU : U.Le T) {T' : SignatureTable U} {k k' : Nat}
  {pg : (t : Ty) → T.GlobalBelow k t → Prop} {ps : (Γ : List Ty) → (t : Ty) → T.SiteBelow k Γ t → Prop}
  {fg : {t : Ty} → (g : T.GlobalBelow k t) → pg t g → {g' : Signatures.GlobalBelow ⟨U, T'⟩ k' t // g.name = g'.name}}
  {fs : {Γ : List Ty} → {t : Ty} → (s : T.SiteBelow k Γ t) → ps Γ t s → {s' : Signatures.SiteBelow ⟨U, T'⟩ k' Γ t // s.name = s'.name}} {fr : NodeRef → NodeRef}

/-! An expression whose references are renamed to those of the same names, over a table that has its types, is the same code. -/

theorem Clauses.Rel.cons_cast {Γ : List Ty} {t r : Ty} {sh sh' : List Shape} {ne : Bool} {a b : Shape} {cs : Clauses T k Γ t r sh ne}
    (e : a = b) {cs' : Clauses ⟨U, T'⟩ k' Γ t r (a :: sh') true} (h : Clauses.Rel cs cs') :
    Clauses.Rel cs (cast (congrArg (fun a => Clauses ⟨U, T'⟩ k' Γ t r (a :: sh') true) e) cs') := by
  subst e; exact h

mutual
theorem ExprAt.map_rel {Γ : List Ty} {t : Ty} : (e : Expr T k Γ t) → (u : e.Refs pg ps) → (w : (e.map pg ps (fun g h => (fg g h).1) (fun s h => (fs s h).1) fr u).Within U.has) →
    Expr.Rel (T' := ⟨U, T'⟩) (k' := k') e ((e.map pg ps (fun g h => (fg g h).1) (fun s h => (fs s h).1) fr u).retable hU w)
  | .int n, _, _ => by simp only [ExprAt.map, ExprAt.retable]; exact .int n
  | .str s, _, _ => by simp only [ExprAt.map, ExprAt.retable]; exact .str s
  | .bool b, _, _ => by simp only [ExprAt.map, ExprAt.retable]; exact .bool b
  | .var v, _, _ => by simp only [ExprAt.map, ExprAt.retable]; exact .var v
  | .global g, h, _ => by simp only [ExprAt.map, ExprAt.retable]; exact .global (fg g h).2
  | .prim p args ok m, _, _ => by simp only [ExprAt.map, ExprAt.retable]; exact .prim p args ok _ rfl
  | .ctor v es r, h, w => by simp only [ExprAt.map, ExprAt.retable]; exact .ctor rfl _ v (ExprsAt.map_rel es h w.2)
  | .tuple es _, h, w => by simp only [ExprAt.map, ExprAt.retable]; exact .tuple (ExprsAt.map_rel es h w.2)
  | .field l j hj e r, h, w => by simp only [ExprAt.map, ExprAt.retable]; exact .field l j hj _ (ExprAt.map_rel e h w.2)
  | .index e j _, h, w => by simp only [ExprAt.map, ExprAt.retable]; exact .index j (ExprAt.map_rel e h w.2)
  | .lam e, h, w => by simp only [ExprAt.map, ExprAt.retable]; exact .lam (ExprAt.map_rel e h w.2)
  | .not e, h, w => by simp only [ExprAt.map, ExprAt.retable]; exact .not (ExprAt.map_rel e h w.2)
  | .neg e, h, w => by simp only [ExprAt.map, ExprAt.retable]; exact .neg (ExprAt.map_rel e h w.2)
  | .update hfs e p r, h, w => by
    simp only [ExprAt.map, ExprAt.retable]; exact .update hfs _ (ExprAt.map_rel e h.1 w.2.1) (PatchAt.map_rel p h.2 w.2.2)
  | .call g args, h, w => by simp only [ExprAt.map, ExprAt.retable]; exact .call (ExprAt.map_rel g h.1 w.2.1) (ExprsAt.map_rel args h.2 w.2.2)
  | .let_ e b, h, w => by simp only [ExprAt.map, ExprAt.retable]; exact .let_ (ExprAt.map_rel e h.1 w.2.1) (ExprAt.map_rel b h.2 w.2.2)
  | .bin op e b _, h, w => by
    simp only [ExprAt.map, ExprAt.retable]; exact .bin (op.retable_rel hU _) (ExprAt.map_rel e h.1 w.2.1) (ExprAt.map_rel b h.2 w.2.2)
  | .case e cs _ _, h, w => by
    simp only [ExprAt.map, ExprAt.retable]; exact .case (ExprAt.map_rel e h.1 w.2.1) (ClausesAt.map_rel cs h.2 w.2.1.1 w.2.2)
  | .list items _, h, w => by simp only [ExprAt.map, ExprAt.retable]; exact .list (ItemsAt.map_rel items h w.2)
  | .close s env ht, h, w => by simp only [ExprAt.map, ExprAt.retable]; exact .close ht _ (fs s h.1).2 (ExprsAt.map_rel env h.2 w.2)
  | .closeRequest s env hps hr, h, w => by simp only [ExprAt.map, ExprAt.retable]; exact .closeRequest hps _ hr _ (fs s h.1).2 (ExprsAt.map_rel env h.2 w.2)
theorem ExprsAt.map_rel {Γ ts : List Ty} : (es : Exprs T k Γ ts) → (u : es.Refs pg ps) → (w : (es.map pg ps (fun g h => (fg g h).1) (fun s h => (fs s h).1) fr u).All (·.within U.has = true)) →
    Exprs.Rel (T' := ⟨U, T'⟩) (k' := k') es ((es.map pg ps (fun g h => (fg g h).1) (fun s h => (fs s h).1) fr u).retable hU w)
  | .nil, _, _ => by simp only [ExprsAt.map, ExprsAt.retable]; exact .nil
  | .cons e es, h, w => by simp only [ExprsAt.map, ExprsAt.retable]; exact .cons (ExprAt.map_rel e h.1 w.1) (ExprsAt.map_rel es h.2 w.2)
theorem ItemsAt.map_rel {Γ : List Ty} {t : Ty} : (es : Items T k Γ t) → (u : es.Refs pg ps) → (w : (es.map pg ps (fun g h => (fg g h).1) (fun s h => (fs s h).1) fr u).All (·.within U.has = true)) →
    Items.Rel (T' := ⟨U, T'⟩) (k' := k') es ((es.map pg ps (fun g h => (fg g h).1) (fun s h => (fs s h).1) fr u).retable hU w)
  | .nil, _, _ => by simp only [ItemsAt.map, ItemsAt.retable]; exact .nil
  | .cons e es, h, w => by simp only [ItemsAt.map, ItemsAt.retable]; exact .cons (ExprAt.map_rel e h.1 w.1) (ItemsAt.map_rel es h.2 w.2)
theorem PatchAt.map_rel {Γ ts : List Ty} : (p : Patch T k Γ ts) → (u : p.Refs pg ps) → (w : (p.map pg ps (fun g h => (fg g h).1) (fun s h => (fs s h).1) fr u).All (·.within U.has = true)) →
    Patch.Rel (T' := ⟨U, T'⟩) (k' := k') p ((p.map pg ps (fun g h => (fg g h).1) (fun s h => (fs s h).1) fr u).retable hU w)
  | .nil, _, _ => by simp only [PatchAt.map, PatchAt.retable]; exact .nil
  | .keep rest, h, w => by simp only [PatchAt.map, PatchAt.retable]; exact .keep (PatchAt.map_rel rest h w)
  | .set e rest, h, w => by simp only [PatchAt.map, PatchAt.retable]; exact .set (ExprAt.map_rel e h.1 w.1) (PatchAt.map_rel rest h.2 w.2)
theorem ClausesAt.map_rel {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : Clauses T k Γ t r sh ne) →
    (u : cs.Refs pg ps) → (ht : t.within U.has = true) → (w : (cs.map pg ps (fun g h => (fg g h).1) (fun s h => (fs s h).1) fr u).All (·.within U.has = true)) →
    Clauses.Rel (T' := ⟨U, T'⟩) (k' := k') cs ((cs.map pg ps (fun g h => (fg g h).1) (fun s h => (fs s h).1) fr u).retable hU ht w)
  | .nil, _, _, _ => by simp only [ClausesAt.map, ClausesAt.retable]; exact .nil
  | .cons p body rest, h, ht, w => by
    simp only [ClausesAt.map, ClausesAt.retable]
    exact .cons_cast (Pat.shape_retable hU p ht) (.cons (p.retable_rel hU ht) (ExprAt.map_rel body h.1 w.1) (ClausesAt.map_rel rest h.2 ht w.2))
  | .guarded p g body rest, h, ht, w => by
    simp only [ClausesAt.map, ClausesAt.retable]
    exact .guarded (p.retable_rel hU ht) (ExprAt.map_rel g h.1 w.1) (ExprAt.map_rel body h.2.1 w.2.1) (ClausesAt.map_rel rest h.2.2 ht w.2.2)
end

end

section
variable {T : Signatures}

/-- The places an expression names. -/
def ExprAt.places {k : Nat} {Γ : List Ty} {t : Ty} (e : Expr T k Γ t) : List (Fin k) :=
  e.globals.map (fun g => ⟨g.2.found.place, g.2.found.place_lt⟩) ++ e.sites.map fun s => ⟨s.site.found.place, s.site.found.place_lt⟩

/-- The type arguments a definition's name writes. -/
def Signature.nameArgs : Signature → List Ty
  | .global n _ => n.args
  | .site n _ _ => n.global.args

/-- The types a definition names. -/
def Code.tysAt (D : Code T) (k : Nat) (hk : k < T.size) : List Ty := T.signatures[k].captured ++ (D.body k hk).tys

/-- Which definitions to keep, with each one all that it names, and a table that has their types. -/
structure Marks (D : Code T) where
  has : Vector Bool T.size
  closed : ∀ (k : Nat) (hk : k < T.size), has[k] = true → ∀ j ∈ (D.body k hk).places, has[j] = true
  types : TypeTable
  le : types.Le T
  canonical : types.ofDeclarations = types
  within : ∀ (k : Nat) (hk : k < T.size), has[k] = true → ∀ t ∈ D.tysAt k hk, t.within types.has = true
  named : ∀ (k : Nat) (hk : k < T.size), has[k] = true → ∀ n ∈ Ty.declareds T.signatures[k].nameArgs, T.has n = true → types.has n = true

def markAll {n : Nat} (m : Vector Bool n) (js : List (Fin n)) : Vector Bool n := js.foldl (fun m (j : Fin n) => m.set j true) m

theorem markAll_get {n : Nat} : (js : List (Fin n)) → (m : Vector Bool n) → (k : Fin n) →
    ((markAll m js)[k] = true ↔ m[k] = true ∨ k ∈ js)
  | [], m, k => by simp [markAll]
  | j :: js, m, k => by
    refine (markAll_get js (m.set j true) k).trans ?_
    rw [List.mem_cons, ← or_assoc]
    refine or_congr ?_ .rfl
    by_cases e : j = k
    · subst e; simp
    · have : (m.set j true)[k] = m[k] := Vector.getElem_set_ne _ _ fun h => e (Fin.ext h)
      rw [this]
      exact ⟨.inl, fun h => h.resolve_right fun h => e h.symm⟩

/-- The marks with all that the marked definitions before `n` name, latest first: a definition names only earlier ones. -/
def Code.closeBelow (D : Code T) : (n : Nat) → n ≤ T.size → Vector Bool T.size → Vector Bool T.size
  | 0, _, m => m
  | n + 1, h, m => D.closeBelow n (Nat.le_of_succ_le h)
      (if m[n] then markAll m ((D.body n h).places.map fun (j : Fin n) => ⟨j, Nat.lt_trans j.2 h⟩) else m)

theorem Code.closeBelow_keeps (D : Code T) : (n : Nat) → (h : n ≤ T.size) → (m : Vector Bool T.size) → (k : Fin T.size) →
    m[k] = true → (D.closeBelow n h m)[k] = true
  | 0, _, _, _, hm => hm
  | n + 1, h, m, k, hm => D.closeBelow_keeps n _ _ k (by split <;> first | exact (markAll_get _ _ _).2 (.inl hm) | exact hm)

theorem Code.closeBelow_closed (D : Code T) : (n : Nat) → (h : n ≤ T.size) → (m : Vector Bool T.size) →
    (∀ (k : Nat) (hk : k < T.size), n ≤ k → m[k] = true → ∀ j ∈ (D.body k hk).places, m[j] = true) →
    ∀ (k : Nat) (hk : k < T.size), (D.closeBelow n h m)[k] = true → ∀ j ∈ (D.body k hk).places, (D.closeBelow n h m)[j] = true
  | 0, _, _, hm => fun k hk => hm k hk (Nat.zero_le _)
  | n + 1, h, m, hm => by
    refine D.closeBelow_closed n _ _ fun k hk hn hmk j hj => ?_
    by_cases hmn : m[n] = true
    · simp only [hmn, ↓reduceIte] at hmk ⊢
      refine (markAll_get _ _ ⟨j, Nat.lt_trans j.2 hk⟩).2 ?_
      by_cases e : k = n
      · subst e; exact .inr (List.mem_map_of_mem hj)
      · refine .inl (hm k hk (by omega) ?_ j hj)
        rcases (markAll_get _ _ ⟨k, hk⟩).1 hmk with h' | h'
        · exact h'
        · obtain ⟨i, -, hi⟩ := List.mem_map.1 h'
          have hik : (i : Nat) = k := congrArg Fin.val hi
          have := i.2; omega
    · simp only [hmn, Bool.false_eq_true, ↓reduceIte] at hmk ⊢
      by_cases e : k = n
      · subst e; exact absurd hmk hmn
      · exact hm k hk (by omega) hmk j hj

theorem Code.Within.tysAt {D : Code T} (hD : D.Within T.has) (k : Nat) (hk : k < T.size) : ∀ t ∈ D.tysAt k hk, t.within T.has = true := by
  refine List.forall_mem_append.2 ⟨?_, ExprAt.all_iff _ |>.1 (D.body_of (Q := fun e => e.Within T.has) hD.1 (fun s => (hD.2 s).2) k hk)⟩
  have := T.captures _ (Array.getElem_mem hk)
  revert this
  generalize T.signatures[k] = s
  intro this
  cases s with
  | global => exact nofun
  | site => exact Ty.within_tuple.1 (Signature.Captures.eq_2 .. ▸ this).within

/-- The definitions at `roots` with all that they name, and the types they and `ts` name. -/
def Code.close (D : Code T) (hD : D.Within T.has) (roots : List (Fin T.size)) (ts : List Ty) : Marks D :=
  let m := D.closeBelow T.size (Nat.le_refl _) (markAll (Vector.replicate T.size false) roots)
  let ks := (List.finRange T.size).filter fun k : Fin T.size => m[k]
  let U := T.keep (Ty.declareds (ks.flatMap (fun k : Fin T.size => D.tysAt k k.2 ++ T.signatures[k].nameArgs) ++ ts))
  { has := m
    closed := D.closeBelow_closed _ _ _ fun _ hk h => absurd hk (Nat.not_lt.2 h)
    types := U.1
    le := U.2.1
    canonical := U.2.2.2
    within := fun k hk h t ht => TypeTable.within_keep (hD.tysAt k hk t ht) (List.mem_append_left _
      (List.mem_flatMap.2 ⟨⟨k, hk⟩, List.mem_filter.2 ⟨List.mem_finRange _, h⟩, List.mem_append_left _ ht⟩))
    named := fun k hk h n hn => U.2.2.1 n (by
      obtain ⟨t, ht, hn⟩ := Ty.of_mem_declareds hn
      exact Ty.mem_declareds (List.mem_append_left _
        (List.mem_flatMap.2 ⟨⟨k, hk⟩, List.mem_filter.2 ⟨List.mem_finRange _, h⟩, List.mem_append_right _ ht⟩)) hn) }

theorem Code.close_has {D : Code T} {hD : D.Within T.has} {roots : List (Fin T.size)} {ts : List Ty} {k : Fin T.size} (h : k ∈ roots) :
    (D.close hD roots ts).has[k] = true :=
  D.closeBelow_keeps _ _ _ k ((markAll_get _ _ k).2 (.inr h))

theorem Code.close_within {D : Code T} {hD : D.Within T.has} {roots : List (Fin T.size)} {ts : List Ty} {t : Ty} (h : t ∈ ts)
    (ht : t.within T.has = true) : t.within (D.close hD roots ts).types.has = true :=
  TypeTable.within_keep ht (List.mem_append_right _ h)

end

section
variable {T : Program} (K : Marks T.code)

namespace Marks

/-- The kept places, in the program's order. -/
def places : List (Fin T.size) := (List.finRange T.size).filter fun k => K.has[k]

theorem mem_places {k : Fin T.size} : k ∈ K.places ↔ K.has[k] = true := by simp [places]

theorem places_sorted : K.places.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _

theorem signature_within {k : Fin T.size} (hk : K.has[k] = true) :
    (∀ t ∈ T.signatures[k].captured, t.within K.types.has = true) ∧ (T.code.body k k.2).Within K.types.has :=
  ⟨fun _ h => K.within k k.2 hk _ (List.mem_append_left _ h), ExprAt.all_iff _ |>.2 fun _ h => K.within k k.2 hk _ (List.mem_append_right _ h)⟩

theorem signatures_sublist : (K.places.map fun k => T.signatures[k]).Sublist T.signatures.toList := by
  have h : (List.finRange T.size).map (fun k => T.signatures[k]) = T.signatures.toList := by
    apply List.ext_getElem <;> simp
  exact h ▸ List.filter_sublist.map _

def table : {D : SignatureTable K.types // D.signatures.toList = K.places.map fun k => T.signatures[k]} :=
  let r := SignatureTable.empty.append (K.places.map fun k => T.signatures[k])
    (by simpa [SignatureTable.empty] using (K.signatures_sublist.map _).nodup T.nodup)
    fun s hs => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs
      have hw := (K.signature_within (K.mem_places.1 hk)).1
      have hc := T.captures _ (Array.getElem_mem k.2)
      revert hw hc
      show (∀ t ∈ T.signatures[k].captured, _) → Signature.Captures _ T.signatures[k] → _
      generalize T.signatures[k] = s
      intro hw hc
      cases s with
      | global => trivial
      | site => exact Captured.le K.le hw hc
  ⟨r.1, by simpa [SignatureTable.empty] using r.2⟩

def signatures : Signatures := ⟨K.types, K.table.1⟩

theorem getElem?_signatures {k : Nat} {s : Signature} :
    K.signatures.signatures[k]? = some s ↔ ∃ h : k < K.places.length, T.signatures[K.places[k]] = s := by
  rw [show K.signatures.signatures = K.table.1.signatures from rfl, ← Array.getElem?_toList, K.table.2, List.getElem?_map,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hj
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, List.getElem?_eq_getElem h, rfl⟩

/-- A kept definition before a kept one is before it in the cut too. -/
theorem at_ {k : Nat} (hk : k < K.places.length) {s : Signature} (h : T.At K.places[k] s)
    (hh : K.has[h.place]'h.lt_size.place_lt = true) : K.signatures.At k s := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem ((K.mem_places (k := ⟨h.place, h.lt_size.place_lt⟩)).2 hh)
  refine ⟨i, ?_, K.getElem?_signatures.2 ⟨hi, ?_⟩⟩
  · rcases Nat.lt_or_ge i k with h' | h'
    · exact h'
    · have hle : K.places[k] ≤ K.places[i] := by
        rcases Nat.eq_or_lt_of_le h' with rfl | h'
        · exact Fin.le_refl _
        · exact Fin.le_of_lt (List.pairwise_iff_getElem.1 K.places_sorted _ _ hk hi h')
      have := h.place_lt
      rw [he] at hle
      exact absurd this (Nat.not_lt.2 hle)
  · have := h.getElem?_place
    simp only [he]
    exact (Array.getElem?_eq_some_iff.1 this).2

theorem atSize {n : Nat} {s : Signature} (h : T.At n s) (hh : K.has[h.place]'h.lt_size.place_lt = true) :
    K.signatures.At K.signatures.size s := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem ((K.mem_places (k := ⟨h.place, h.lt_size.place_lt⟩)).2 hh)
  have hs := K.getElem?_signatures.2 ⟨hi, rfl⟩
  refine ⟨i, (Array.getElem?_eq_some_iff.1 hs).1, hs.trans (congrArg some ?_)⟩
  simp only [he]
  exact (Array.getElem?_eq_some_iff.1 h.getElem?_place).2

/-- An expression names only kept definitions. -/
def Names {k : Nat} (hk : k ≤ T.size) {Γ : List Ty} {t : Ty} (e : Expr T k Γ t) : Prop :=
  e.Refs (fun _ g => K.has[g.found.place]'(Nat.lt_of_lt_of_le g.found.place_lt hk) = true)
    fun _ _ s => K.has[s.found.place]'(Nat.lt_of_lt_of_le s.found.place_lt hk) = true

theorem names (i : Fin K.places.length) : K.Names (Nat.le_of_lt K.places[i].2) (T.code.body K.places[i] K.places[i].2) := by
  have h := K.closed _ K.places[i].2 (K.mem_places.1 (List.getElem_mem i.2))
  refine ExprAt.refs_iff _ |>.2 ⟨fun g hg => ?_, fun s hs => ?_⟩
  · exact h _ (List.mem_append_left _ (List.mem_map_of_mem hg))
  · exact h _ (List.mem_append_right _ (List.mem_map_of_mem hs))

section
variable (i : Fin K.places.length)

/-- The expression over the cut. What is asked of a cut does not hang on where its parts are written, so it holds no places. -/
def cutExpr {Γ : List Ty} {t : Ty} (e : Expr T K.places[i] Γ t) (h : K.Names (Nat.le_of_lt K.places[i].2) e) (w : e.Within K.types.has) :
    Expr K.signatures i Γ t :=
  (e.map _ _ (fun g h => ⟨g.name, K.at_ i.2 g.found h⟩) (fun s h => ⟨s.name, K.at_ i.2 s.found h⟩) (fun _ => default) h).retable K.le (e.all_map h w)

def cutDef : {s : Signature} → (d : s.Def T K.places[i]) → K.Names (Nat.le_of_lt K.places[i].2) d.body → d.body.Within K.types.has →
    s.Def K.signatures i
  | .global .., e, h, w => K.cutExpr i e h w
  | .site .., d, h, w => ⟨default, K.cutExpr i (SiteBodyAt.body d) h w⟩

theorem cutDef_rel : {s : Signature} → (d : s.Def T K.places[i]) → (h : K.Names (Nat.le_of_lt K.places[i].2) d.body) →
    (w : d.body.Within K.types.has) → Expr.Rel (T := T) (T' := K.signatures) d.body (K.cutDef i d h w).body
  | .global .., e, h, _ => ExprAt.map_rel K.le (fg := fun g h => ⟨⟨g.name, K.at_ i.2 g.found h⟩, rfl⟩) (fs := fun s h => ⟨⟨s.name, K.at_ i.2 s.found h⟩, rfl⟩) e h _
  | .site .., d, h, _ => ExprAt.map_rel K.le (fg := fun g h => ⟨⟨g.name, K.at_ i.2 g.found h⟩, rfl⟩) (fs := fun s h => ⟨⟨s.name, K.at_ i.2 s.found h⟩, rfl⟩) (SiteBodyAt.body d) h _

end

theorem bodies_within (i : Fin K.places.length) : (T.code.body K.places[i] K.places[i].2).Within K.types.has :=
  (K.signature_within (K.mem_places.1 (List.getElem_mem i.2))).2

def entry (i : Fin K.places.length) : Entry K.signatures :=
  ⟨i, _, K.cutDef i (T.code.definition K.places[i] _ (Array.getElem?_eq_getElem K.places[i].2)) (K.names i) (K.bodies_within i)⟩

theorem entries_all (k : Nat) (s : Signature) (hs : K.signatures.signatures[k]? = some s) :
    ∃ hk : k < K.places.length, (K.entry ⟨k, hk⟩).1 = k ∧ (K.entry ⟨k, hk⟩).2.1 = s :=
  let ⟨h, e⟩ := K.getElem?_signatures.1 hs
  ⟨h, rfl, e⟩

/-- The kept definitions as a program. -/
def program : Program := ⟨K.signatures, .ofEntries _ K.entry K.entries_all⟩

theorem definition_rel {k : Nat} {s : Signature} (hs : K.program.signatures[k]? = some s) :
    ∃ (j : Nat) (hj : T.signatures[j]? = some s), Expr.Rel (T.code.definition j s hj).body (K.program.code.definition k s hs).body :=
  Code.ofEntries_of (h := K.entries_all) (P := fun {_ s} d => ∃ (j : Nat) (hj : T.signatures[j]? = some s), Expr.Rel (T.code.definition j s hj).body d.body)
    (fun i => ⟨_, _, K.cutDef_rel i _ (K.names i) (K.bodies_within i)⟩) hs

end Marks

end

/-- Definitions of the program with all that they name, and the program they make: kept as a value, as every type over the cut names it. -/
structure Closed (T : Program) extends Marks T.code where
  cut : {p : (S : SignatureTable types) × Code ⟨types, S⟩ // p = ⟨toMarks.table.1, toMarks.program.code⟩}

/-- The definitions at `roots` with all that they name, and the types they and `ts` name. -/
def Program.close (T : Program) (hT : T.code.Within T.has) (roots : List (Fin T.size)) (ts : List Ty) : Closed T := ⟨T.code.close hT roots ts, _, rfl⟩

section
variable {T : Program} (K : Closed T)

namespace Closed

/-- The kept definitions as a program, over the types they name. -/
def program : Program := ⟨⟨K.types, K.cut.1.1⟩, K.cut.1.2⟩

theorem getElem?_signatures {k : Nat} {s : Signature} :
    K.program.signatures[k]? = some s ↔ ∃ h : k < K.places.length, T.signatures[K.places[k]] = s := by
  rcases K with ⟨M, _, rfl⟩
  exact M.getElem?_signatures

theorem atSize {n : Nat} {s : Signature} (h : T.At n s) (hh : K.has[h.place]'h.lt_size.place_lt = true) :
    K.program.At K.program.size s := by
  rcases K with ⟨M, _, rfl⟩
  exact M.atSize h hh

theorem definition_rel {k : Nat} {s : Signature} (hs : K.program.signatures[k]? = some s) :
    ∃ (j : Nat) (hj : T.signatures[j]? = some s), Expr.Rel (T.code.definition j s hj).body (K.program.code.definition k s hs).body := by
  rcases K with ⟨M, _, rfl⟩
  exact M.definition_rel hs

/-- The types of a kept site are kept. -/
theorem site_within {Γ : List Ty} {t : Ty} (s : K.program.Site Γ t) :
    (Ty.tuple Γ).within K.types.has = true ∧ t.within K.types.has = true := by
  obtain ⟨n, hn⟩ := s
  obtain ⟨h, e⟩ := K.getElem?_signatures.1 hn.getElem?_place
  have hw := K.signature_within (K.mem_places.1 (List.getElem_mem h))
  have hb := ExprAt.all_iff _ |>.1 hw.2 _ List.mem_cons_self
  have ha := hw.1
  simp only [Fin.getElem_fin] at ha hb e
  rw [e] at ha hb
  exact ⟨Ty.within_tuple.2 ha, hb⟩

/-- A kept site's name reads the same over the kept types. -/
theorem siteName {Γ : List Ty} {t : Ty} (s : K.program.Site Γ t) : Canonical.siteName K.program s.name = Canonical.siteName T s.name := by
  obtain ⟨n, hn⟩ := s
  obtain ⟨h, e⟩ := K.getElem?_signatures.1 hn.getElem?_place
  have := K.named _ K.places[hn.place].2 (K.mem_places.1 (List.getElem_mem h))
  simp only [Fin.getElem_fin] at this e
  rw [e] at this
  exact TypeTable.siteName_le K.le this

/-- What the cut keeps is the program's. -/
theorem rel : Program.Rel T K.program where
  global g g' h := by
    obtain ⟨j, hj, hr⟩ := K.definition_rel g'.found.getElem?_place
    obtain ⟨n, hn⟩ := g
    cases h
    obtain rfl := hn.place_eq hj
    exact hr
  site s s' h := by
    obtain ⟨j, hj, hr⟩ := K.definition_rel s'.found.getElem?_place
    obtain ⟨n, hn⟩ := s
    cases h
    obtain rfl := hn.place_eq hj
    exact hr

end Closed

end

end Tazuna.Ir
