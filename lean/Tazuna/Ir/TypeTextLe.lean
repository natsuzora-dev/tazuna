import Tazuna.Ir.TypeTextInj
import Tazuna.Ir.TypeCut

/-! A declared type has the same fingerprint in every table that declares it so. -/

namespace Tazuna.Ir

theorem Ty.within_head {N : DeclaredName → Bool} {t : Ty} (h : t.within N = true) :
    (∀ u ∈ t.head.parts, u.within N = true) ∧ ∀ n a, t.head = .decl n a → n.within N = true := by
  cases t with
  | point u => cases u <;> simp [Ty.head, TyHead.parts]
  | adt n ts =>
    obtain ⟨h1, h2⟩ := Ty.within_adt.1 h
    exact ⟨h2, fun _ _ e => by cases e; exact h1⟩
  | fn ps r => simpa [Ty.head, TyHead.parts] using (Ty.within_fn.1 h).symm
  | table k v => simpa [Ty.head, TyHead.parts] using Ty.within_table.1 h
  | int | str | bool | param | span | id => simp [Ty.head, TyHead.parts]
  | list | bag | tuple | dsl => simpa [Ty.head, TyHead.parts] using h

namespace TypeText

section
variable {F G : Fingerprints} {N : DeclaredName → Bool} (hF : ∀ n, N n = true → F n = G n)
include hF

theorem words_congr (t : Ty) (h : t.within N = true) : words F t = words G t := by
  have parts (a : List Ty) (hs : ∀ u ∈ a, sizeOf u < sizeOf t) (hw : ∀ u ∈ a, u.within N = true) : a.flatMap (words F) = a.flatMap (words G) := by
    rw [List.flatMap_def, List.flatMap_def, List.map_congr_left fun u hu => have := hs u hu; words_congr u (hw u hu)]
  obtain ⟨h1, h2⟩ := Ty.within_head h
  have hs := Ty.sizeOf_head t
  rw [words_eq, words_eq]
  cases e : t.head with
  | named n a => rw [e] at h1 hs; simp only [parts a hs h1]
  | tuple a => rw [e] at h1 hs; simp only [parts a hs h1]
  | decl i a =>
    have hi := h2 _ _ e
    rw [e] at h1 hs; simp only [parts a hs h1]
    cases i with
    | prelude => rfl
    | declared n => simp only [nameWords, hF n hi]
  | fn ps r =>
    rw [e] at h1 hs
    have := hs r List.mem_cons_self
    simp only [parts ps (fun u hu => hs u (List.mem_cons_of_mem _ hu)) fun u hu => h1 u (List.mem_cons_of_mem _ hu),
      words_congr r (h1 r List.mem_cons_self)]
  | param => rfl
termination_by sizeOf t

theorem wordsAll_congr {ts : List Ty} (h : ∀ t ∈ ts, t.within N = true) : wordsAll F ts = wordsAll G ts := by
  rw [wordsAll, wordsAll, List.flatMap_def, List.flatMap_def, List.map_congr_left fun t ht => words_congr hF t (h t ht)]

theorem fingerprint_congr {d : Declaration} (h : d.decl.within N = true) : fingerprint F d = fingerprint G d := by
  have e : declWords F d = declWords G d := by
    simp only [declWords, List.flatMap_def]
    congr 5
    refine List.map_congr_left fun v hv => ?_
    congr 3
    exact List.map_congr_left fun f hf => by rw [words_congr hF f.ty (TypeDecl.within_iff.1 h v hv f hf)]
  rw [fingerprint, fingerprint, e]

end

theorem fingerprintsFrom_unnamed {n : DeclaredName} : {ds : List Declaration} → {F : Fingerprints} → Declaration.names ds n = false →
    fingerprintsFrom F ds n = F n
  | [], _, _ => rfl
  | d :: ds, F, h => by
    simp only [Declaration.names, List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    rw [fingerprintsFrom, fingerprintsFrom_unnamed h.2, ite_eq_right h.1.symm]

theorem names_of_ordered {N : DeclaredName → Bool} {ds : List Declaration} (h : Declaration.Ordered N ds) {n : DeclaredName} (hn : N n = true) :
    Declaration.names ds n = false := by
  refine Bool.eq_false_iff.2 fun e => ?_
  obtain ⟨d, hd, e⟩ := List.any_eq_true.1 e
  have := (Declaration.find_of_mem' h d hd).1
  rw [beq_iff_eq.1 e, hn] at this; cases this

/-- A declaration's fingerprint reads the table's own. -/
theorem fingerprintsFrom_named {n : DeclaredName} {e : TypeDecl} : {N : DeclaredName → Bool} → {ds : List Declaration} → {F : Fingerprints} →
    Declaration.Ordered N ds → Declaration.find ds n = some e → fingerprintsFrom F ds n = fingerprint (fingerprintsFrom F ds) ⟨n, e⟩
  | N, d :: ds, F, h, he => by
    by_cases hd : d.name = n
    · subst hd
      obtain rfl : d.decl = e := by simpa [Declaration.find] using he
      rw [fingerprintsFrom, fingerprintsFrom_unnamed (names_of_ordered h.2.2 (by simp [Declaration.adding])), ite_eq_left rfl]
      refine fingerprint_congr (N := N) (fun m hm => ?_) h.2.1
      rw [fingerprintsFrom_unnamed (names_of_ordered h.2.2 (by simp [Declaration.adding, hm])), ite_eq_right]
      rintro rfl; rw [h.1] at hm; cases hm
    · rw [fingerprintsFrom]
      refine fingerprintsFrom_named h.2.2 ?_
      simpa [Declaration.find, List.find?_cons, beq_eq_false_iff_ne.2 hd] using he

theorem fingerprintsFrom_eq {G : Fingerprints} {n : DeclaredName} : {N : DeclaredName → Bool} → {ds : List Declaration} → {F : Fingerprints} →
    Declaration.Ordered N ds → (∀ m, N m = true → F m = G m) → (∀ m e, Declaration.find ds m = some e → G m = fingerprint G ⟨m, e⟩) →
    (N n || Declaration.names ds n) = true → fingerprintsFrom F ds n = G n
  | N, [], _, _, hF, _, hn => hF n (by simpa [Declaration.names] using hn)
  | N, d :: ds, F, h, hF, hG, hn => by
    rw [fingerprintsFrom]
    refine fingerprintsFrom_eq h.2.2 (fun m hm => ?_) (fun m e he => ?_) (by rwa [Declaration.adding_names] at hn)
    · split
      · rename_i e; subst e
        exact (fingerprint_congr hF h.2.1).trans (hG _ _ (by simp [Declaration.find])).symm
      · rename_i e
        exact hF m (by simpa [Declaration.adding, Ne.symm e] using hm)
    · refine hG m e ?_
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 he
      obtain rfl : x.name = m := by simpa using List.find?_some hx
      exact (Declaration.find_of_mem' h x (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hx))).2

end TypeText

namespace TypeTable
variable {T T' : TypeTable} (hT : T'.Le T)
include hT

theorem Le.has {n : DeclaredName} (h : T'.has n = true) : T.has n = true := by rwa [← lookup_isSome, hT.lookup n h, lookup_isSome]

theorem fingerprint_le {n : DeclaredName} (h : T.has n = true → T'.has n = true) : T'.fingerprint n = T.fingerprint n := by
  simp only [fingerprint_eq]
  cases hn : T'.has n with
  | true =>
    refine TypeText.fingerprintsFrom_eq T'.ordered (nofun) (fun m e he => TypeText.fingerprintsFrom_named T.ordered ?_) (by simpa using hn)
    rw [← lookup_eq] at he ⊢
    exact (hT.lookup m (has_of_lookup he)).trans he
  | false =>
    have hn' : T.has n = false := Bool.eq_false_iff.2 fun e => by rw [h e] at hn; cases hn
    rw [TypeText.fingerprintsOf, TypeText.fingerprintsOf, TypeText.fingerprintsFrom_unnamed hn, TypeText.fingerprintsFrom_unnamed hn']

theorem siteName_le {s : SiteName} (h : ∀ n ∈ Ty.declareds s.global.args, T.has n = true → T'.has n = true) :
    Canonical.siteName T' s = Canonical.siteName T s := by
  rw [Canonical.siteName, Canonical.siteName, Canonical.tys, Canonical.tys,
    TypeText.wordsAll_congr (N := (Ty.declareds s.global.args).contains) (fun n hn => fingerprint_le hT (h n (List.contains_iff_mem.1 hn)))
      fun t ht => Ty.within_iff_declared t |>.2 fun n hn => List.contains_iff_mem.2 (Ty.mem_declareds ht hn)]

end TypeTable

end Tazuna.Ir
