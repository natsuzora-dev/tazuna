import Tazuna.Ir.TypeTable

/-! The part of a type table that some of its types reach, as a table of its own. -/

namespace Tazuna.Ir

namespace Ty

mutual
/-- The declared types a type names. -/
def declared : Ty → List DeclaredName
  | .adt (.declared n) ts => n :: declareds ts
  | .adt (.prelude _) ts | .tuple ts | .dsl _ ts => declareds ts
  | .list t | .bag t => declared t
  | .fn ps r => declareds ps ++ declared r
  | .table k v => declared k ++ declared v
  | .int | .str | .bool | .param _ | .point _ | .span | .id => []
def declareds : List Ty → List DeclaredName
  | [] => []
  | t :: ts => declared t ++ declareds ts
end

variable {N : DeclaredName → Bool}

mutual
theorem within_iff_declared : (t : Ty) → (t.within N = true ↔ ∀ n ∈ t.declared, N n = true)
  | .adt (.declared n) ts => by simp [within, declared, withins_iff_declareds ts]
  | .adt (.prelude _) ts | .tuple ts | .dsl _ ts => by
    simp only [within, declared, TypeName.within, Bool.true_and, ← withins_iff_declareds ts]
  | .list t | .bag t => by simp only [within, declared, within_iff_declared t]
  | .fn ps r => by
    simp only [within, declared, Bool.and_eq_true, within_iff_declared r, withins_iff_declareds ps, List.mem_append, or_imp, forall_and]
  | .table k v => by
    simp only [within, declared, Bool.and_eq_true, within_iff_declared k, within_iff_declared v, List.mem_append, or_imp, forall_and]
  | .int | .str | .bool | .param _ | .point _ | .span | .id => by simp [within, declared]
theorem withins_iff_declareds : (ts : List Ty) → (withins N ts = true ↔ ∀ n ∈ declareds ts, N n = true)
  | [] => by simp [withins, declareds]
  | t :: ts => by
    simp only [withins, declareds, Bool.and_eq_true, within_iff_declared t, withins_iff_declareds ts, List.mem_append, or_imp, forall_and]
end

theorem mem_declareds {n : DeclaredName} : {ts : List Ty} → {t : Ty} → t ∈ ts → n ∈ t.declared → n ∈ declareds ts
  | _ :: _, _, h, hn => by
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_append_left _ hn
    · exact List.mem_append_right _ (mem_declareds h hn)

theorem of_mem_declareds {n : DeclaredName} : {ts : List Ty} → n ∈ declareds ts → ∃ t ∈ ts, n ∈ t.declared
  | t :: _, h => by
    rcases List.mem_append.1 h with h | h
    · exact ⟨t, List.mem_cons_self, h⟩
    · obtain ⟨u, hu, h⟩ := of_mem_declareds h; exact ⟨u, List.mem_cons_of_mem _ hu, h⟩

end Ty

def TypeDecl.declared (d : TypeDecl) : List DeclaredName := d.variants.flatMap fun v => v.fields.flatMap (·.ty.declared)

theorem TypeDecl.within_iff_declared {N : DeclaredName → Bool} {d : TypeDecl} : d.within N = true ↔ ∀ n ∈ d.declared, N n = true := by
  simp only [TypeDecl.within_iff, TypeDecl.declared, List.mem_flatMap, Ty.within_iff_declared]
  exact ⟨fun h n ⟨v, hv, f, hf, hn⟩ => h v hv f hf n hn, fun h v hv f hf n hn => h n ⟨v, hv, f, hf, hn⟩⟩

namespace Declaration

/-- The names with all that the declarations of the names name, latest first: a declaration names only earlier ones. -/
def close : List Declaration → Std.HashSet DeclaredName → Std.HashSet DeclaredName
  | [], m => m
  | d :: ds, m => let m := close ds m; if m.contains d.name then m.insertMany d.decl.declared else m

theorem close_keeps {n : DeclaredName} : (ds : List Declaration) → (m : Std.HashSet DeclaredName) → m.contains n = true →
    (close ds m).contains n = true
  | [], _, h => h
  | d :: ds, m, h => by
    have := close_keeps ds m h
    rw [close]; split
    · rw [Std.HashSet.contains_insertMany_list, this, Bool.true_or]
    · exact this

theorem close_closed {N : DeclaredName → Bool} : {ds : List Declaration} → Ordered N ds → (m : Std.HashSet DeclaredName) →
    ∀ d ∈ ds, (close ds m).contains d.name = true → d.decl.within (close ds m).contains = true
  | e :: ds, h, m, d, hd, hm => by
    have hsub : ∀ n, (close ds m).contains n = true → (close (e :: ds) m).contains n = true := fun n hn => by
      rw [close]; split
      · rw [Std.HashSet.contains_insertMany_list, hn, Bool.true_or]
      · exact hn
    rcases List.mem_cons.1 hd with rfl | hd
    · refine TypeDecl.within_iff_declared.2 fun n hn => ?_
      have hm : (close ds m).contains d.name = true := by
        rw [close] at hm
        split at hm
        · assumption
        · exact hm
      rw [close, ite_eq_left hm, Std.HashSet.contains_insertMany_list, List.contains_iff_mem.2 hn, Bool.or_true]
    · refine TypeDecl.within_mono hsub (close_closed h.2.2 m d hd ?_)
      rw [close] at hm
      split at hm
      · rw [Std.HashSet.contains_insertMany_list, Bool.or_eq_true] at hm
        refine hm.resolve_right fun hn => ?_
        have h1 := TypeDecl.within_iff_declared.1 h.2.1 _ (List.contains_iff_mem.1 hn)
        have h2 := (find_of_mem' h.2.2 d hd).1
        rw [adding, h1] at h2; cases h2
      · exact hm

theorem Ordered.congr {N M : DeclaredName → Bool} {ds : List Declaration} (h : Ordered N ds) (e : ∀ n, N n = M n) : Ordered M ds :=
  (funext e : N = M) ▸ h

theorem ordered_filter {p : DeclaredName → Bool} : {N : DeclaredName → Bool} → {ds : List Declaration} → Ordered N ds →
    (∀ d ∈ ds, p d.name = true → d.decl.within p = true) → Ordered (fun n => N n && p n) (ds.filter (p ·.name))
  | _, [], _, _ => trivial
  | N, d :: ds, h, hp => by
    have hr := ordered_filter h.2.2 fun e he => hp e (List.mem_cons_of_mem _ he)
    by_cases hd : p d.name = true
    · rw [List.filter_cons_of_pos (by exact hd)]
      refine ⟨by simp [h.1], TypeDecl.within_iff_declared.2 fun n hn => ?_, ?_⟩
      · rw [TypeDecl.within_iff_declared.1 h.2.1 n hn, TypeDecl.within_iff_declared.1 (hp d List.mem_cons_self hd) n hn]; rfl
      · refine hr.congr fun n => ?_
        simp only [adding]
        by_cases e : d.name = n
        · subst e; simp [hd]
        · simp [beq_eq_false_iff_ne.2 e]
    · rw [List.filter_cons_of_neg (by exact hd)]
      refine hr.congr fun n => ?_
      simp only [adding]
      by_cases e : d.name = n
      · subst e; simp [hd]
      · simp [beq_eq_false_iff_ne.2 e]

theorem find_filter {p : DeclaredName → Bool} {n : DeclaredName} (h : p n = true) (ds : List Declaration) :
    find (ds.filter (p ·.name)) n = find ds n := by
  rw [find, find, List.find?_filter]
  congr; funext d
  by_cases e : d.name = n
  · subst e; simp [h]
  · simp [beq_eq_false_iff_ne.2 e]

theorem names_filter {p : DeclaredName → Bool} {n : DeclaredName} (ds : List Declaration) :
    names (ds.filter (p ·.name)) n = (p n && names ds n) := by
  rw [Bool.eq_iff_iff]
  simp only [names, List.any_eq_true, List.mem_filter, beq_iff_eq, Bool.and_eq_true]
  exact ⟨fun ⟨d, ⟨hd, hp⟩, e⟩ => ⟨e ▸ hp, d, hd, e⟩, fun ⟨hp, d, hd, e⟩ => ⟨d, ⟨hd, e ▸ hp⟩, e⟩⟩

end Declaration

namespace TypeTable

/-- The table with more declarations after its own. -/
def pushAll (T : TypeTable) : (ds : List Declaration) → Declaration.Ordered T.has ds → (∀ d ∈ ds, d.decl.Distinct) →
    (∀ d ∈ ds, d.decl.paramsBelow = true) → {T' : TypeTable // T'.declarations = T.declarations ++ ds}
  | [], _, _, _ => ⟨T, by simp⟩
  | d :: ds, h, hd, hp =>
    let ⟨T', e⟩ := (T.push { d with fresh := h.1, distinct := hd d List.mem_cons_self, params := hp d List.mem_cons_self, within := h.2.1 }).pushAll ds
      (by rw [has_push]; exact h.2.2) (fun e he => hd e (List.mem_cons_of_mem _ he)) fun e he => hp e (List.mem_cons_of_mem _ he)
    ⟨T', by rw [e]; simp [push]⟩

/-- The table that pushing the declarations makes: what a table holds beside them is worked out from them. -/
def ofDeclarations (T : TypeTable) : TypeTable := (empty.pushAll T.declarations T.ordered T.distinct T.params).1

theorem ofDeclarations_congr {T T' : TypeTable} (h : T.declarations = T'.declarations) : T.ofDeclarations = T'.ofDeclarations := by
  have {ds ds' : List Declaration} (e : ds = ds') (h1 h2 h3 h1' h2' h3') :
      (empty.pushAll ds h1 h2 h3).1 = (empty.pushAll ds' h1' h2' h3').1 := by subst e; rfl
  exact this h ..

theorem ofDeclarations_pushAll {ds : List Declaration} (h1 h2 h3) :
    (empty.pushAll ds h1 h2 h3).1.ofDeclarations = (empty.pushAll ds h1 h2 h3).1 := by
  have {ds ds' : List Declaration} (e : ds = ds') (h1 h2 h3 h1' h2' h3') :
      (empty.pushAll ds h1 h2 h3).1 = (empty.pushAll ds' h1' h2' h3').1 := by subst e; rfl
  exact this (by rw [(empty.pushAll ds h1 h2 h3).2]; rfl) ..

variable (T : TypeTable) (ns : List DeclaredName)

/-- The declarations of `ns` with all that they name. -/
def keep : {T' : TypeTable // T'.Le T ∧ (∀ n ∈ ns, T.has n = true → T'.has n = true) ∧ T'.ofDeclarations = T'} :=
  let m := Declaration.close T.declarations (.ofList ns)
  let r := empty.pushAll (T.declarations.filter (m.contains ·.name))
    ((Declaration.ordered_filter T.ordered (Declaration.close_closed T.ordered _)).congr fun _ => by simp [empty, Declaration.names])
    (fun _ hd => T.distinct _ (List.mem_filter.1 hd).1) fun _ hd => T.params _ (List.mem_filter.1 hd).1
  let T' := r.1
  have e : T'.declarations = T.declarations.filter (m.contains ·.name) := by rw [r.2]; rfl
  have has n : T'.has n = (m.contains n && T.has n) := by
    rw [show T'.has n = Declaration.names T'.declarations n from rfl, e, Declaration.names_filter]
  ⟨T', ⟨fun n hn => by
      rw [has, Bool.and_eq_true] at hn
      rw [lookup_eq, lookup_eq, e, Declaration.find_filter hn.1]⟩,
    fun n hn h => by
      rw [has, h, Bool.and_true]
      exact Declaration.close_keeps _ _ (by simpa using hn), ofDeclarations_pushAll ..⟩

theorem within_keep {T : TypeTable} {ts : List Ty} {t : Ty} (hw : t.within T.has = true) (h : t ∈ ts) :
    t.within (T.keep (Ty.declareds ts)).1.has = true :=
  Ty.within_iff_declared t |>.2 fun n hn => (T.keep _).2.2.1 n (Ty.mem_declareds h hn) (Ty.within_iff_declared t |>.1 hw n hn)

end TypeTable

end Tazuna.Ir
