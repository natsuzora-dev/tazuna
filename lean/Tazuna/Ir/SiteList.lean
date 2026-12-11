import Tazuna.Ir.Core

/-! How relabelling a body's sites changes the sites it lists: `relabelFrom` gives the `i`-th site `f (k + i)`, and
`mapSitesIn` keeps each site's place. -/

namespace Tazuna.Ir

variable {L L' : Type} {G : List Ty}

theorem range'_close (k a b : Nat) : k :: (List.range' (k + 1) a ++ List.range' (k + (a + 1)) b) =
    List.range' k (a + (b + 1)) := by
  rw [show a + (b + 1) = (a + b) + 1 by omega, List.range'_succ, show k + (a + 1) = k + 1 + a by omega,
    List.range'_append_1]

theorem ExprAt.siteList_relabelFrom (f : Nat → L') {Γ : List Ty} {t : Ty} (e : ExprAt L G Γ t) :
    ∀ k, (e.relabelFrom f k).siteList = (List.range' k e.siteList.length).map f := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => ∀ k, (e.relabelFrom f k).siteList = (List.range' k e.siteList.length).map f)
    (motive_2 := fun _ _ es => ∀ k, (es.relabelFrom f k).siteList = (List.range' k es.siteList.length).map f)
    (motive_3 := fun _ _ es => ∀ k, (es.relabelFrom f k).siteList = (List.range' k es.siteList.length).map f)
    (motive_4 := fun _ _ p => ∀ k, (p.relabelFrom f k).siteList = (List.range' k p.siteList.length).map f)
    (motive_5 := fun _ _ _ _ _ cs => ∀ k, (cs.relabelFrom f k).siteList = (List.range' k cs.siteList.length).map f)
  all_goals intros
  all_goals (simp_all only [ExprAt.relabelFrom, ExprsAt.relabelFrom, ItemsAt.relabelFrom, PatchAt.relabelFrom,
    ClausesAt.relabelFrom, ExprAt.siteList, ExprsAt.siteList, ItemsAt.siteList, PatchAt.siteList, ClausesAt.siteList,
    List.length_append, List.length_cons, List.map_nil, List.range'_zero, List.length_nil])
  all_goals (simp only [← List.map_append, List.range'_append_1, ← List.map_cons, Nat.add_assoc,
    Nat.add_comm 1]; try ac_rfl)
  all_goals (congr 1; exact range'_close _ _ _)


theorem congr_append {α : Type} {a b c d : List α} (h1 : a = c) (h2 : b = d) : a ++ b = c ++ d := h1 ▸ h2 ▸ rfl
theorem congr_cons {α : Type} {a c : α} {b d : List α} (h1 : a = c) (h2 : b = d) : a :: b = c :: d := h1 ▸ h2 ▸ rfl

section
variable (π : L' → L)

mutual
theorem ExprAt.siteList_mapSitesIn {Γ : List Ty} {t : Ty} : (e : ExprAt L G Γ t) →
    (f : (s : L) → s ∈ e.siteList → L') → (∀ s h, π (f s h) = s) → (e.mapSitesIn f).siteList.map π = e.siteList
  | .int _, _, _ | .str _, _, _ | .bool _, _, _ | .var _, _, _ | .global _, _, _ | .prim .., _, _ => rfl
  | .ctor _ es _, _, hf | .tuple es _, _, hf => ExprsAt.siteList_mapSitesIn es _ fun _ _ => hf _ _
  | .list items _, _, hf => ItemsAt.siteList_mapSitesIn items _ fun _ _ => hf _ _
  | .field _ _ _ e _, _, hf | .index e _ _, _, hf | .lam e, _, hf | .not e, _, hf | .neg e, _, hf =>
    ExprAt.siteList_mapSitesIn e _ fun _ _ => hf _ _
  | .update e p _, _, hf =>
    (List.map_append ..).trans (congr_append (ExprAt.siteList_mapSitesIn e _ fun _ _ => hf _ _) (PatchAt.siteList_mapSitesIn p _ fun _ _ => hf _ _))
  | .call g args, _, hf =>
    (List.map_append ..).trans (congr_append (ExprAt.siteList_mapSitesIn g _ fun _ _ => hf _ _) (ExprsAt.siteList_mapSitesIn args _ fun _ _ => hf _ _))
  | .let_ e b, _, hf | .bin _ e b _, _, hf =>
    (List.map_append ..).trans (congr_append (ExprAt.siteList_mapSitesIn e _ fun _ _ => hf _ _) (ExprAt.siteList_mapSitesIn b _ fun _ _ => hf _ _))
  | .case e cs _ _, _, hf =>
    (List.map_append ..).trans (congr_append (ExprAt.siteList_mapSitesIn e _ fun _ _ => hf _ _) (ClausesAt.siteList_mapSitesIn cs _ fun _ _ => hf _ _))
  | .close _ env _ _ _ b, _, hf | .closeRequest _ env _ _ _ _ b, _, hf =>
    (List.map_cons ..).trans (congr_cons (hf _ _) ((List.map_append ..).trans (congr_append
      (ExprsAt.siteList_mapSitesIn env _ fun _ _ => hf _ _) (ExprAt.siteList_mapSitesIn b _ fun _ _ => hf _ _))))
theorem ExprsAt.siteList_mapSitesIn {Γ ts : List Ty} : (es : ExprsAt L G Γ ts) →
    (f : (s : L) → s ∈ es.siteList → L') → (∀ s h, π (f s h) = s) → (es.mapSitesIn f).siteList.map π = es.siteList
  | .nil, _, _ => rfl
  | .cons e es, _, hf =>
    (List.map_append ..).trans (congr_append (ExprAt.siteList_mapSitesIn e _ fun _ _ => hf _ _) (ExprsAt.siteList_mapSitesIn es _ fun _ _ => hf _ _))
theorem ItemsAt.siteList_mapSitesIn {Γ : List Ty} {t : Ty} : (es : ItemsAt L G Γ t) →
    (f : (s : L) → s ∈ es.siteList → L') → (∀ s h, π (f s h) = s) → (es.mapSitesIn f).siteList.map π = es.siteList
  | .nil, _, _ => rfl
  | .cons e es, _, hf =>
    (List.map_append ..).trans (congr_append (ExprAt.siteList_mapSitesIn e _ fun _ _ => hf _ _) (ItemsAt.siteList_mapSitesIn es _ fun _ _ => hf _ _))
theorem PatchAt.siteList_mapSitesIn {Γ ts : List Ty} : (p : PatchAt L G Γ ts) →
    (f : (s : L) → s ∈ p.siteList → L') → (∀ s h, π (f s h) = s) → (p.mapSitesIn f).siteList.map π = p.siteList
  | .nil, _, _ => rfl
  | .keep rest, _, hf => PatchAt.siteList_mapSitesIn rest _ fun _ _ => hf _ _
  | .set e rest, _, hf =>
    (List.map_append ..).trans (congr_append (ExprAt.siteList_mapSitesIn e _ fun _ _ => hf _ _) (PatchAt.siteList_mapSitesIn rest _ fun _ _ => hf _ _))
theorem ClausesAt.siteList_mapSitesIn {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : ClausesAt L G Γ t r sh ne) → (f : (s : L) → s ∈ cs.siteList → L') → (∀ s h, π (f s h) = s) →
    (cs.mapSitesIn f).siteList.map π = cs.siteList
  | .nil, _, _ => rfl
  | .cons _ body rest, _, hf =>
    (List.map_append ..).trans (congr_append (ExprAt.siteList_mapSitesIn body _ fun _ _ => hf _ _) (ClausesAt.siteList_mapSitesIn rest _ fun _ _ => hf _ _))
  | .guarded _ g body rest, _, hf =>
    (List.map_append ..).trans (congr_append ((List.map_append ..).trans (congr_append
      (ExprAt.siteList_mapSitesIn g _ fun _ _ => hf _ _) (ExprAt.siteList_mapSitesIn body _ fun _ _ => hf _ _)))
      (ClausesAt.siteList_mapSitesIn rest _ fun _ _ => hf _ _))
end

end

/-- Ranks of `k` sites that a permutation of `range k` gives are distinct. -/
theorem rank_nodup {owner : String} {ranked : List Nat} (hp : ranked.Perm (List.range ranked.length)) (k : Nat)
    (hk : k = ranked.length) :
    ((List.range' 0 k).map fun i => (⟨owner, ranked.idxOf i + 1⟩ : SiteName)).Nodup := by
  subst hk
  unfold List.Nodup
  rw [List.pairwise_map]
  refine (List.nodup_range' (s := 0) (n := ranked.length)).imp_of_mem fun hi hj hne he => hne ?_
  simp only [SiteName.mk.injEq, Nat.add_right_cancel_iff, true_and] at he
  rename_i i j
  have hi' : i ∈ ranked := hp.mem_iff.2 (by simpa [List.mem_range'] using hi)
  have hj' : j ∈ ranked := hp.mem_iff.2 (by simpa [List.mem_range'] using hj)
  have e1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hi')
  have e2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hj')
  simp only [he] at e1
  exact e1.symm.trans e2

end Tazuna.Ir
