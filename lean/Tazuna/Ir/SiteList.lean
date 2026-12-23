import Tazuna.Ir.Core

namespace Tazuna.Ir

variable {T : TypeTable}

variable {L L' R R' : Type} {G : List Ty} {g : R → R'}

theorem ExprAt.siteList_relabelFrom (f : Nat → L → L') {Γ : List Ty} {t : Ty} (e : ExprAt T L R G Γ t) :
    ∀ k, (e.relabelFrom f k).siteList = (e.siteList.zipIdx k).map fun (s, i) => f i s := by
  revert Γ t e
  apply ExprAt.rec
    (motive_1 := fun _ _ e => ∀ k, (e.relabelFrom f k).siteList = (e.siteList.zipIdx k).map fun (s, i) => f i s)
    (motive_2 := fun _ _ es => ∀ k, (es.relabelFrom f k).siteList = (es.siteList.zipIdx k).map fun (s, i) => f i s)
    (motive_3 := fun _ _ es => ∀ k, (es.relabelFrom f k).siteList = (es.siteList.zipIdx k).map fun (s, i) => f i s)
    (motive_4 := fun _ _ p => ∀ k, (p.relabelFrom f k).siteList = (p.siteList.zipIdx k).map fun (s, i) => f i s)
    (motive_5 := fun _ _ _ _ _ cs => ∀ k, (cs.relabelFrom f k).siteList = (cs.siteList.zipIdx k).map fun (s, i) => f i s)
  all_goals intros
  all_goals simp_all only [ExprAt.relabelFrom, ExprsAt.relabelFrom, ItemsAt.relabelFrom, PatchAt.relabelFrom,
    ClausesAt.relabelFrom, ExprAt.siteList, ExprsAt.siteList, ItemsAt.siteList, PatchAt.siteList, ClausesAt.siteList,
    List.zipIdx_append, List.zipIdx_cons, List.zipIdx_nil, List.map_append, List.map_cons, List.map_nil, Nat.add_assoc,
    List.append_assoc]

section
variable {M : Type} {π : L' → M} {ρ : L → M}

theorem map_append_congr {a b : List L'} {c d : List L} (h1 : a.map π = c.map ρ) (h2 : b.map π = d.map ρ) :
    (a ++ b).map π = (c ++ d).map ρ := by rw [List.map_append, List.map_append, h1, h2]

theorem map_cons_congr {a : L'} {b : List L'} {c : L} {d : List L} (h1 : π a = ρ c) (h2 : b.map π = d.map ρ) :
    (a :: b).map π = (c :: d).map ρ := by rw [List.map_cons, List.map_cons, h1, h2]
end

section
variable {M : Type} (π : L' → M) (ρ : L → M)

mutual
theorem ExprAt.siteList_mapSitesIn {Γ : List Ty} {t : Ty} : (e : ExprAt T L R G Γ t) →
    (f : (s : L) → s ∈ e.siteList → L') → (∀ s h, π (f s h) = ρ s) →
    (e.mapSitesIn g f).siteList.map π = e.siteList.map ρ
  | .int _, _, _ | .str _, _, _ | .bool _, _, _ | .var _, _, _ | .global _, _, _ | .prim .., _, _ => rfl
  | .ctor _ es _, _, hf | .tuple es _, _, hf => ExprsAt.siteList_mapSitesIn es _ fun _ _ => hf _ _
  | .list items _, _, hf => ItemsAt.siteList_mapSitesIn items _ fun _ _ => hf _ _
  | .field _ _ _ e _, _, hf | .index e _ _, _, hf | .lam e, _, hf | .not e, _, hf | .neg e, _, hf =>
    ExprAt.siteList_mapSitesIn e _ fun _ _ => hf _ _
  | .update _ e p _, _, hf =>
    map_append_congr (ExprAt.siteList_mapSitesIn e _ fun _ _ => hf _ _) (PatchAt.siteList_mapSitesIn p _ fun _ _ => hf _ _)
  | .call g args, _, hf =>
    map_append_congr (ExprAt.siteList_mapSitesIn g _ fun _ _ => hf _ _) (ExprsAt.siteList_mapSitesIn args _ fun _ _ => hf _ _)
  | .let_ e b, _, hf | .bin _ e b _, _, hf =>
    map_append_congr (ExprAt.siteList_mapSitesIn e _ fun _ _ => hf _ _) (ExprAt.siteList_mapSitesIn b _ fun _ _ => hf _ _)
  | .case e cs _ _, _, hf =>
    map_append_congr (ExprAt.siteList_mapSitesIn e _ fun _ _ => hf _ _) (ClausesAt.siteList_mapSitesIn cs _ fun _ _ => hf _ _)
  | .close _ env _ _ _ b, _, hf | .closeRequest _ env _ _ _ _ b, _, hf =>
    map_cons_congr (hf _ _) (map_append_congr (ExprsAt.siteList_mapSitesIn env _ fun _ _ => hf _ _) (ExprAt.siteList_mapSitesIn b _ fun _ _ => hf _ _))
theorem ExprsAt.siteList_mapSitesIn {Γ ts : List Ty} : (es : ExprsAt T L R G Γ ts) →
    (f : (s : L) → s ∈ es.siteList → L') → (∀ s h, π (f s h) = ρ s) →
    (es.mapSitesIn g f).siteList.map π = es.siteList.map ρ
  | .nil, _, _ => rfl
  | .cons e es, _, hf =>
    map_append_congr (ExprAt.siteList_mapSitesIn e _ fun _ _ => hf _ _) (ExprsAt.siteList_mapSitesIn es _ fun _ _ => hf _ _)
theorem ItemsAt.siteList_mapSitesIn {Γ : List Ty} {t : Ty} : (es : ItemsAt T L R G Γ t) →
    (f : (s : L) → s ∈ es.siteList → L') → (∀ s h, π (f s h) = ρ s) →
    (es.mapSitesIn g f).siteList.map π = es.siteList.map ρ
  | .nil, _, _ => rfl
  | .cons e es, _, hf =>
    map_append_congr (ExprAt.siteList_mapSitesIn e _ fun _ _ => hf _ _) (ItemsAt.siteList_mapSitesIn es _ fun _ _ => hf _ _)
theorem PatchAt.siteList_mapSitesIn {Γ ts : List Ty} : (p : PatchAt T L R G Γ ts) →
    (f : (s : L) → s ∈ p.siteList → L') → (∀ s h, π (f s h) = ρ s) →
    (p.mapSitesIn g f).siteList.map π = p.siteList.map ρ
  | .nil, _, _ => rfl
  | .keep rest, _, hf => PatchAt.siteList_mapSitesIn rest _ fun _ _ => hf _ _
  | .set e rest, _, hf =>
    map_append_congr (ExprAt.siteList_mapSitesIn e _ fun _ _ => hf _ _) (PatchAt.siteList_mapSitesIn rest _ fun _ _ => hf _ _)
theorem ClausesAt.siteList_mapSitesIn {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : ClausesAt T L R G Γ t r sh ne) → (f : (s : L) → s ∈ cs.siteList → L') → (∀ s h, π (f s h) = ρ s) →
    (cs.mapSitesIn g f).siteList.map π = cs.siteList.map ρ
  | .nil, _, _ => rfl
  | .cons _ body rest, _, hf =>
    map_append_congr (ExprAt.siteList_mapSitesIn body _ fun _ _ => hf _ _) (ClausesAt.siteList_mapSitesIn rest _ fun _ _ => hf _ _)
  | .guarded _ g body rest, _, hf =>
    map_append_congr (map_append_congr (ExprAt.siteList_mapSitesIn g _ fun _ _ => hf _ _) (ExprAt.siteList_mapSitesIn body _ fun _ _ => hf _ _))
      (ClausesAt.siteList_mapSitesIn rest _ fun _ _ => hf _ _)
end

end

theorem rank_nodup {owner : GlobalName} {ranked : List Nat} (hp : ranked.Perm (List.range ranked.length)) (k : Nat)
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
