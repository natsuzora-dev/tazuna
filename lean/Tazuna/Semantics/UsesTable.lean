import Tazuna.Semantics.Uses

namespace Tazuna.Ir

variable {T : TypeTable}

/-! Each global's uses (`Defs.uses`) of a program's definitions, built once for the program. A site of the program
holds definitions the program's extend (`Defs.within_of_sites`), and their table is the program's with the later
entries dropped (`Defs.uses_at`), so no site rebuilds the table of its own definitions. -/

section
variable {α : Type}

def GlobalTable.drop : (k : Nat) → {G : List Ty} → GlobalTable α G → GlobalTable α (G.drop k)
  | 0, _, xs => xs
  | _ + 1, [], () => ()
  | k + 1, _ :: _, (_, xs) => GlobalTable.drop k xs

/-- The definitions `D` extend `d0` by later ones. -/
abbrev Defs.IsPrefix {G0 G : List Ty} (d0 : Defs T G0) (D : Defs T G) : Prop := Nonempty (Defs.Prefix d0 D)

theorem Defs.Prefix.length_le {G0 G : List Ty} {d0 : Defs T G0} {D : Defs T G} : Defs.Prefix d0 D → G0.length ≤ G.length
  | .refl => Nat.le_refl _
  | .snoc p _ _ => Nat.le_succ_of_le p.length_le

theorem Defs.Prefix.uses_drop {G0 G : List Ty} {d0 : Defs T G0} {D : Defs T G} (f : Collect T α) (p : Defs.Prefix d0 D) :
    ∀ k, k = G.length - G0.length → G.drop k = G0 ∧ HEq ((D.uses f).drop k) (d0.uses f) := by
  induction p with
  | refl =>
    intro k hk
    rw [Nat.sub_self] at hk
    subst hk
    exact ⟨rfl, HEq.rfl⟩
  | @snoc G d p t body ih =>
    intro k hk
    have hle := p.length_le
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨G.length - G0.length, by simp only [List.length_cons] at hk; omega⟩
    exact ih j (by simp only [List.length_cons] at hk; omega)

theorem Defs.IsPrefix.drop {G0 G : List Ty} {d0 : Defs T G0} {D : Defs T G} (h : d0.IsPrefix D) :
    G.drop (G.length - G0.length) = G0 :=
  let ⟨p⟩ := h
  (p.uses_drop (α := Unit) (fun _ _ => []) _ rfl).1

theorem Defs.IsPrefix.trans {G0 G1 G2 : List Ty} {d0 : Defs T G0} {d1 : Defs T G1} {d2 : Defs T G2} (h1 : d0.IsPrefix d1)
    (h2 : d1.IsPrefix d2) : d0.IsPrefix d2 :=
  let ⟨p⟩ := h1
  let ⟨q⟩ := h2
  ⟨p.trans q⟩

/-- The table `T` of some definitions, read at definitions they extend (`Defs.uses_at`). -/
def GlobalTable.at {G : List Ty} (T : GlobalTable α G) {G0 : List Ty} (h : G.drop (G.length - G0.length) = G0) :
    GlobalTable α G0 :=
  cast (congrArg (GlobalTable α) h) (T.drop (G.length - G0.length))

theorem Defs.uses_at {G0 G : List Ty} {d0 : Defs T G0} {D : Defs T G} (f : Collect T α) (h : d0.IsPrefix D) :
    (D.uses f).at h.drop = d0.uses f := by
  obtain ⟨p⟩ := h
  exact eq_of_heq ((cast_heq _ _).trans (p.uses_drop f _ rfl).2)

end

theorem Defs.within_of_sites : {G : List Ty} → (D : Defs T G) → ∀ s ∈ D.sites, s.source.defs.IsPrefix D
  | [], .nil, _, h => nomatch h
  | _ :: _, .snoc defs _ body, s, h => by
    simp only [Defs.sites, Defs.collect, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨p⟩ := Defs.within_of_sites defs s h
      exact ⟨.snoc p _ body⟩
    · obtain ⟨hG, hD⟩ := inside_defs h
      obtain ⟨Γ, t, ⟨_, G', D', _, _, b⟩⟩ := s
      simp only at hG hD ⊢
      subst hG
      cases eq_of_heq hD
      exact ⟨.snoc .refl _ body⟩

theorem Defs.within_of_usesAt : {G : List Ty} → (D : Defs T G) → {t : Ty} → (v : Var G t) →
    ∀ s ∈ D.usesAt sitesC v, s.source.defs.IsPrefix D
  | _ :: _, .snoc defs _ body, _, .here, s, hs => by
    simp only [Defs.usesAt, Defs.uses, Var.entry_here, ExprAt.usesWith, List.mem_append, List.mem_flatMap] at hs
    rcases hs with hs | ⟨w, -, hs⟩
    · obtain ⟨hG, hD⟩ := inside_defs hs
      obtain ⟨Γ, t, ⟨_, G', D', _, _, b⟩⟩ := s
      simp only at hG hD ⊢
      subst hG
      cases eq_of_heq hD
      exact ⟨.snoc .refl _ body⟩
    · obtain ⟨p⟩ := Defs.within_of_usesAt defs w.2 s hs
      exact ⟨.snoc p _ body⟩
  | _ :: _, .snoc defs _ body, _, .there v, s, hs => by
    simp only [Defs.usesAt, Defs.uses, Var.entry_there] at hs
    obtain ⟨p⟩ := Defs.within_of_usesAt defs v s hs
    exact ⟨.snoc p _ body⟩

theorem ExprAt.within_of_uses {G Γ : List Ty} {t : Ty} (D : Defs T G) (e : Expr T G Γ t) :
    ∀ s ∈ e.uses sitesC D, s.source.defs.IsPrefix D := by
  intro s hs
  simp only [ExprAt.uses, ExprAt.usesWith, List.mem_append, List.mem_flatMap] at hs
  rcases hs with hs | ⟨w, -, hs⟩
  · obtain ⟨hG, hD⟩ := inside_defs hs
    obtain ⟨Γ, t, ⟨_, G', D', _, _, b⟩⟩ := s
    simp only at hG hD ⊢
    subst hG
    cases eq_of_heq hD
    exact ⟨.refl⟩
  · exact Defs.within_of_usesAt D w.2 s hs

section
variable {G : List Ty}

def sendAtWith {Γ ps : List Ty} {r : Ty} (H : GlobalTable (List HandleSite) G) (f : Expr T G Γ (.fn ps r))
    (args : Exprs T G Γ ps) : Option SendSite :=
  if sendPrim f then some ⟨(args.globalCallAt? 0).map fun x => x.2.entry H, args.closeSiteAt? 2⟩ else none

mutual
/-- `ExprAt.sends`, each send's handles read from `H`, the handles of the definitions' globals. -/
def ExprAt.sendsWith {Γ : List Ty} {t : Ty} (H : GlobalTable (List HandleSite) G) : Expr T G Γ t → List SendSite
  | .int _ | .str _ | .var _ | .global _ | .bool _ => []
  | .prim p _ _ _ => if p.sends then [⟨none, none⟩] else []
  | .ctor _ es _ | .tuple es _ => ExprsAt.sendsWith H es
  | .field _ _ _ e _ | .index e _ _ | .not e | .neg e | .lam e => ExprAt.sendsWith H e
  | .update _ e p _ => ExprAt.sendsWith H e ++ PatchAt.sendsWith H p
  | .call f args => match sendAtWith H f args with
    | some w => w :: ExprsAt.sendsWith H args
    | none => ExprAt.sendsWith H f ++ ExprsAt.sendsWith H args
  | .let_ e body | .bin _ e body _ => ExprAt.sendsWith H e ++ ExprAt.sendsWith H body
  | .case e cs _ _ => ExprAt.sendsWith H e ++ ClausesAt.sendsWith H cs
  | .list items _ => ItemsAt.sendsWith H items
  | .close _ env _ _ _ body | .closeRequest _ env _ _ _ _ body => ExprsAt.sendsWith H env ++ ExprAt.sendsWith H body
def ExprsAt.sendsWith {Γ ts : List Ty} (H : GlobalTable (List HandleSite) G) : Exprs T G Γ ts → List SendSite
  | .nil => []
  | .cons e es => ExprAt.sendsWith H e ++ ExprsAt.sendsWith H es
def ItemsAt.sendsWith {Γ : List Ty} {t : Ty} (H : GlobalTable (List HandleSite) G) : Items T G Γ t → List SendSite
  | .nil => []
  | .cons e es => ExprAt.sendsWith H e ++ ItemsAt.sendsWith H es
def PatchAt.sendsWith {Γ ts : List Ty} (H : GlobalTable (List HandleSite) G) : Patch T G Γ ts → List SendSite
  | .nil => []
  | .keep rest => PatchAt.sendsWith H rest
  | .set e rest => ExprAt.sendsWith H e ++ PatchAt.sendsWith H rest
def ClausesAt.sendsWith {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (H : GlobalTable (List HandleSite) G) :
    Clauses T G Γ t r sh ne → List SendSite
  | .nil => []
  | .cons _ body rest => ExprAt.sendsWith H body ++ ClausesAt.sendsWith H rest
  | .guarded _ g body rest => ExprAt.sendsWith H g ++ ExprAt.sendsWith H body ++ ClausesAt.sendsWith H rest
end

theorem ExprAt.sends_eq_with (D : Defs T G) {Γ : List Ty} {t : Ty} (e : Expr T G Γ t) :
    e.sends D = e.sendsWith (D.uses handlesC) := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.sends D = e.sendsWith (D.uses handlesC))
    (motive_2 := fun _ _ es => es.sends D = es.sendsWith (D.uses handlesC))
    (motive_3 := fun _ _ es => es.sends D = es.sendsWith (D.uses handlesC))
    (motive_4 := fun _ _ p => p.sends D = p.sendsWith (D.uses handlesC))
    (motive_5 := fun _ _ _ _ _ cs => cs.sends D = cs.sendsWith (D.uses handlesC))
  all_goals walk_eq ExprAt.sends ExprsAt.sends ItemsAt.sends PatchAt.sends ClausesAt.sends ExprAt.sendsWith
    ExprsAt.sendsWith ItemsAt.sendsWith PatchAt.sendsWith ClausesAt.sendsWith sendAt sendAtWith Defs.usesAt

/-- `Defs.uses sendsC`, each send's handles read from `H`, the definitions' table of handles, not rebuilt per send. -/
def Defs.sendsWith : {G : List Ty} → Defs T G → GlobalTable (List HandleSite) G → GlobalTable (List SendSite) G
  | _, .nil, () => ()
  | _, .snoc defs _ body, (_, H) =>
    let S := defs.sendsWith H
    (body.sendsWith H ++ body.globals.flatMap (·.2.entry S), S)

theorem Defs.sendsWith_eq : {G : List Ty} → (D : Defs T G) → D.sendsWith (D.uses handlesC) = D.uses sendsC
  | _, .nil => rfl
  | _, .snoc defs _ body => by
    simp only [Defs.uses, Defs.sendsWith, Defs.sendsWith_eq defs, ExprAt.usesWith, sendsC, ExprAt.sends_eq_with]
    rfl

end

/-- The handles, sites and sends of each global of the definitions `D` (`Defs.uses`), built once: a site whose
definitions `D` extends reads its own from these. -/
structure DefsUses {G : List Ty} (D : Defs T G) where
  handles : GlobalTable (List HandleSite) G
  handles_eq : handles = D.uses handlesC
  sites : GlobalTable (List (AnySite T)) G
  sites_eq : sites = D.uses sitesC
  sends : GlobalTable (List SendSite) G
  sends_eq : sends = D.uses sendsC

def DefsUses.of {G : List Ty} (D : Defs T G) : DefsUses D :=
  let H := D.uses handlesC
  ⟨H, rfl, D.uses sitesC, rfl, D.sendsWith H, Defs.sendsWith_eq D⟩

section
variable {G : List Ty} {D : Defs T G} (U : DefsUses D)

/-- The handles the site `s` uses, its body's and its globals' (`ExprAt.uses`). -/
def DefsUses.handlesAt {Γ : List Ty} {t : Ty} (s : Site T Γ t) (h : s.defs.IsPrefix D) : List HandleSite :=
  s.body.usesWith handlesC s.defs (U.handles.at h.drop)

/-- The sites the site `s` uses, its body's and its globals' (`ExprAt.uses`). -/
def DefsUses.sitesAt {Γ : List Ty} {t : Ty} (s : Site T Γ t) (h : s.defs.IsPrefix D) : List (AnySite T) :=
  s.body.usesWith sitesC s.defs (U.sites.at h.drop)

/-- The sends the site `s` makes, its body's and its globals' (`ExprAt.uses`). -/
def DefsUses.sendsAt {Γ : List Ty} {t : Ty} (s : Site T Γ t) (h : s.defs.IsPrefix D) : List SendSite :=
  s.body.sendsWith (U.handles.at h.drop) ++ s.body.globals.flatMap (·.2.entry (U.sends.at h.drop))

variable {Γ : List Ty} {t : Ty}

theorem DefsUses.handlesAt_eq (s : Site T Γ t) (h : s.defs.IsPrefix D) :
    U.handlesAt s h = s.body.uses handlesC s.defs := by
  unfold DefsUses.handlesAt ExprAt.uses
  rw [U.handles_eq, Defs.uses_at _ h]

theorem DefsUses.sitesAt_eq (s : Site T Γ t) (h : s.defs.IsPrefix D) : U.sitesAt s h = s.body.uses sitesC s.defs := by
  unfold DefsUses.sitesAt ExprAt.uses
  rw [U.sites_eq, Defs.uses_at _ h]

theorem DefsUses.sendsAt_eq (s : Site T Γ t) (h : s.defs.IsPrefix D) : U.sendsAt s h = s.body.uses sendsC s.defs := by
  unfold DefsUses.sendsAt ExprAt.uses ExprAt.usesWith
  rw [U.handles_eq, U.sends_eq, Defs.uses_at _ h, Defs.uses_at _ h, ← ExprAt.sends_eq_with]
  rfl

theorem DefsUses.within_sitesAt {s : Site T Γ t} {h : s.defs.IsPrefix D} {y : AnySite T} (hy : y ∈ U.sitesAt s h) :
    y.source.defs.IsPrefix D :=
  (ExprAt.within_of_uses _ _ y (U.sitesAt_eq s h ▸ hy)).trans h

theorem flatMap_attach_eq {β γ : Type} {l : List β} {F : {x // x ∈ l} → List γ} {g : β → List γ}
    (hF : ∀ x, F x = g x.1) : l.attach.flatMap F = l.flatMap g := by
  rw [show F = fun x => g x.1 from funext hF]
  conv => rhs; rw [← List.attach_map_subtype_val l]
  rw [List.flatMap_map]

/-- `rootSends`, read from the tables. -/
def DefsUses.rootSends (r : AnyClosure T) (h : r.2.source.defs.IsPrefix D) : List SendSite :=
  U.sendsAt r.2.source h ++ (structureFreeSites (U.sitesAt r.2.source h)).attach.flatMap fun x =>
    U.sendsAt x.1.2.2.toSite (U.within_sitesAt (mem_structureFreeSites.1 x.2))

theorem DefsUses.rootSends_eq (r : AnyClosure T) (h : r.2.source.defs.IsPrefix D) : U.rootSends r h = Ir.rootSends r := by
  unfold DefsUses.rootSends
  rw [flatMap_attach_eq (g := fun x => x.2.2.body.uses sendsC x.2.2.defs) fun x => U.sendsAt_eq _ _, U.sendsAt_eq,
    U.sitesAt_eq]
  rfl

/-- `ServiceIn.sentHandles`, read from the tables: `h` says `D` extends the definitions of each function of `v`. -/
def DefsUses.sentHandles {O N : Type} (v : ServiceIn T O N) (h : ∀ r ∈ rootFuns v, r.2.source.defs.IsPrefix D) :
    List HandleSite :=
  (rootFuns v).attach.flatMap fun r =>
    let hs := U.handlesAt r.1.2.source (h r.1 r.2)
    (U.rootSends r.1 (h r.1 r.2)).flatMap (·.handlesIn hs)

theorem DefsUses.sentHandles_eq {O N : Type} (v : ServiceIn T O N) (h : ∀ r ∈ rootFuns v, r.2.source.defs.IsPrefix D) :
    U.sentHandles v h = v.sentHandles :=
  flatMap_attach_eq fun r => by dsimp only; rw [U.handlesAt_eq, U.rootSends_eq]; rfl

end

end Tazuna.Ir
