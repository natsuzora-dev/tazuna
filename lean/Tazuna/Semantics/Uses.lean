import Tazuna.Semantics.Step

/-! What a program's expressions use: the kept functions they write (`ExprAt.sites`), the handles they make
(`ExprAt.handles`) and the sends they make (`ExprAt.sends`), each gathered through called globals by one fold
(`ExprAt.uses`, over a `Collect`), and the kept functions a service's step starts from (`rootFuns`), whose uses are
everything the step can run. -/

namespace Tazuna.Ir

section
variable {G : List Ty}

mutual
/-- The handles an expression makes, nested functions included. -/
def ExprAt.handles {Γ : List Ty} {t : Ty} : Expr G Γ t → List HandleSite
  | .int _ | .str _ | .bool _ | .var _ | .global _ => []
  -- A handle built-in passed as a value names whatever its caller gives it, which check cannot see.
  | .prim p ts _ => (handleOf p ts none).toList
  | .ctor _ es | .tuple es => ExprsAt.handles es
  | .field _ _ _ e | .index e _ | .not e | .neg e | .lam e => ExprAt.handles e
  | .update e p => ExprAt.handles e ++ PatchAt.handles p
  | .call f args => match handleAt f args with
    | some h => h :: ExprsAt.handles args
    | none => ExprAt.handles f ++ ExprsAt.handles args
  | .let_ e body | .bin _ e body => ExprAt.handles e ++ ExprAt.handles body
  | .case e cs _ => ExprAt.handles e ++ ClausesAt.handles cs
  | .list items => ItemsAt.handles items
  | .close _ env _ _ _ body | .closeEffect _ env _ _ _ _ body => ExprsAt.handles env ++ ExprAt.handles body
def ExprsAt.handles {Γ ts : List Ty} : Exprs G Γ ts → List HandleSite
  | .nil => []
  | .cons e es => ExprAt.handles e ++ ExprsAt.handles es
def ItemsAt.handles {Γ : List Ty} {t : Ty} : Items G Γ t → List HandleSite
  | .nil => []
  | .cons e es => ExprAt.handles e ++ ItemsAt.handles es
def PatchAt.handles {Γ ts : List Ty} : Patch G Γ ts → List HandleSite
  | .nil => []
  | .keep rest => PatchAt.handles rest
  | .set e rest => ExprAt.handles e ++ PatchAt.handles rest
def ClausesAt.handles {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses G Γ t r sh ne → List HandleSite
  | .nil => []
  | .cons _ body rest => ExprAt.handles body ++ ClausesAt.handles rest
  | .guarded _ g body rest => ExprAt.handles g ++ ExprAt.handles body ++ ClausesAt.handles rest
end

end

section
variable {G : List Ty} (D : Defs G)

mutual
/-- The kept functions an expression writes, nested ones included, each over the definitions `D`. -/
def ExprAt.sites {Γ : List Ty} {t : Ty} : Expr G Γ t → List AnySite
  | .int _ | .str _ | .var _ | .global _ | .prim .. | .bool _ => []
  | .ctor _ es | .tuple es => ExprsAt.sites es
  | .field _ _ _ e | .index e _ | .not e | .neg e | .lam e => ExprAt.sites e
  | .update e p => ExprAt.sites e ++ PatchAt.sites p
  | .call f args => ExprAt.sites f ++ ExprsAt.sites args
  | .let_ e body | .bin _ e body => ExprAt.sites e ++ ExprAt.sites body
  | .case e cs _ => ExprAt.sites e ++ ClausesAt.sites cs
  | .list items => ItemsAt.sites items
  | @ExprAt.close _ _ _ Γ' t' site env hΓ hF _ body => ⟨Γ', t', ⟨site, G, D, hΓ, hF, body⟩⟩ :: ExprsAt.sites env ++ ExprAt.sites body
  | @ExprAt.closeEffect _ _ _ Γ' ps r site env hΓ hF _ _ body =>
    ⟨Γ', .fn ps r, ⟨site, G, D, hΓ, hF, body⟩⟩ :: ExprsAt.sites env ++ ExprAt.sites body
def ExprsAt.sites {Γ ts : List Ty} : Exprs G Γ ts → List AnySite
  | .nil => []
  | .cons e es => ExprAt.sites e ++ ExprsAt.sites es
def ItemsAt.sites {Γ : List Ty} {t : Ty} : Items G Γ t → List AnySite
  | .nil => []
  | .cons e es => ExprAt.sites e ++ ItemsAt.sites es
def PatchAt.sites {Γ ts : List Ty} : Patch G Γ ts → List AnySite
  | .nil => []
  | .keep rest => PatchAt.sites rest
  | .set e rest => ExprAt.sites e ++ PatchAt.sites rest
def ClausesAt.sites {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses G Γ t r sh ne → List AnySite
  | .nil => []
  | .cons _ body rest => ExprAt.sites body ++ ClausesAt.sites rest
  | .guarded _ g body rest => ExprAt.sites g ++ ExprAt.sites body ++ ClausesAt.sites rest
end

end

section
variable {G : List Ty}

mutual
/-- The globals an expression reads, by position from the innermost, nested functions included. -/
def ExprAt.globals {Γ : List Ty} {t : Ty} : Expr G Γ t → List Nat
  | .int _ | .str _ | .var _ | .prim .. | .bool _ => []
  | .global v => [v.idx]
  | .ctor _ es | .tuple es => ExprsAt.globals es
  | .field _ _ _ e | .index e _ | .not e | .neg e | .lam e => ExprAt.globals e
  | .update e p => ExprAt.globals e ++ PatchAt.globals p
  | .call f args => ExprAt.globals f ++ ExprsAt.globals args
  | .let_ e body | .bin _ e body => ExprAt.globals e ++ ExprAt.globals body
  | .case e cs _ => ExprAt.globals e ++ ClausesAt.globals cs
  | .list items => ItemsAt.globals items
  | .close _ env _ _ _ body | .closeEffect _ env _ _ _ _ body => ExprsAt.globals env ++ ExprAt.globals body
def ExprsAt.globals {Γ ts : List Ty} : Exprs G Γ ts → List Nat
  | .nil => []
  | .cons e es => ExprAt.globals e ++ ExprsAt.globals es
def ItemsAt.globals {Γ : List Ty} {t : Ty} : Items G Γ t → List Nat
  | .nil => []
  | .cons e es => ExprAt.globals e ++ ItemsAt.globals es
def PatchAt.globals {Γ ts : List Ty} : Patch G Γ ts → List Nat
  | .nil => []
  | .keep rest => PatchAt.globals rest
  | .set e rest => ExprAt.globals e ++ PatchAt.globals rest
def ClausesAt.globals {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses G Γ t r sh ne → List Nat
  | .nil => []
  | .cons _ body rest => ExprAt.globals body ++ ClausesAt.globals rest
  | .guarded _ g body rest => ExprAt.globals g ++ ExprAt.globals body ++ ClausesAt.globals rest
end

end

/-- What an expression collects of its own source (`f`), its sites, handles or sends, over the definitions `D`. -/
abbrev Collect (α : Type) := {G Γ : List Ty} → {t : Ty} → Defs G → Expr G Γ t → List α

-- A global's position is below the table's length, so the empty list is never read.
set_option linter.tazuna.silentDefault false in
/-- What `f` collects of an expression and, by the table `tbl` of each global's, of every global it reads. -/
def ExprAt.usesWith {α : Type} (f : Collect α) {G Γ : List Ty} {t : Ty} (D : Defs G) (tbl : List (List α))
    (e : Expr G Γ t) : List α :=
  f D e ++ e.globals.flatMap fun i => tbl.getD i []

/-- For each global, innermost first, what `f` collects of it and of every global it reads, transitively: the kept
functions, handles or sends its value can hold or make. -/
def Defs.uses {α : Type} (f : Collect α) : {G : List Ty} → Defs G → List (List α)
  | [], .nil => []
  | _ :: _, .snoc defs _ body => body.usesWith f defs (defs.uses f) :: defs.uses f

-- A global's position is below the table's length, so the empty list is never read.
set_option linter.tazuna.silentDefault false in
/-- What `f` collects of the global at position `i` and of every global it reads. -/
def Defs.usesAt {α : Type} (f : Collect α) {G : List Ty} (D : Defs G) (i : Nat) : List α := (D.uses f).getD i []

/-- What `f` collects of an expression and of every global it reads, transitively. -/
def ExprAt.uses {α : Type} (f : Collect α) {G Γ : List Ty} {t : Ty} (D : Defs G) (e : Expr G Γ t) : List α :=
  e.usesWith f D (D.uses f)

/-- What `f` collects of every global. -/
def Defs.collect {α : Type} (f : Collect α) : {G : List Ty} → Defs G → List α
  | [], .nil => []
  | _ :: _, .snoc defs _ body => defs.collect f ++ f defs body

/-- The kept functions an expression writes. -/
def sitesC : Collect AnySite := fun D e => e.sites D

/-- The handles an expression makes. -/
def handlesC : Collect HandleSite := fun _ e => e.handles

/-- Every kept function a program writes: each global's, over the definitions before it, as `Defs.eval` evaluates
it. -/
abbrev Defs.sites {G : List Ty} (D : Defs G) : List AnySite := D.collect sitesC

/-- Every handle a program makes. -/
abbrev Defs.handles {G : List Ty} (D : Defs G) : List HandleSite := D.collect handlesC

/-- An own command or query a call sends: the handles its first argument can make, when that argument calls a global
with no arguments (`none`: any of the function's), and the site of its `on_answer`, when written in place (`none`: any
of its type). The encoder codes a send by the handle's name and that site, so these bound its own kinds. -/
structure SendSite where
  handles : Option (List HandleSite)
  site : Option SiteId

/-- The global a call of no arguments calls. -/
def ExprAt.globalCall? {G Γ : List Ty} {t : Ty} : Expr G Γ t → Option Nat
  | .call (.global v) .nil => some v.idx
  | _ => none

/-- The site of a kept function written in place. -/
def ExprAt.closeSite? {G Γ : List Ty} {t : Ty} : Expr G Γ t → Option SiteId
  | .close site .. => some site
  | _ => none

/-- The global the `k`th expression calls with no arguments. -/
def ExprsAt.globalCallAt? {G Γ : List Ty} : {ts : List Ty} → Exprs G Γ ts → Nat → Option Nat
  | _, .nil, _ => none
  | _, .cons e _, 0 => e.globalCall?
  | _, .cons _ es, k + 1 => es.globalCallAt? k

/-- The site of the `k`th expression, a kept function written in place. -/
def ExprsAt.closeSiteAt? {G Γ : List Ty} : {ts : List Ty} → Exprs G Γ ts → Nat → Option SiteId
  | _, .nil, _ => none
  | _, .cons e _, 0 => e.closeSite?
  | _, .cons _ es, k + 1 => es.closeSiteAt? k

def Prim.sends : Prim → Bool
  | .sendCommand | .sendQuery => true
  | _ => false

/-- Whether the function is `send_command` or `send_query`. -/
def sendPrim {G Γ ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r)) : Bool :=
  match f with
  | .prim p _ _ => p.sends
  | _ => false

/-- What a call sends, when it calls `send_command` or `send_query`: the command or query is its first argument, the
`on_answer` its third. -/
def sendAt {G Γ ps : List Ty} {r : Ty} (D : Defs G) (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps) :
    Option SendSite :=
  if sendPrim f then some ⟨(args.globalCallAt? 0).map (D.usesAt handlesC), args.closeSiteAt? 2⟩ else none

section
variable {G : List Ty} (D : Defs G)

mutual
/-- The own commands and queries an expression sends, nested functions included. A send built-in passed as a value
sends whatever its caller gives it. -/
def ExprAt.sends {Γ : List Ty} {t : Ty} : Expr G Γ t → List SendSite
  | .int _ | .str _ | .var _ | .global _ | .bool _ => []
  | .prim p _ _ => if p.sends then [⟨none, none⟩] else []
  | .ctor _ es | .tuple es => ExprsAt.sends es
  | .field _ _ _ e | .index e _ | .not e | .neg e | .lam e => ExprAt.sends e
  | .update e p => ExprAt.sends e ++ PatchAt.sends p
  | .call f args => match sendAt D f args with
    | some w => w :: ExprsAt.sends args
    | none => ExprAt.sends f ++ ExprsAt.sends args
  | .let_ e body | .bin _ e body => ExprAt.sends e ++ ExprAt.sends body
  | .case e cs _ => ExprAt.sends e ++ ClausesAt.sends cs
  | .list items => ItemsAt.sends items
  | .close _ env _ _ _ body | .closeEffect _ env _ _ _ _ body => ExprsAt.sends env ++ ExprAt.sends body
def ExprsAt.sends {Γ ts : List Ty} : Exprs G Γ ts → List SendSite
  | .nil => []
  | .cons e es => ExprAt.sends e ++ ExprsAt.sends es
def ItemsAt.sends {Γ : List Ty} {t : Ty} : Items G Γ t → List SendSite
  | .nil => []
  | .cons e es => ExprAt.sends e ++ ItemsAt.sends es
def PatchAt.sends {Γ ts : List Ty} : Patch G Γ ts → List SendSite
  | .nil => []
  | .keep rest => PatchAt.sends rest
  | .set e rest => ExprAt.sends e ++ PatchAt.sends rest
def ClausesAt.sends {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses G Γ t r sh ne → List SendSite
  | .nil => []
  | .cons _ body rest => ExprAt.sends body ++ ClausesAt.sends rest
  | .guarded _ g body rest => ExprAt.sends g ++ ExprAt.sends body ++ ClausesAt.sends rest
end

end

/-- The own commands and queries an expression sends. -/
def sendsC : Collect SendSite := fun D e => e.sends D

theorem Defs.uses_sub {α : Type} (f : Collect α) : {G : List Ty} → (D : Defs G) → (i : Nat) →
    ∀ x ∈ D.usesAt f i, x ∈ D.collect f
  | [], .nil, _, x, h => by simp [Defs.usesAt, Defs.uses] at h
  | _ :: _, .snoc defs _ body, 0, x, h => by
    simp only [Defs.usesAt, Defs.uses, List.getD_cons_zero, ExprAt.usesWith, List.mem_append, List.mem_flatMap] at h
    simp only [Defs.collect, List.mem_append]
    rcases h with h | ⟨j, -, h⟩
    · exact .inr h
    · exact .inl (Defs.uses_sub f defs j x h)
  | _ :: _, .snoc defs _ _, i + 1, x, h => by
    simp only [Defs.usesAt, Defs.uses, List.getD_cons_succ] at h
    simp only [Defs.collect, List.mem_append]
    exact .inl (Defs.uses_sub f defs i x h)

/-! A site's body uses no more than the expression that writes it: its sites, handles and globals are among the
expression's, over the same definitions (`ExprAt.inside`), so what a site an expression uses uses is among what the
expression uses (`ExprAt.uses_closed`). -/

section
variable {G : List Ty}

/-- A source over the definitions `D` whose body's sites are among `S`, handles among `Hs` and globals among `Gs`. -/
def Inside (D : Defs G) (S : List AnySite) (Hs : List HandleSite) (Gs : List Nat) (s : AnySite) : Prop :=
  (∀ x ∈ ExprAt.sites s.source.defs s.source.body, x ∈ S) ∧ (∀ h ∈ ExprAt.handles s.source.body, h ∈ Hs) ∧
    (∀ i ∈ ExprAt.globals s.source.body, i ∈ Gs) ∧ s.source.G = G ∧ HEq s.source.defs D

theorem Inside.mono {D : Defs G} {S S' : List AnySite} {Hs Hs' : List HandleSite} {Gs Gs' : List Nat} {s : AnySite}
    (h : Inside D S Hs Gs s) (hS : ∀ x ∈ S, x ∈ S') (hH : ∀ x ∈ Hs, x ∈ Hs') (hG : ∀ x ∈ Gs, x ∈ Gs') :
    Inside D S' Hs' Gs' s :=
  ⟨fun x hx => hS x (h.1 x hx), fun x hx => hH x (h.2.1 x hx), fun x hx => hG x (h.2.2.1 x hx), h.2.2.2⟩

theorem sites_of_handleAt {Γ ps : List Ty} {r : Ty} (D : Defs G) {f : Expr G Γ (.fn ps r)} {args : Exprs G Γ ps}
    {h : HandleSite} (hh : handleAt f args = some h) : ExprAt.sites D f = [] := by
  unfold handleAt at hh
  simp only at hh
  split at hh
  · rfl
  · simp at hh

variable (D : Defs G)

mutual
/-- Every site an expression writes is inside it. -/
theorem ExprAt.inside : {Γ : List Ty} → {t : Ty} → (e : Expr G Γ t) → ∀ c ∈ ExprAt.sites D e,
    Inside D (ExprAt.sites D e) (ExprAt.handles e) (ExprAt.globals e) c
  | _, _, .int _, _, h | _, _, .str _, _, h | _, _, .var _, _, h | _, _, .global _, _, h | _, _, .prim .., _, h => by
    simp [ExprAt.sites] at h
  | _, _, .ctor _ es, c, h => (ExprsAt.inside es c h).mono (fun x hx => by simpa [ExprAt.sites] using hx)
      (fun x hx => by simpa [ExprAt.handles] using hx) (fun x hx => by simpa [ExprAt.globals] using hx)
  | _, _, .tuple es, c, h => (ExprsAt.inside es c h).mono (fun x hx => by simpa [ExprAt.sites] using hx)
      (fun x hx => by simpa [ExprAt.handles] using hx) (fun x hx => by simpa [ExprAt.globals] using hx)
  | _, _, .field _ _ _ e, c, h => (ExprAt.inside e c h).mono (fun x hx => by simpa [ExprAt.sites] using hx)
      (fun x hx => by simpa [ExprAt.handles] using hx) (fun x hx => by simpa [ExprAt.globals] using hx)
  | _, _, .index e _, c, h => (ExprAt.inside e c h).mono (fun x hx => by simpa [ExprAt.sites] using hx)
      (fun x hx => by simpa [ExprAt.handles] using hx) (fun x hx => by simpa [ExprAt.globals] using hx)
  | _, _, .not e, c, h => (ExprAt.inside e c h).mono (fun x hx => by simpa [ExprAt.sites] using hx)
      (fun x hx => by simpa [ExprAt.handles] using hx) (fun x hx => by simpa [ExprAt.globals] using hx)
  | _, _, .neg e, c, h => (ExprAt.inside e c h).mono (fun x hx => by simpa [ExprAt.sites] using hx)
      (fun x hx => by simpa [ExprAt.handles] using hx) (fun x hx => by simpa [ExprAt.globals] using hx)
  | _, _, .lam e, c, h => (ExprAt.inside e c h).mono (fun x hx => by simpa [ExprAt.sites] using hx)
      (fun x hx => by simpa [ExprAt.handles] using hx) (fun x hx => by simpa [ExprAt.globals] using hx)
  | _, _, .list items, c, h => (ItemsAt.inside items c h).mono (fun x hx => by simpa [ExprAt.sites] using hx)
      (fun x hx => by simpa [ExprAt.handles] using hx) (fun x hx => by simpa [ExprAt.globals] using hx)
  | _, _, .update e p, c, h => by
    simp only [ExprAt.sites] at h
    rcases List.mem_append.1 h with h | h
    · exact (ExprAt.inside e c h).mono (fun x hx => by simp [ExprAt.sites, hx])
        (fun x hx => by simp [ExprAt.handles, hx]) (fun x hx => by simp [ExprAt.globals, hx])
    · exact (PatchAt.inside p c h).mono (fun x hx => by simp [ExprAt.sites, hx])
        (fun x hx => by simp [ExprAt.handles, hx]) (fun x hx => by simp [ExprAt.globals, hx])
  | _, _, .let_ e body, c, h => by
    simp only [ExprAt.sites] at h
    rcases List.mem_append.1 h with h | h
    · exact (ExprAt.inside e c h).mono (fun x hx => by simp [ExprAt.sites, hx])
        (fun x hx => by simp [ExprAt.handles, hx]) (fun x hx => by simp [ExprAt.globals, hx])
    · exact (ExprAt.inside body c h).mono (fun x hx => by simp [ExprAt.sites, hx])
        (fun x hx => by simp [ExprAt.handles, hx]) (fun x hx => by simp [ExprAt.globals, hx])
  | _, _, .bin _ l r, c, h => by
    simp only [ExprAt.sites] at h
    rcases List.mem_append.1 h with h | h
    · exact (ExprAt.inside l c h).mono (fun x hx => by simp [ExprAt.sites, hx])
        (fun x hx => by simp [ExprAt.handles, hx]) (fun x hx => by simp [ExprAt.globals, hx])
    · exact (ExprAt.inside r c h).mono (fun x hx => by simp [ExprAt.sites, hx])
        (fun x hx => by simp [ExprAt.handles, hx]) (fun x hx => by simp [ExprAt.globals, hx])
  | _, _, .case e cs _, c, h => by
    simp only [ExprAt.sites] at h
    rcases List.mem_append.1 h with h | h
    · exact (ExprAt.inside e c h).mono (fun x hx => by simp [ExprAt.sites, hx])
        (fun x hx => by simp [ExprAt.handles, hx]) (fun x hx => by simp [ExprAt.globals, hx])
    · exact (ClausesAt.inside cs c h).mono (fun x hx => by simp [ExprAt.sites, hx])
        (fun x hx => by simp [ExprAt.handles, hx]) (fun x hx => by simp [ExprAt.globals, hx])
  | _, _, .call f args, c, h => by
    simp only [ExprAt.sites] at h
    cases hha : handleAt f args with
    | some hd =>
      rcases List.mem_append.1 h with h | h
      · rw [sites_of_handleAt D hha] at h; cases h
      · exact (ExprsAt.inside args c h).mono (fun x hx => by simp [ExprAt.sites, hx])
          (fun x hx => by simp [ExprAt.handles, hha, hx]) (fun x hx => by simp [ExprAt.globals, hx])
    | none =>
      rcases List.mem_append.1 h with h | h
      · exact (ExprAt.inside f c h).mono (fun x hx => by simp [ExprAt.sites, hx])
          (fun x hx => by simp [ExprAt.handles, hha, hx]) (fun x hx => by simp [ExprAt.globals, hx])
      · exact (ExprsAt.inside args c h).mono (fun x hx => by simp [ExprAt.sites, hx])
          (fun x hx => by simp [ExprAt.handles, hha, hx]) (fun x hx => by simp [ExprAt.globals, hx])
  | _, _, @ExprAt.close _ _ _ Γ' t' site env hΓ hF ht body, c, h => by
    simp only [ExprAt.sites, List.cons_append, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨fun x hx => by simp [ExprAt.sites, hx], fun x hx => by simp [ExprAt.handles, hx],
        fun x hx => by simp [ExprAt.globals, hx], rfl, HEq.rfl⟩
    rcases List.mem_append.1 h with h | h
    · exact (ExprsAt.inside env c h).mono (fun x hx => by simp [ExprAt.sites, hx])
        (fun x hx => by simp [ExprAt.handles, hx]) (fun x hx => by simp [ExprAt.globals, hx])
    · exact (ExprAt.inside body c h).mono (fun x hx => by simp [ExprAt.sites, hx])
        (fun x hx => by simp [ExprAt.handles, hx]) (fun x hx => by simp [ExprAt.globals, hx])
  | _, _, @ExprAt.closeEffect _ _ _ Γ' ps r site env hΓ hF hps _ body, c, h => by
    simp only [ExprAt.sites, List.cons_append, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨fun x hx => by simp [ExprAt.sites, hx], fun x hx => by simp [ExprAt.handles, hx],
        fun x hx => by simp [ExprAt.globals, hx], rfl, HEq.rfl⟩
    rcases List.mem_append.1 h with h | h
    · exact (ExprsAt.inside env c h).mono (fun x hx => by simp [ExprAt.sites, hx])
        (fun x hx => by simp [ExprAt.handles, hx]) (fun x hx => by simp [ExprAt.globals, hx])
    · exact (ExprAt.inside body c h).mono (fun x hx => by simp [ExprAt.sites, hx])
        (fun x hx => by simp [ExprAt.handles, hx]) (fun x hx => by simp [ExprAt.globals, hx])
theorem ExprsAt.inside : {Γ ts : List Ty} → (es : Exprs G Γ ts) → ∀ c ∈ ExprsAt.sites D es,
    Inside D (ExprsAt.sites D es) (ExprsAt.handles es) (ExprsAt.globals es) c
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons e es, c, h => by
    simp only [ExprsAt.sites] at h
    rcases List.mem_append.1 h with h | h
    · exact (ExprAt.inside e c h).mono (fun x hx => by simp [ExprsAt.sites, hx])
        (fun x hx => by simp [ExprsAt.handles, hx]) (fun x hx => by simp [ExprsAt.globals, hx])
    · exact (ExprsAt.inside es c h).mono (fun x hx => by simp [ExprsAt.sites, hx])
        (fun x hx => by simp [ExprsAt.handles, hx]) (fun x hx => by simp [ExprsAt.globals, hx])
theorem ItemsAt.inside : {Γ : List Ty} → {t : Ty} → (es : Items G Γ t) → ∀ c ∈ ItemsAt.sites D es,
    Inside D (ItemsAt.sites D es) (ItemsAt.handles es) (ItemsAt.globals es) c
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons e es, c, h => by
    simp only [ItemsAt.sites] at h
    rcases List.mem_append.1 h with h | h
    · exact (ExprAt.inside e c h).mono (fun x hx => by simp [ItemsAt.sites, hx])
        (fun x hx => by simp [ItemsAt.handles, hx]) (fun x hx => by simp [ItemsAt.globals, hx])
    · exact (ItemsAt.inside es c h).mono (fun x hx => by simp [ItemsAt.sites, hx])
        (fun x hx => by simp [ItemsAt.handles, hx]) (fun x hx => by simp [ItemsAt.globals, hx])
theorem PatchAt.inside : {Γ ts : List Ty} → (p : Patch G Γ ts) → ∀ c ∈ PatchAt.sites D p,
    Inside D (PatchAt.sites D p) (PatchAt.handles p) (PatchAt.globals p) c
  | _, _, .nil, _, h => nomatch h
  | _, _, .keep rest, c, h => (PatchAt.inside rest c (by simpa [PatchAt.sites] using h)).mono (fun x hx => by simpa [PatchAt.sites] using hx)
      (fun x hx => by simpa [PatchAt.handles] using hx) (fun x hx => by simpa [PatchAt.globals] using hx)
  | _, _, .set e rest, c, h => by
    simp only [PatchAt.sites] at h
    rcases List.mem_append.1 h with h | h
    · exact (ExprAt.inside e c h).mono (fun x hx => by simp [PatchAt.sites, hx])
        (fun x hx => by simp [PatchAt.handles, hx]) (fun x hx => by simp [PatchAt.globals, hx])
    · exact (PatchAt.inside rest c h).mono (fun x hx => by simp [PatchAt.sites, hx])
        (fun x hx => by simp [PatchAt.handles, hx]) (fun x hx => by simp [PatchAt.globals, hx])
theorem ClausesAt.inside : {Γ : List Ty} → {t r : Ty} → {sh : List Shape} → {ne : Bool} → (cs : Clauses G Γ t r sh ne) →
    ∀ c ∈ ClausesAt.sites D cs, Inside D (ClausesAt.sites D cs) (ClausesAt.handles cs) (ClausesAt.globals cs) c
  | _, _, _, _, _, .nil, _, h => nomatch h
  | _, _, _, _, _, .cons _ body rest, c, h => by
    simp only [ClausesAt.sites] at h
    rcases List.mem_append.1 h with h | h
    · exact (ExprAt.inside body c h).mono (fun x hx => by simp [ClausesAt.sites, hx])
        (fun x hx => by simp [ClausesAt.handles, hx]) (fun x hx => by simp [ClausesAt.globals, hx])
    · exact (ClausesAt.inside rest c h).mono (fun x hx => by simp [ClausesAt.sites, hx])
        (fun x hx => by simp [ClausesAt.handles, hx]) (fun x hx => by simp [ClausesAt.globals, hx])
  | _, _, _, _, _, .guarded _ g body rest, c, h => by
    simp only [ClausesAt.sites] at h
    rcases List.mem_append.1 h with h | h
    rcases List.mem_append.1 h with h | h
    · exact (ExprAt.inside g c h).mono (fun x hx => by simp [ClausesAt.sites, hx])
        (fun x hx => by simp [ClausesAt.handles, hx]) (fun x hx => by simp [ClausesAt.globals, hx])
    · exact (ExprAt.inside body c h).mono (fun x hx => by simp [ClausesAt.sites, hx])
        (fun x hx => by simp [ClausesAt.handles, hx]) (fun x hx => by simp [ClausesAt.globals, hx])
    · exact (ClausesAt.inside rest c h).mono (fun x hx => by simp [ClausesAt.sites, hx])
        (fun x hx => by simp [ClausesAt.handles, hx]) (fun x hx => by simp [ClausesAt.globals, hx])
end
end

/-- What `f` collects of a site's body is among what it collects of the expression that writes it: true of the sites
and of the handles (`ExprAt.inside`). -/
def Nested {α : Type} (f : Collect α) : Prop :=
  ∀ {G Γ : List Ty} {t : Ty} (D : Defs G) (e : Expr G Γ t), ∀ s ∈ ExprAt.sites D e, ∀ y ∈ f s.source.defs s.source.body,
    y ∈ f D e

theorem nested_sites : Nested sitesC := fun D e s hs y hy =>
  (ExprAt.inside D e s hs).1 y hy

theorem nested_handles : Nested handlesC := fun D e s hs y hy =>
  (ExprAt.inside D e s hs).2.1 y hy

theorem inside_defs {G Γ : List Ty} {t : Ty} {D : Defs G} {e : Expr G Γ t} {s : AnySite} (hs : s ∈ ExprAt.sites D e) :
    s.source.G = G ∧ HEq s.source.defs D := (ExprAt.inside D e s hs).2.2.2

/-- What a site that a global's value holds uses is among what that global uses. -/
theorem Defs.usesAt_closed {α : Type} {f : Collect α} (hf : Nested f) : {G : List Ty} → (D : Defs G) → (i : Nat) →
    ∀ s ∈ D.usesAt sitesC i, ∀ y ∈ s.source.body.uses f s.source.defs, y ∈ D.usesAt f i
  | [], .nil, _, s, hs, _, _ => by simp [Defs.usesAt, Defs.uses] at hs
  | _ :: _, .snoc defs _ body, 0, s, hs, y, hy => by
    simp only [Defs.usesAt, Defs.uses, List.getD_cons_zero, ExprAt.usesWith, sitesC, List.mem_append,
      List.mem_flatMap] at hs ⊢
    rcases hs with hs | ⟨j, hj, hs⟩
    · obtain ⟨hG, hD⟩ := inside_defs hs
      obtain ⟨Γ', t', ⟨site, G', D', hΓ', b⟩⟩ := s
      simp only at hG hD hy ⊢
      subst hG
      obtain rfl := eq_of_heq hD
      simp only [ExprAt.uses, ExprAt.usesWith, List.mem_append, List.mem_flatMap] at hy
      rcases hy with hy | ⟨k, hk, hy⟩
      · exact .inl (hf D' body _ hs y hy)
      · exact .inr ⟨k, (ExprAt.inside D' body _ hs).2.2.1 k hk, hy⟩
    · exact .inr ⟨j, hj, Defs.usesAt_closed hf defs j s hs y hy⟩
  | _ :: _, .snoc defs _ _, i + 1, s, hs, y, hy => by
    simp only [Defs.usesAt, Defs.uses, List.getD_cons_succ] at hs ⊢
    exact Defs.usesAt_closed hf defs i s hs y hy

/-- What a site an expression uses uses is among what the expression uses. -/
theorem ExprAt.uses_closed {α : Type} {f : Collect α} (hf : Nested f) {G Γ : List Ty} {t : Ty} {D : Defs G}
    {e : Expr G Γ t} {s : AnySite} (hs : s ∈ e.uses sitesC D) : ∀ y ∈ s.source.body.uses f s.source.defs, y ∈ e.uses f D := by
  intro y hy
  simp only [ExprAt.uses, ExprAt.usesWith, sitesC, List.mem_append, List.mem_flatMap] at hs ⊢
  rcases hs with hs | ⟨j, hj, hs⟩
  · obtain ⟨hG, hD⟩ := inside_defs hs
    obtain ⟨Γ', t', ⟨site, G', D', hΓ', b⟩⟩ := s
    simp only at hG hD hy ⊢
    subst hG
    obtain rfl := eq_of_heq hD
    simp only [ExprAt.uses, ExprAt.usesWith, List.mem_append, List.mem_flatMap] at hy
    rcases hy with hy | ⟨k, hk, hy⟩
    · exact .inl (hf D' e _ hs y hy)
    · exact .inr ⟨k, (ExprAt.inside D' e _ hs).2.2.1 k hk, hy⟩
  · exact .inr ⟨j, hj, Defs.usesAt_closed hf D j s hs y hy⟩

/-- A kept function of any type. -/
abbrev AnyClosure := (t : Ty) × Closure t

abbrev Closure.any {t : Ty} (f : Closure t) : AnyClosure := ⟨t, f⟩

/-- What `c` collects of a kept function's source and of every global it reads, transitively: the kept functions its
values can hold (`sitesC`), the handles it makes (`handlesC`) or the sends it runs (`sendsC`). -/
def Closure.uses {α : Type} (c : Collect α) {t : Ty} (f : Closure t) : List α := f.source.body.uses c f.source.defs

/-- Each function a step of the service runs, each response function a run's goal applies and each bound's
function: every kept function of the service (`rootFuns_eq`). A site such a function uses (a pending
request's `on_answer`, an own command's) uses no more (`ExprAt.uses_closed`), so these are all the codes a script
meets. -/
def rootFuns (v : ServiceV) : List AnyClosure :=
  [v.apply.any, v.invariants.any] ++
    v.commands.flatMap (fun x => [x.accepts.any, x.decide.any, x.ensures.any]) ++
    v.queries.flatMap (fun q => [q.accepts.any, q.resolve.any]) ++
    v.machines.flatMap (fun m =>
      [m.instances.any, m.on.any] ++ m.timers.toList.map (·.due.any) ++ [m.invariants.any, m.effect.any]) ++
    v.reactions.map (·.react.any) ++ v.subscribes.map (·.wrap.any) ++
    v.responses.flatMap (fun r => [r.after.any, r.then_.any, r.deadline.any])

/-- Every kept function of a service, by field. Each structure is matched whole, so a field added to one of them stops
this from compiling until it is listed or matched as `_`; `rootFuns_eq` then holds only once `rootFuns` reads it too.
`_` marks a field that holds no function a script runs: data, names and types; `declared` holds the externals'
declarations, whose functions a step reaches through the program's sites; `scenarios` run in `test` alone. -/
def keptFuns : ServiceV → List AnyClosure
  | ⟨⟨_name, _records, _event, _caller, _init, apply, subscribes, declares, machines, reactions, invariants, responses,
      _cascade, _scenarios⟩, _declared⟩ =>
    [apply.any, invariants.any] ++
      (declares.filterMap DeclaredV.command?).flatMap (fun (⟨_name, _input, _rejection, _callers, accepts, decide, ensures⟩ : CommandV _records _event _caller) =>
        [accepts.any, decide.any, ensures.any]) ++
      (declares.filterMap DeclaredV.query?).flatMap (fun (⟨_name, _input, _output, _callers, accepts, resolve⟩ : QueryV _records _caller) =>
        [accepts.any, resolve.any]) ++
      machines.flatMap (fun (⟨_name, _key, _state, instances, _initial, on, timer, effect, invariants⟩ :
          MachineV _records _event) =>
        [instances.any, on.any] ++ timer.toList.map (fun (⟨due, _firing⟩ : TimersV _ _ _) => due.any) ++
          [invariants.any, effect.any]) ++
      reactions.map (fun (⟨_name, react⟩ : ReactionV _records _event) => react.any) ++
      subscribes.map (fun (⟨⟨_name, _sourceEvent, wrap⟩, _source⟩ : SubscriptionV _event) => wrap.any) ++
      responses.flatMap (fun (⟨_name, after, then_, _within, deadline⟩ : ResponseV _records _event) =>
        [after.any, then_.any, deadline.any])

/-- `rootFuns` reads every kept function of the service. -/
theorem rootFuns_eq (v : ServiceV) : rootFuns v = keptFuns v := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩ := v
  rfl

/-- The handles of `H` a send can make. -/
def SendSite.handlesIn (w : SendSite) (H : List HandleSite) : List HandleSite :=
  match w.handles with
  | some hs => hs
  | none => H

/-- The sends a function of the step can run: its own, and those of each kept function it uses that an answer or an
own command's result can reach: one whose function is data, as an `on_answer` is. -/
def rootSends (r : AnyClosure) : List SendSite :=
  r.2.uses sendsC ++ (dataSites (r.2.uses sitesC)).flatMap fun s => s.2.2.body.uses sendsC s.2.2.defs

/-- The handles the service's own sends can name: each send's own, or for a send whose handle is no global called in
place, every handle of the function it is in. Every own effect of the service names one of these. -/
def ServiceV.sentHandles (v : ServiceV) : List HandleSite :=
  (rootFuns v).flatMap fun r =>
    let hs := r.2.uses handlesC
    (rootSends r).flatMap (·.handlesIn hs)

/-- The handles the service's own sends name for certain: each send whose handle is a global called in place that
makes exactly one handle. -/
def ServiceV.definiteSends (v : ServiceV) : List HandleSite :=
  (rootFuns v).flatMap fun r => (rootSends r).filterMap fun w => match w.handles with
    | some [h] => some h
    | _ => none

/-- Whether a handle names the command, by the name and types an own effect of it carries. -/
def _root_.Tazuna.Ir.CommandV.namedBy {r e c : Ty} (x : CommandV r e c) (h : HandleSite) : Bool :=
  match h with
  | .command n _ _ _ i j => n == some x.name && (Ty.same i x.input).isSome && (Ty.same j x.rejection).isSome
  | _ => false

/-- Whether a handle names the query, by the name and types an own effect of it carries. -/
def _root_.Tazuna.Ir.QueryV.namedBy {r c : Ty} (x : QueryV r c) (h : HandleSite) : Bool :=
  match h with
  | .query n _ _ i o => n == some x.name && (Ty.same i x.input).isSome && (Ty.same o x.output).isSome
  | _ => false

/-- The findings of `Illegal.callers` for a service: `Own` listed exactly when one of its sends may name the request,
read on `sentHandles` (every handle a send may name, so a request it lacks is never sent) and `definiteSends` (the
handles a send names for certain). -/
def ServiceV.callerRules (v : ServiceV) : List Finding :=
  let rule (kind name : String) (callers : List (Ty.origin v.caller).den0) (named : HandleSite → Bool) :=
    let own := callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 Step.own)
    if callers.isEmpty then
      [(Finding.of .callers s!"{v.name}.{name}: callers is empty, so nothing may run the {kind}; list Outside for each outside caller that may send it, and Own if the service sends it")]
    else if own && !v.sentHandles.any named then
      [(Finding.of .callers s!"{v.name}.{name} lists Own, but nothing in {v.name} sends it; remove Own")]
    else if !own && v.definiteSends.any named then
      [(Finding.of .callers s!"{v.name} sends the {kind} {name}, whose callers lack Own; add Own to its callers")]
    else []
  v.commands.flatMap (fun x => rule "command" x.name x.callers x.namedBy) ++
    v.queries.flatMap fun q => rule "query" q.name q.callers q.namedBy

end Tazuna.Ir
