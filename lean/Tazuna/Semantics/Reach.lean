import Tazuna.Semantics.Sites
import Tazuna.Semantics.Eval
import Tazuna.Semantics.Rename

namespace Tazuna.Ir

variable {T : List TypeDecl}

/-- No two sites share a global instance and an ordinal there, the id's parts that name it (its digest is its
content). The elaborator names each site by the global instance that holds it and its rank there, and `check` refuses
a program where two coincide. -/
def SitesUnique (P : List (AnySite T)) : Prop := (P.map fun a => (a.source.site.global, a.source.site.ordinal)).Nodup

instance (P : List (AnySite T)) : Decidable (SitesUnique P) := inferInstanceAs (Decidable (List.Nodup _))

theorem site_eq_named {P : List (AnySite T)} (hP : SitesUnique P) {a b : AnySite T} (ha : a ∈ P) (hb : b ∈ P)
    (hg : a.source.site.global = b.source.site.global) (ho : a.source.site.ordinal = b.source.site.ordinal) : a = b :=
  nodup_map_inj hP ha hb (by rw [hg, ho])

theorem site_eq {P : List (AnySite T)} (hP : SitesUnique P) {a b : AnySite T} (ha : a ∈ P) (hb : b ∈ P)
    (h : a.source.site = b.source.site) : a = b :=
  site_eq_named hP ha hb (by rw [h]) (by rw [h])

section
variable (P : List (AnySite T))

structure RequestFun.Reach {ps : List Ty} {r : Ty} (f : RequestFun T ps r) : Prop where
  site : f.asSite ∈ P
  used : ∀ s ∈ f.uses sitesC, s ∈ P

/-- An own request's `on_response` is a record of `P`, and its payload is comparable, so the order terms that tell two
queues apart read it whole. -/
def OwnRequestV.Reach {e : Ty} : OwnRequestV T e → Prop
  | .command _ payload _ _ onResponse | .query _ payload _ _ onResponse => onResponse.asSite ∈ P ∧ payload.comparable = true

def RequestV.Reach {e : Ty} : RequestV T e → Prop
  | .external r => r.onResponse.asSite ∈ P ∧ (∀ f ∈ r.ensures.get?, f.asSite ∈ P) ∧ r.payload.isStructureFree = true
  | .own o => o.Reach P

def RuleV.Reach {t : Ty} (rs : List (RuleV T t)) : Prop := ∀ x ∈ rs, x.holds.asSite ∈ P

structure CommandEntry.Reach {d e : Ty} {s : Side} (x : CommandEntry T d e s) : Prop where
  validates : RuleV.Reach P x.validates
  decide : x.decide.asSite ∈ P
  ensures : RuleV.Reach P x.ensures

structure QueryEntry.Reach {d : Ty} {s : Side} (x : QueryEntry T d s) : Prop where
  validates : RuleV.Reach P x.validates
  resolve : x.resolve.asSite ∈ P

def DeclaredV.Reach {d e c : Ty} : DeclaredV T d e c → Prop
  | .command x => x.Reach P
  | .query x => x.Reach P
  | .ownCommand x => x.Reach P
  | .ownQuery x => x.Reach P
  | .externalCommand .. | .externalQuery .. | .topic .. => True

def TimersV.Reach {k s d : Ty} (x : Option (TimersV T k s d)) : Prop := ∀ t ∈ x, t.due.asSite ∈ P

structure MachineV.Reach {d e : Ty} (m : MachineV T d e) : Prop where
  entry : m.entry.Reach P
  instances : m.instances.asSite ∈ P
  on : m.on.asSite ∈ P
  timer : TimersV.Reach P m.timers
  invariants : RuleV.Reach P m.invariants

def ReactionV.Reach {d e : Ty} (x : ReactionV T d e) : Prop := x.react.Reach P

structure DeadlineV.Reach {N : Type} {d e : Ty} (x : DeadlineV T N d e) : Prop where
  after : x.after.asSite ∈ P
  then_ : x.then_.asSite ∈ P
  at_ : x.at_.asSite ∈ P

structure ServiceOf.Reach {Sub : Ty → Type} {N : Type} (sub : ∀ {e : Ty}, Sub e → SubscriptionDecl T e) (v : ServiceOf T Sub N) :
    Prop where
  machines : ∀ m ∈ v.machines, m.Reach P
  reactions : ∀ x ∈ v.reactions, x.Reach P
  apply : v.apply.asSite ∈ P
  invariants : RuleV.Reach P v.invariants
  commands : ∀ x ∈ v.commands, x.Reach P
  queries : ∀ x ∈ v.queries, x.Reach P
  ownCommands : ∀ x ∈ v.ownCommands, x.Reach P
  ownQueries : ∀ x ∈ v.ownQueries, x.Reach P
  subscriptions : ∀ x ∈ v.subscriptions, (sub x).wrap.asSite ∈ P
  deadlines : ∀ r ∈ v.deadlines, r.Reach P

abbrev ServiceDecl.Reach (v : ServiceDecl T) : Prop := ServiceOf.Reach P (fun s => s) v

abbrev ServiceIn.Reach {O N : Type} (v : ServiceIn T O N) : Prop := ServiceOf.Reach P (·.toSubscriptionDecl) v.toServiceOf

def CollectionV.Reach {d : Ty} : CollectionV T d → Prop
  | .table _ _ f | .bag _ f | .list _ f => f.asSite ∈ P
  | .instances .. => True

theorem BoundV.ofField_reach {d : Ty} {most : Int} {place : SpecPlace} : {c : Ty} → {f : Fun T (Ty.fn [d] c)} →
    f.asSite ∈ P → ∀ b ∈ (BoundV.ofField most place c f).getRight?, b.of.Reach P := by
  intro c f hf b hb
  cases c <;> simp only [BoundV.ofField, Sum.getRight?_inl, Sum.getRight?_inr, Option.mem_def, reduceCtorEq,
    Option.some.injEq] at hb <;> subst hb <;> exact hf

def Ty.listItems {t : Ty} (xs : (Ty.list t).den T) : List (t.den T) := xs
def Ty.bagItems {t : Ty} (xs : (Ty.bag t).den T) : List (t.den T) := xs

def Ty.entries {k v : Ty} (x : (Ty.table k v).den T) : List (k.den T × v.den T) := x.1

/-- `Reach` of a value of a `tazuna` type: the records of `P` its kept functions name. Apart from `Reach`, as no
case walks a value of another type. -/
def DslReach : (k : Dsl) → (a : List Ty) → (Ty.dsl k a).den T → Prop
  | .closure, [t], f => (f : Fun T t).asSite ∈ P
  | .externalQuery, [_, _], x => x.2.asSite ∈ P
  | .rule, [_], x => (x : RuleV T _).holds.asSite ∈ P
  | .request, [_], x => RequestV.Reach P x
  | .requestClosure, [.fn _ _], f => RequestFun.Reach P f
  | .command, [_, _, _, _, _], x => CommandEntry.Reach P x.1
  | .query, [_, _, _, _], x => QueryEntry.Reach P x.1
  | .ownCommand, [_, _, _, _], x => CommandEntry.Reach P x.1
  | .ownQuery, [_, _, _], x => QueryEntry.Reach P x.1
  | .declared, [_, _, _], d => DeclaredV.Reach P d
  | .subscription, [_], x => (x : SubscriptionDecl T _).wrap.asSite ∈ P
  | .deadline, [_, _], r => DeadlineV.Reach P r
  | .bound, [_], x => ∀ c ∈ (x : SpecPlace ⊕ BoundV T Int _).getRight?, c.of.Reach P
  | .bounds, [_], x => ∀ c ∈ (x : Int × List (SpecPlace ⊕ BoundV T Int _) × SpecPlace).2.1.filterMap Sum.getRight?, c.of.Reach P
  | .scope, _, sc => ∀ x ∈ (sc : ScopeV T Int).except, x.of.Reach P
  | .model, _, m => ∀ sc ∈ (m : ModelV T Int).scopes, ∀ x ∈ sc.except, x.of.Reach P
  | .machine, [_, _], m => MachineV.Reach P m
  | .timers, [_, _, _], x => TimersV.Reach P x
  | .reaction, [_, _], x => ReactionV.Reach P x
  | .service, [_], v => ServiceDecl.Reach P v.1
  | .anyService, _, v => ServiceDecl.Reach P v
  | .spec, _, s => ∀ v ∈ (s : UnresolvedSpec T).services, ServiceIn.Reach P v
  | _, _, _ => True

mutual
/-- Every kept function the value holds, or a function returns at arguments that reach only `P`, is a record of
`P`. -/
def Reach : (t : Ty) → t.den T → Prop
  | .int, _ | .str, _ | .param _, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => True
  | .list t, xs => ∀ x ∈ Ty.listItems xs, Reach t x
  | .bag t, xs => ∀ x ∈ Ty.bagItems xs, Reach t x
  | .table k v, x => ∀ e ∈ Ty.entries x, Reach k e.1 ∧ Reach v e.2
  | .tuple ts, x => Reaches ts x
  | .adt _ _ vs, x => ReachAlts vs x
  | .fn ps r, f => ∀ xs, Reaches ps xs → Reach r (f xs)
  | .dsl k a, x => DslReach P k a x
def Reaches : (ts : List Ty) → Ty.dens T ts → Prop
  | [], _ => True
  | t :: ts, (x, xs) => Reach t x ∧ Reaches ts xs
def ReachAlts : (vs : List (Alt Ty)) → Ty.alts T vs → Prop
  | [], e => nomatch e
  | ⟨_, fs⟩ :: _, .inl x => ReachFields fs x
  | _ :: vs, .inr y => ReachAlts vs y
def ReachFields : (ts : List (Field Ty)) → Ty.fdens T ts → Prop
  | [], _ => True
  | ⟨_, t⟩ :: ts, (x, xs) => Reach t x ∧ ReachFields ts xs
end

theorem ReachFields_iff : (fs : List (Field Ty)) → (x : Ty.fdens T fs) →
    (ReachFields P fs x ↔ Reaches P (fs.map Field.ty) (Fields.toDens x))
  | [], _ => Iff.rfl
  | ⟨_, _⟩ :: fs, (_, xs) => and_congr Iff.rfl (ReachFields_iff fs xs)


mutual
theorem reach_isStructureFree : (t : Ty) → t.isStructureFree = true → (x : t.den T) → Reach P t x
  | .int, _, _ | .str, _, _ | .param _, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => trivial
  | .list t, h, xs => fun x _ => reach_isStructureFree t (by simpa [Ty.isStructureFree] using h) x
  | .bag t, h, xs => fun x _ => reach_isStructureFree t (by simpa [Ty.isStructureFree] using h) x
  | .table k v, h, x => by
    simp only [Ty.isStructureFree, Bool.and_eq_true] at h
    exact fun e _ => ⟨reach_isStructureFree k h.1 e.1, reach_isStructureFree v h.2 e.2⟩
  | .tuple ts, h, x => reaches_isStructureFree ts (by simpa [Ty.isStructureFree] using h) x
  | .adt _ _ vs, h, x => reachAlts_isStructureFree vs (by simpa [Ty.isStructureFree] using h) x
  | .fn ps r, h, f => by
    simp only [Ty.isStructureFree, Bool.and_eq_true] at h
    exact fun xs _ => reach_isStructureFree r h.2 (f xs)
  | .dsl k a, h, x => by
    simp only [Ty.isStructureFree, beq_iff_eq] at h
    subst h
    simp [Reach, DslReach]
theorem reaches_isStructureFree : (ts : List Ty) → Ty.isStructureFrees ts = true → (xs : Ty.dens T ts) → Reaches P ts xs
  | [], _, _ => trivial
  | t :: ts, h, (x, xs) => by
    simp only [Ty.isStructureFrees, Bool.and_eq_true] at h
    exact ⟨reach_isStructureFree t h.1 x, reaches_isStructureFree ts h.2 xs⟩
theorem reachAlts_isStructureFree : (vs : List (Alt Ty)) → Ty.isStructureFreess vs = true → (x : Ty.alts T vs) → ReachAlts P vs x
  | [], _, e => nomatch e
  | ⟨_, fs⟩ :: _, h, .inl x => by
    simp only [Ty.isStructureFreess, Bool.and_eq_true] at h
    exact reachFields_isStructureFree fs h.1 x
  | _ :: vs, h, .inr y => by
    simp only [Ty.isStructureFreess, Bool.and_eq_true] at h
    exact reachAlts_isStructureFree vs h.2 y
theorem reachFields_isStructureFree : (fs : List (Field Ty)) → Ty.isStructureFreeFields fs = true → (xs : Ty.fdens T fs) → ReachFields P fs xs
  | [], _, _ => trivial
  | ⟨_, t⟩ :: fs, h, (x, xs) => by
    simp only [Ty.isStructureFreeFields, Bool.and_eq_true] at h
    exact ⟨reach_isStructureFree t h.1 x, reachFields_isStructureFree fs h.2 xs⟩
end


theorem Var.reach : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → (ρ : Ty.dens T Γ) → Reaches P Γ ρ → Reach P t (v.get ρ)
  | _ :: _, _, .here, (_, _), h => h.1
  | _ :: _, _, .there v, (_, _), h => Var.reach v _ h.2

theorem Dens.reach_append : {a b : List Ty} → (xs : Ty.dens T a) → (ys : Ty.dens T b) → Reaches P a xs → Reaches P b ys →
    Reaches P (a ++ b) (Dens.append xs ys)
  | [], _, (), _, _, h => h
  | _ :: _, _, (_, xs), ys, h, h' => ⟨h.1, Dens.reach_append xs ys h.2 h'⟩

theorem Dens.reach_get : {ts : List Ty} → (xs : Ty.dens T ts) → (k : Fin ts.length) → Reaches P ts xs →
    Reach P (ts.get k) (Dens.get xs k)
  | _ :: _, (_, _), ⟨0, _⟩, h => h.1
  | _ :: _, (_, xs), ⟨k + 1, hk⟩, h => Dens.reach_get xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ h.2

theorem Dens.reach_field : {ts : List Ty} → {t : Ty} → (xs : Ty.dens T ts) → (k : Nat) → (hk : ts[k]? = some t) →
    Reaches P ts xs → Reach P t (Dens.field xs k hk)
  | [], _, _, _, hk, _ => nomatch hk
  | u :: _, t, (x, _), 0, hk, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; exact h.1
  | _ :: _, _, (_, xs), k + 1, hk, h => Dens.reach_field xs k _ h.2

theorem Alts.reach_inj : {vs : List (Alt Ty)} → (v : Fin vs.length) → (x : Ty.dens T (vs.get v).tys) →
    Reaches P (vs.get v).tys x → ReachAlts P vs (Alts.inj v x)
  | ⟨_, fs⟩ :: _, ⟨0, _⟩, x, h => by
    show ReachFields P fs _
    rw [ReachFields_iff]; erw [Fields.toDens_ofDens]; exact h
  | _ :: _, ⟨k + 1, hk⟩, x, h => Alts.reach_inj (vs := _) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x h

theorem Alts.reach_view : {vs : List (Alt Ty)} → (x : Ty.alts T vs) → ReachAlts P vs x →
    Reaches P (vs.get (Alts.view x).1).tys (Alts.view x).2
  | [], e, _ => nomatch e
  | _ :: _, .inl _, h => (ReachFields_iff P _ _).1 h
  | _ :: _, .inr y, h => Alts.reach_view y h

theorem Alts.reach_proj : {vs : List (Alt Ty)} → (x : Ty.alts T vs) → (v : Fin vs.length) → {y : Ty.dens T (vs.get v).tys} →
    Alts.proj x v = some y → ReachAlts P vs x → Reaches P (vs.get v).tys y
  | _ :: _, .inl _, ⟨0, _⟩, _, hp, h => by
    simp only [Alts.proj, Option.some.injEq] at hp; subst hp; exact (ReachFields_iff P _ _).1 h
  | _ :: _, .inr y, ⟨k + 1, hk⟩, _, hp, h => Alts.reach_proj y ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hp h
  | _ :: _, .inl _, ⟨_ + 1, _⟩, _, hp, _ => by cases hp
  | _ :: _, .inr _, ⟨0, _⟩, _, hp, _ => by cases hp

mutual
theorem Pat.reach_match {t : Ty} {Δ : List Ty} : (p : Pat T t Δ) → (x : t.den T) → {δ : Ty.dens T Δ} → p.match x = some δ →
    Reach P t x → Reaches P Δ δ
  | .wild, _, _, _, _ => trivial
  | .bind, _, _, hm, h => by cases hm; exact ⟨h, trivial⟩
  | .int _, _, _, _, _ | .str _, _, _, _, _ | .bool _, _, _, _, _ => trivial
  | .tuple ps, x, _, hm, h => Pats.reach_match ps x hm h
  | .ctor v ps, x, _, hm, h => by
    simp only [Pat.match, Option.bind_eq_some_iff] at hm
    obtain ⟨y, hy, hm⟩ := hm
    exact Pats.reach_match ps y hm (Alts.reach_proj P x v hy h)
  | .as p, x, _, hm, h => by
    simp only [Pat.match, Option.map_eq_some_iff] at hm
    obtain ⟨δ, hδ, rfl⟩ := hm
    exact Dens.reach_append P (b := [t]) δ (x, ()) (Pat.reach_match p x hδ h) ⟨h, trivial⟩
theorem Pats.reach_match {ts : List Ty} {Δ : List Ty} : (ps : Pats T ts Δ) → (xs : Ty.dens T ts) → {δ : Ty.dens T Δ} →
    Pats.match ps xs = some δ → Reaches P ts xs → Reaches P Δ δ
  | .nil, (), _, _, _ => trivial
  | .cons p ps, (x, xs), _, hm, h => by
    simp only [Pats.match, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := hm
    exact Dens.reach_append P a b (Pat.reach_match p x ha h.1) (Pats.reach_match ps xs hb h.2)
end

theorem reach_fn_isStructureFree {ps : List Ty} {r : Ty} (hr : r.isStructureFree = true) (f : (Ty.fn ps r).den T) : Reach P (.fn ps r) f :=
  fun xs _ => reach_isStructureFree P r hr (f xs)

theorem lookupBy_mem {κ ν : Type} (f : κ → κ → Bool) (k : κ) : (xs : List (κ × ν)) → {v : ν} → lookupBy f k xs = some v →
    ∃ e ∈ xs, e.2 = v
  | [], _, h => by cases h
  | (k', w) :: rest, v, h => by
    simp only [lookupBy] at h
    split at h
    · cases h; exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨e, he, rfl⟩ := lookupBy_mem f k rest h; exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩

theorem pick_mem {α : Type} (wins : Int → Int → Bool) (key : α → Int) (xs : List α) {w : α}
    (h : Builtin.pick wins key xs = .ok w) : w ∈ xs := by
  unfold Builtin.pick at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i hf; cases h
      have hm : w ∈ [w] := List.mem_singleton_self w
      rw [← hf] at hm
      exact (List.mem_filter.1 hm).1
    · cases h

theorem reach_insert {k v : Ty} (key : k.den T) (val : v.den T) (t : (Ty.table k v).den T) (hk : Reach P k key)
    (hv : Reach P v val) (ht : ∀ e ∈ Ty.entries t, Reach P k e.1 ∧ Reach P v e.2) :
    ∀ e ∈ Ty.entries (Builtin.tableInsert key val t), Reach P k e.1 ∧ Reach P v e.2 := by
  intro e he
  simp only [Ty.entries, Builtin.tableInsert, Builtin.tableRemove, List.mem_append, List.mem_filter,
    List.mem_singleton] at he
  rcases he with ⟨he, -⟩ | rfl
  · exact ht e he
  · exact ⟨hk, hv⟩

theorem foldl_inv {α β : Type} (Q : β → Prop) (R : α → Prop) (f : β → α → β) (hf : ∀ b a, Q b → R a → Q (f b a)) :
    (xs : List α) → (b : β) → (∀ a ∈ xs, R a) → Q b → Q (xs.foldl f b)
  | [], _, _, hb => hb
  | a :: xs, b, hx, hb => foldl_inv Q R f hf xs (f b a) (fun a' h => hx a' (List.mem_cons_of_mem _ h))
      (hf b a hb (hx a List.mem_cons_self))

theorem Prim.reach (p : Prim) (pl : PrimAt p) (args : List Ty) (h : p.ok args = true) : Reach P (p.ty.inst args) (p.den T pl args h) := by
  cases p
  all_goals simp only [Prim.ty, Prim.sig, List.map, Ty.inst, Ty.insts]
  all_goals first
    | exact reach_fn_isStructureFree P rfl _
    | (simp only [Reach, DslReach, DeclaredV.Reach]; intro _ _; trivial)
    | skip
  case bagFromList => exact fun ⟨xs, ()⟩ hx => hx.1
  case bagInsert =>
    rintro ⟨xs, x, ⟨⟩⟩ ⟨hb, hx, -⟩ y hy
    cases hy with
    | head => exact hx
    | tail _ hy => exact hb y hy
  case bagFilter =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, -, -⟩ y hy
    exact hb y (List.mem_filter.1 hy).1
  case bagMap =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, hf, -⟩ y hy
    change y ∈ List.map (fun x => f (x, ())) xs at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hf (x, ()) ⟨hb x hx, trivial⟩
  case bagMinBy | bagMaxBy =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, -, -⟩
    change ReachAlts P _ (Ty.ofPick (Builtin.pick _ (fun x => f (x, ())) xs))
    cases hp : Builtin.pick _ (fun x => f (x, ())) xs with
    | ok w => exact ⟨hb w (pick_mem _ _ _ hp), trivial⟩
    | error b => cases b <;> exact ⟨reach_isStructureFree P _ rfl _, trivial⟩
  case tableNew => intro _ _ e he; cases he
  case tableFromList =>
    rintro ⟨pairs, ⟨⟩⟩ ⟨hp, -⟩
    dsimp only [Prim.den]
    refine foldl_inv (fun t => ∀ e ∈ Ty.entries t, Reach P _ e.1 ∧ Reach P _ e.2) (Reaches P [_, _]) _ ?_ pairs _ hp
      (fun e he => by cases he)
    rintro t ⟨k, v, ⟨⟩⟩ ht hkv
    exact reach_insert P k v t hkv.1 hkv.2.1 ht
  case tableInsert =>
    rintro ⟨t, k, v, ⟨⟩⟩ ⟨ht, hk, hv, -⟩
    exact reach_insert P k v t hk hv ht
  case tableRemove =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩ e he
    exact ht e (List.mem_filter.1 he).1
  case tableGet =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩
    change ReachAlts P _ (match lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
      | .some v => Ty.ok (e := Ty.nil) v | .none => Ty.error (e := Ty.nil) (.inl ()))
    cases hl : lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
    | some v =>
      obtain ⟨e, he, rfl⟩ := lookupBy_mem _ _ _ hl
      exact ⟨(ht e he).2, trivial⟩
    | none => exact ⟨trivial, trivial⟩
  case tableKeys =>
    rintro ⟨t, ⟨⟩⟩ ⟨ht, -⟩ y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact (ht e he).1
  case tableValues =>
    rintro ⟨t, ⟨⟩⟩ ⟨ht, -⟩ y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact (ht e he).2
  case tableFilter =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨ht, -, -⟩ e he
    exact ht e (List.mem_filter.1 he).1
  case tableMap =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨ht, hf, -⟩ e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact ⟨(ht e' he').1, hf (e'.1, e'.2, ()) ⟨(ht e' he').1, (ht e' he').2, trivial⟩⟩
  case require =>
    rintro ⟨b, rej, next, ⟨⟩⟩ ⟨-, hr, hn, -⟩
    dsimp only [Prim.den]
    have key : ∀ c : Bool, Reach P (Ty.inst args ((Ty.param 0).result (Ty.param 1)))
        (if c = true then next () else Ty.error rej) := fun c => by
      cases c
      · exact ⟨hr, trivial⟩
      · exact hn () trivial
    exact key _
  case tableLookup =>
    rintro ⟨t, k, rej, next, ⟨⟩⟩ ⟨ht, -, hr, hn, -⟩
    change ReachAlts P _ (match lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with | .some v => next (v, ()) | .none => Ty.error rej)
    cases hl : lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
    | some v =>
      obtain ⟨e, he, rfl⟩ := lookupBy_mem _ _ _ hl
      exact hn (e.2, ()) ⟨(ht e he).2, trivial⟩
    | none => exact ⟨hr, trivial⟩
  case machine =>
    rintro ⟨inst, init, on, tm, req, inv, ⟨⟩⟩ ⟨hi, -, ho, ht, he, hv, -⟩
    exact ⟨he, hi, ho, ht, hv⟩
  case timers =>
    rintro ⟨f, fir, ⟨⟩⟩ ⟨hf, -, -⟩ t ht
    obtain rfl := Option.some.inj ht
    exact hf
  case noTimers => intro _ _ t ht; cases ht
  case anyService => rintro ⟨v, ⟨⟩⟩ ⟨hv, -⟩; exact hv
  case reaction =>
    rintro ⟨react, ⟨⟩⟩ ⟨hr, -⟩
    exact hr
  case deadline =>
    rintro ⟨after, then_, within, at_, ⟨⟩⟩ ⟨ha, ht, -, hd, -⟩
    exact ⟨ha, ht, hd⟩
  case bound =>
    rintro ⟨f, maxItems, ⟨⟩⟩ ⟨hf, -⟩
    exact BoundV.ofField_reach P hf
  case instancesBound =>
    rintro ⟨m, maxItems, ⟨⟩⟩ - c hc
    cases hc
    trivial
  case scope =>
    rintro ⟨v, b, ex, search, ⟨⟩⟩ ⟨-, hc, -⟩
    exact hc
  case bounds =>
    rintro ⟨maxItems, except, ⟨⟩⟩ ⟨-, hc, -⟩ c hm
    obtain ⟨x, hx, hxc⟩ := List.mem_filterMap.1 hm
    exact hc x hx c hxc
  case model =>
    rintro ⟨resourceLimit, tryLimit, budgets, scopes, ⟨⟩⟩ ⟨-, -, -, hc, -⟩
    exact hc
  case rule =>
    rintro ⟨name, holds, ⟨⟩⟩ ⟨-, hh, -⟩
    exact hh
  case command =>
    rintro ⟨callers, validates, decide, ensures, ⟨⟩⟩ ⟨-, ha, hd, he, -⟩
    exact ⟨ha, hd, he⟩
  case query =>
    rintro ⟨callers, validates, resolve, ⟨⟩⟩ ⟨-, ha, hr, -⟩
    exact ⟨ha, hr⟩
  case ownCommand =>
    rintro ⟨validates, decide, ensures, ⟨⟩⟩ ⟨ha, hd, he, -⟩
    exact ⟨ha, hd, he⟩
  case ownQuery =>
    rintro ⟨validates, resolve, ⟨⟩⟩ ⟨ha, hr, -⟩
    exact ⟨ha, hr⟩
  case declareCommand | declareQuery | declareOwnCommand | declareOwnQuery =>
    rintro ⟨x, ⟨⟩⟩ ⟨hx, -⟩
    exact hx
  case subscribe =>
    rintro ⟨name, wrap, ⟨⟩⟩ ⟨-, hw, -⟩
    exact hw
  case service =>
    rintro ⟨name, initial, apply, decl, subs, ms, xs, inv, deadline, bnds, scs, ⟨⟩⟩ ⟨-, -, ha, hd, hs, hm, hx, hi, hr, hb, -⟩
    refine ⟨hm, hx, ha, hi, fun x hx' => ?_, fun x hx' => ?_, fun x hx' => ?_, fun x hx' => ?_, hs, hr⟩
    · obtain ⟨d, hdm, hdx⟩ := List.mem_filterMap.1 hx'
      have hdr := hd d hdm
      cases d <;> simp only [DeclaredV.command?, Option.some.injEq, reduceCtorEq] at hdx
      subst hdx; exact hdr
    · obtain ⟨d, hdm, hdx⟩ := List.mem_filterMap.1 hx'
      have hdr := hd d hdm
      cases d <;> simp only [DeclaredV.query?, Option.some.injEq, reduceCtorEq] at hdx
      subst hdx; exact hdr
    · obtain ⟨d, hdm, hdx⟩ := List.mem_filterMap.1 hx'
      have hdr := hd d hdm
      cases d <;> simp only [DeclaredV.ownCommand?, Option.some.injEq, reduceCtorEq] at hdx
      subst hdx; exact hdr
    · obtain ⟨d, hdm, hdx⟩ := List.mem_filterMap.1 hx'
      have hdr := hd d hdm
      cases d <;> simp only [DeclaredV.ownQuery?, Option.some.injEq, reduceCtorEq] at hdx
      subst hdx; exact hdr
  case spec =>
    rintro ⟨services, externals, ⟨⟩⟩ ⟨hs, -, -⟩ v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    have h : ServiceDecl.Reach P w := hs w hw
    refine ⟨h.machines, h.reactions, h.apply, h.invariants, h.commands, h.queries, h.ownCommands, h.ownQueries,
      fun x hx => ?_, h.deadlines⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact h.subscriptions y hy
  case externalQuery =>
    rintro ⟨ens, ⟨⟩⟩ ⟨he, -⟩
    exact he
  case requestExternalCommand =>
    rintro ⟨name, payload, oa, ⟨⟩⟩ ⟨-, -, ho, -⟩
    exact ⟨ho, (fun f hf => by cases hf), Ty.isStructureFree_inst (Prim.structureFreeOf h rfl) (.param 1) rfl⟩
  case requestExternalQuery =>
    rintro ⟨⟨name, ens⟩, payload, oa, ⟨⟩⟩ ⟨he, -, ho, -⟩
    exact ⟨ho, (fun f hf => by cases hf; exact he), Ty.isStructureFree_inst (Prim.structureFreeOf h rfl) (.param 1) rfl⟩
  case requestCommand =>
    rintro ⟨c, payload, oa, ⟨⟩⟩ ⟨-, -, ho, -⟩
    exact ⟨ho, Prim.comparableOf h rfl⟩
  case requestQuery =>
    rintro ⟨c, payload, oa, ⟨⟩⟩ ⟨-, -, ho, -⟩
    exact ⟨ho, Prim.comparableOf h rfl⟩


omit P in
theorem sub_l {α : Type} {a b : List α} {Q : α → Prop} (h : ∀ x ∈ a ++ b, Q x) : ∀ x ∈ a, Q x :=
  fun x hx => h x (List.mem_append_left _ hx)
omit P in
theorem sub_r {α : Type} {a b : List α} {Q : α → Prop} (h : ∀ x ∈ a ++ b, Q x) : ∀ x ∈ b, Q x :=
  fun x hx => h x (List.mem_append_right _ hx)

omit P in
theorem BinOp.result_isStructureFree {a b c : Ty} : BinOp a b c → c.isStructureFree = true
  | .add | .sub | .mul | .div | .mod | .lt | .le | .gt | .ge | .and | .or | .concat | .eq _ | .ne _ => rfl

section
variable {G : List Ty} (D : Defs T G) (look : {t : Ty} → Var G t → t.den T)
  (hg : ∀ {t : Ty} (v : Var G t), (∀ s ∈ D.usesAt sitesC v, s ∈ P) → Reach P t (look v))
include hg

set_option linter.unusedSectionVars false

abbrev GlobalsIn (gs : List (AnyVar G)) : Prop := ∀ x ∈ gs, ∀ s ∈ D.usesAt sitesC x.2, s ∈ P

mutual
theorem ExprAt.reach {Γ : List Ty} {t : Ty} : (e : Expr T G Γ t) → (∀ s ∈ e.sites D, s ∈ P) → GlobalsIn P D e.globals →
    (ρ : Ty.dens T Γ) → Reaches P Γ ρ → Reach P t (e.eval D look ρ)
  | .int _, _, _, _, _ | .str _, _, _, _, _ | .bool _, _, _, _, _ => trivial
  | .var v, _, _, ρ, hρ => Var.reach P v ρ hρ
  | .global v, _, hu, _, _ => hg v (hu ⟨_, v⟩ (by simp [ExprAt.globals]))
  | .ctor v es _, hs, hu, ρ, hρ => Alts.reach_inj P v _ (ExprsAt.reach es hs hu ρ hρ)
  | .field _ k hk e _, hs, hu, ρ, hρ => by
    have he := Alts.reach_view P _ (ExprAt.reach e hs hu ρ hρ)
    simp only [ExprAt.eval]
    exact Dens.reach_field P _ k _ he
  | .index e k _, hs, hu, ρ, hρ => Dens.reach_get P _ k (ExprAt.reach e hs hu ρ hρ)
  | .update e p _, hs, hu, ρ, hρ => by
    have hx := ExprAt.reach e (sub_l hs) (sub_l hu) ρ hρ
    simp only [ExprAt.eval]
    refine Alts.reach_inj P ⟨0, by simp⟩ _ (PatchAt.reach p (sub_r hs) (sub_r hu) ρ hρ _ ?_)
    revert hx
    generalize ExprAt.eval D look e ρ = x
    match x with
    | .inl y => exact (ReachFields_iff P _ y).1
  | .call f args, hs, hu, ρ, hρ =>
    (ExprAt.reach f (sub_l hs) (sub_l hu) ρ hρ) _ (ExprsAt.reach args (sub_r hs) (sub_r hu) ρ hρ)
  | .lam body, hs, hu, ρ, hρ => fun xs hxs => ExprAt.reach body hs hu _ (Dens.reach_append P xs ρ hxs hρ)
  | .let_ e body, hs, hu, ρ, hρ =>
    ExprAt.reach body (sub_r hs) (sub_r hu) _ ⟨ExprAt.reach e (sub_l hs) (sub_l hu) ρ hρ, hρ⟩
  | .case e cs hc _, hs, hu, ρ, hρ =>
    ClausesAt.reach cs (sub_r hs) (sub_r hu) ρ hρ _ (ExprAt.reach e (sub_l hs) (sub_l hu) ρ hρ) _
  | .list items _, hs, hu, ρ, hρ => ItemsAt.reach items hs hu ρ hρ
  | .tuple es _, hs, hu, ρ, hρ => ExprsAt.reach es hs hu ρ hρ
  | .bin op _ _ _, _, _, _, _ => reach_isStructureFree P _ op.result_isStructureFree _
  | .not _, _, _, _, _ => reach_isStructureFree P _ rfl _
  | .neg _, _, _, _, _ => trivial
  | .prim p args h pl, _, _, _, _ => Prim.reach P p pl args h
  | .close site env hΓ hF ht body, hs, _, _, _ => hs _ List.mem_cons_self
  | .closeRequest _ _ _ _ _ _ body, hs, hu, _, _ =>
    ⟨hs _ List.mem_cons_self, fun s h => by
      simp only [Closure.uses, ExprAt.uses, ExprAt.usesWith, List.mem_append, List.mem_flatMap] at h
      rcases h with h | ⟨i, hi, h⟩
      · exact sub_r (sub_r hs) s h
      · exact sub_r (sub_r hu) i hi s h⟩
theorem ExprsAt.reach {Γ ts : List Ty} : (es : Exprs T G Γ ts) → (∀ s ∈ ExprsAt.sites D es, s ∈ P) →
    GlobalsIn P D (ExprsAt.globals es) → (ρ : Ty.dens T Γ) → Reaches P Γ ρ →
    Reaches P ts (ExprsAt.eval D look es ρ)
  | .nil, _, _, _, _ => trivial
  | .cons e es, hs, hu, ρ, hρ =>
    ⟨ExprAt.reach e (sub_l hs) (sub_l hu) ρ hρ, ExprsAt.reach es (sub_r hs) (sub_r hu) ρ hρ⟩
theorem ItemsAt.reach {Γ : List Ty} {t : Ty} : (items : Items T G Γ t) → (∀ s ∈ ItemsAt.sites D items, s ∈ P) →
    GlobalsIn P D (ItemsAt.globals items) → (ρ : Ty.dens T Γ) →
    Reaches P Γ ρ → ∀ x ∈ ItemsAt.eval D look items ρ, Reach P t x
  | .nil, _, _, _, _, _, hx => by cases hx
  | .cons e es, hs, hu, ρ, hρ, x, hx => by
    cases hx with
    | head => exact ExprAt.reach e (sub_l hs) (sub_l hu) ρ hρ
    | tail _ hx => exact ItemsAt.reach es (sub_r hs) (sub_r hu) ρ hρ x hx
theorem PatchAt.reach {Γ ts : List Ty} : (p : Patch T G Γ ts) → (∀ s ∈ PatchAt.sites D p, s ∈ P) →
    GlobalsIn P D (PatchAt.globals p) → (ρ : Ty.dens T Γ) → Reaches P Γ ρ →
    (xs : Ty.dens T ts) → Reaches P ts xs → Reaches P ts (PatchAt.eval D look p ρ xs)
  | .nil, _, _, _, _, (), _ => trivial
  | .keep rest, hs, hu, ρ, hρ, (_, xs), hx => ⟨hx.1, PatchAt.reach rest hs hu ρ hρ xs hx.2⟩
  | .set e rest, hs, hu, ρ, hρ, (_, xs), hx =>
    ⟨ExprAt.reach e (sub_l hs) (sub_l hu) ρ hρ, PatchAt.reach rest (sub_r hs) (sub_r hu) ρ hρ xs hx.2⟩
theorem ClausesAt.reach {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : Clauses T G Γ t r sh ne) →
    (∀ s ∈ ClausesAt.sites D cs, s ∈ P) → GlobalsIn P D (ClausesAt.globals cs) →
    (ρ : Ty.dens T Γ) →
    Reaches P Γ ρ → (x : t.den T) → Reach P t x →
    (h : ∃ s ∈ sh, Shape.Matches t s x) → Reach P r (ClausesAt.eval D look cs ρ x h)
  | .nil, _, _, _, _, _, _, h => False.elim (by simp at h)
  | .cons p body rest, hs, hu, ρ, hρ, x, hx, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      exact ExprAt.reach body (sub_l hs) (sub_l hu) _ (Dens.reach_append P δ ρ (Pat.reach_match P p x hm hx) hρ)
    · exact ClausesAt.reach rest (sub_r hs) (sub_r hu) ρ hρ x hx _
  | .guarded p guard body rest, hs, hu, ρ, hρ, x, hx, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      split
      · exact ExprAt.reach body (sub_r (sub_l hs)) (sub_r (sub_l hu)) _
          (Dens.reach_append P δ ρ (Pat.reach_match P p x hm hx) hρ)
      · exact ClausesAt.reach rest (sub_r hs) (sub_r hu) ρ hρ x hx h
    · exact ClausesAt.reach rest (sub_r hs) (sub_r hu) ρ hρ x hx h
end

end

theorem Defs.reach : {G : List Ty} → (D : Defs T G) → {t : Ty} → (v : Var G t) →
    (∀ s ∈ D.usesAt sitesC v, s ∈ P) → Reach P t (D.get v)
  | _ :: _, .snoc defs _ body, _, .here, hu => by
    simp only [Defs.usesAt, Defs.uses, Var.entry_here, ExprAt.usesWith, sitesC] at hu
    exact ExprAt.reach P defs defs.get (fun v h => Defs.reach defs v h) body (sub_l hu)
      (fun i hi s h => sub_r hu s (List.mem_flatMap.2 ⟨i, hi, h⟩)) () trivial
  | _ :: _, .snoc defs _ _, _, .there v, hu => by
    simp only [Defs.usesAt, Defs.uses, Var.entry_there] at hu
    exact Defs.reach defs v hu

theorem Program.reach {t : Ty} (p : Program T t) : Reach p.defs.sites t p.eval :=
  Defs.reach _ p.defs p.root fun s h => Defs.uses_sub sitesC p.defs _ s h

theorem RequestFun.reach_apply {ps : List Ty} {r : Ty} (f : RequestFun T ps r) (hu : ∀ s ∈ f.uses sitesC, s ∈ P)
    (xs : (Ty.tuple ps).den0) : Tazuna.Ir.Reach P r (f.apply xs) := by
  simp only [Closure.uses, ExprAt.uses, ExprAt.usesWith, sitesC] at hu
  exact ExprAt.reach P f.source.defs f.source.defs.get (fun v h => Defs.reach P f.source.defs v h)
    f.source.body (sub_l hu) (fun i hi s h => sub_r hu s (List.mem_flatMap.2 ⟨i, hi, h⟩)) _
    (reach_isStructureFree P (.tuple f.Γ) f.source.hΓ _) _ (reach_isStructureFree P (.tuple ps) f.hps _)

theorem MachineV.reach_entryAt {d e : Ty} (m : MachineV T d e) (hm : ∀ s ∈ m.entry.uses sitesC, s ∈ P) (key : m.key.den0)
    (st : m.state.den0) (data : d.den0) (now : Int) : ∀ req ∈ m.entryAt key st data now, req.Reach P :=
  RequestFun.reach_apply P m.entry hm (.inl (data, key, st, now, ()), ())

theorem ReactionV.reach_requestsAt {d e : Ty} (x : ReactionV T d e) (hx : ∀ s ∈ x.react.uses sitesC, s ∈ P) (ev : e.den0) (data : d.den0)
    (now : Int) : ∀ req ∈ x.requestsAt ev data now, req.Reach P :=
  RequestFun.reach_apply P x.react hx ((.inl (data, now, ()), ev, ()))

end

theorem Fun.eq_siteFn {P : List (AnySite T)} (hP : SitesUnique P) {Γ : List Ty} {t : Ty} (f : Fun T t) (s : StructureFreeSite T Γ t)
    (hf : f.asSite ∈ P) (hs : s.any ∈ P) (h : f.source.site = s.site) : ∃ e : f.Γ = Γ, f = s.fn (e ▸ f.env) := by
  have he := site_eq hP hf hs h
  obtain ⟨⟨Γf, source, env⟩, ht⟩ := f
  simp only [Closure.asSite, AnySite.mk.injEq, true_and] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq] at he
  subst he
  exact ⟨rfl, rfl⟩

theorem allShapes_inSites {O N : Type} {v : ServiceIn T O N} {P : List (AnySite T)} (hv : v.Reach P)
    {sh : PendingShape T v.event} (h : sh ∈ allShapes v) : sh.InSites P := by
  obtain ⟨⟨ks, snd, S⟩, hS, -, hin, -⟩ := shapes_from h
  have hSP : ∀ s ∈ S, s ∈ P := by
    simp only [requesterShapes, List.mem_append, List.mem_map] at hS
    rcases hS with ⟨m, hm, he⟩ | ⟨x, hx, he⟩ <;> cases he
    · exact (hv.machines m hm).entry.used
    · exact (hv.reactions x hx).used
  exact ⟨hSP _ hin.1, fun s hs => hSP _ (hin.2 s hs)⟩

theorem shape_eq {P : List (AnySite T)} (hP : SitesUnique P) {e : Ty} {a b : PendingShape T e} (ha : a.InSites P)
    (hb : b.InSites P) (h : a.key = b.key) : a = b := by
  obtain ⟨⟨x, n, i, o, j, ens, aΓ, ans, hf⟩, ks, rq, hks⟩ := a
  obtain ⟨⟨x', n', i', o', j', ens', aΓ', ans', hf'⟩, ks', rq', hks'⟩ := b
  simp only [PendingShape.key, ShapeKey.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨hr, rfl, rfl, rfl, rfl, rfl, he, hs, rfl⟩ := h
  have hrq : ks = ks' ∧ HEq rq rq' := by
    cases rq <;> cases rq' <;> simp only [RequesterShape.key, Prod.mk.injEq, Option.some.injEq, reduceCtorEq,
      and_false] at hr <;> obtain ⟨rfl, hr⟩ := hr <;> (try subst hr) <;> exact ⟨rfl, HEq.rfl⟩
  obtain ⟨rfl, hrq⟩ := hrq
  cases eq_of_heq hrq
  have hsite : ∀ {Γ : List Ty} {t : Ty} {s s' : StructureFreeSite T Γ t}, s.any ∈ P → s'.any ∈ P → s.site = s'.site → s = s' := by
    intro Γ t s s' h1 h2 h3
    have := site_eq hP h1 h2 h3
    simp only [AnySite.mk.injEq, heq_eq_eq, true_and] at this
    cases s; cases s'; cases this; rfl
  cases hsite ha.1 hb.1 hs
  cases ens with
  | command => cases ens'; rfl
  | query s =>
    cases ens' with
    | query s' =>
      obtain ⟨Γ, s⟩ := s
      obtain ⟨Γ', s'⟩ := s'
      simp only [Ensures.get?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨hs, rfl⟩ := he
      cases hsite (s := s) (s' := s') (ha.2 ⟨Γ, s⟩ rfl) (hb.2 ⟨Γ, s'⟩ rfl) hs
      rfl

theorem mem_shapes {O N : Type} {v : ServiceIn T O N} {P : List (AnySite T)} (hP : SitesUnique P) (hv : v.Reach P) {sh : PendingShape T v.event}
    (h : sh ∈ allShapes v) : sh ∈ shapes v := by
  obtain ⟨y, hy, hk⟩ := exists_mem_dedupBy (eq := fun a b : PendingShape T v.event => decide (a.key = b.key))
    (fun _ => decide_eq_true rfl) (fun _ _ e => decide_eq_true (of_decide_eq_true e).symm) h
  rw [shape_eq hP (allShapes_inSites hv h) (allShapes_inSites hv (allShapes_of_mem hy)) (of_decide_eq_true hk)]
  exact hy

end Tazuna.Ir
