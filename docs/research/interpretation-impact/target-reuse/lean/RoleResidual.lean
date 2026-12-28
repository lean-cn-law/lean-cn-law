import Anchors

/- For arbitrary restrictions of the paired domain, not just the 243 strings.
   A row may keep or switch role. Other three inputs are shared. -/
namespace RoleResidual
open Resolution Precheck

structure Pair where
  eligible : Bool
  prior : Bool
  current : Bool
  knowledge : Bool
  excluded : Bool
def old (t : Pair) := branches t.eligible t.prior t.knowledge t.excluded
def now (t : Pair) := branches t.eligible t.current t.knowledge t.excluded
def prodOnly := (true,false)

theorem changes (t : Pair) (h : old t ≠ now t) :
    t.eligible = true ∧ t.excluded = false ∧
    ((old t = prodOnly ∧ t.prior = true ∧ t.current = false ∧ now t = (false,t.knowledge)) ∨
     (old t ≠ prodOnly ∧ t.prior = false ∧ t.current = true ∧ now t = prodOnly)) := by
  rcases t with ⟨n,p,q,k,x⟩
  cases n <;> cases p <;> cases q <;> cases k <;> cases x <;>
    first | contradiction | decide

variable (D : Pair → Prop) (b : Bool × Bool)
def Anchored := ∀ t, D t → old t = b
theorem producer_only (anchor : Anchored D b) (gone : Gone (Image D now) b)
    (mixed : Split (Image D now)) : b = prodOnly := by
  obtain ⟨_,_,⟨u,du,rfl⟩,⟨v,dv,rfl⟩,n⟩ := mixed
  apply Classical.byContradiction
  intro off
  have one : ∀ t, D t → now t = prodOnly := by
    intro t h
    have e := anchor t h
    have ne : old t ≠ now t := fun k => gone.2 ⟨t,h,k.symm.trans e⟩
    exact ((changes t ne).2.2.resolve_left (fun k => off (e.symm.trans k.1))).2.2.2
  exact n ((one u du).trans (one v dv).symm)

theorem residual (anchor : Anchored D b) (gone : Gone (Image D now) b)
    (key : b = prodOnly) (t : Pair) (d : D t) :
    t.eligible = true ∧ t.excluded = false ∧ t.prior = true ∧
    t.current = false ∧ now t = (false,t.knowledge) := by
  have h := anchor t d
  have c := changes t (fun k => gone.2 ⟨t,d,k.symm.trans h⟩)
  exact ⟨c.1,c.2.1,(c.2.2.resolve_right (fun k => k.1 (h.trans key))).2⟩

-- A precise account of the last ambiguity. If an answer-changing pair
-- survives on either side of knowledge, no other field among these five
-- can resolve it. A singleton measurement is attainable, zero is impossible.
theorem classify (anchor : Anchored D b) (gone : Gone (Image D now) b) :
    Split (Image D now) ↔ b = prodOnly ∧
      ∃ u v, D u ∧ D v ∧ u.knowledge ≠ v.knowledge := by
  constructor
  · intro split
    have p := producer_only D b anchor gone split
    obtain ⟨_,_,⟨u,du,rfl⟩,⟨v,dv,rfl⟩,n⟩ := split
    have s := residual D b anchor gone p
    exact ⟨p,u,v,du,dv,fun e => n (by rw [(s u du).2.2.2.2,(s v dv).2.2.2.2,e])⟩
  · rintro ⟨p,u,v,du,dv,n⟩
    have s := residual D b anchor gone p
    refine ⟨_,_,⟨u,du,rfl⟩,⟨v,dv,rfl⟩,?_⟩
    rw [(s u du).2.2.2.2,(s v dv).2.2.2.2]
    exact fun e => n (congrArg Prod.snd e)

inductive Atom where | standard | producer | seller | knowing | exceptionBit
def ask : Atom → Pair → Bool
  | .standard => Pair.eligible
  | .producer => Pair.current
  | .seller => fun t => !t.current
  | .knowing => Pair.knowledge
  | .exceptionBit => Pair.excluded

theorem minimal (anchor : Anchored D b) (gone : Gone (Image D now) b)
    (split : Split (Image D now)) (s : Atom → Prop) :
    (∀ w, D w → Single (Image (fun u => D u ∧ View ask s u w) now)) ↔ s .knowing := by
  obtain ⟨p,u,v,du,dv,n⟩ := (classify D b anchor gone).mp split
  have k := residual D b anchor gone p
  rw [more_iff]
  constructor
  · intro hit
    have a := k u du
    have z := k v dv
    have diff : now u ≠ now v := by
      rw [a.2.2.2.2,z.2.2.2.2]
      exact fun e => n (congrArg Prod.snd e)
    obtain ⟨q,hq,r⟩ := hit u v du dv diff
    cases q <;> first | exact hq | simp [ask,a.1,z.1,a.2.1,z.2.1,a.2.2.2.1,z.2.2.2.1] at r
  · intro h x y dx dy ne
    refine ⟨.knowing,h,?_⟩
    intro e
    change x.knowledge = y.knowledge at e
    apply ne
    rw [(k x dx).2.2.2.2,(k y dy).2.2.2.2,e]

end RoleResidual
