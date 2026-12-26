import Events637

/- Projecting a fault effect to the *chosen evidence universe* and
   taking its complement turns larger simultaneous losses into smaller
   S7 rows. We can therefore reuse the S7 descent and least-basis proofs. -/
namespace Joint637.Events
open S6
variable {I E J : Type} (b : File I) (dep : E → I → Prop)
  (s : Pick E) (loss : J → E → Prop)

def keep (p : E → Prop) : Pick E := fun e => ¬(s e ∧ p e)

def rows : S7.System E :=
  ⟨fun q => ∃ j, (∃ e, s e ∧ loss j e) ∧ q = keep s (loss j)⟩

def roles : S7.System E := rows s (event b dep)
def nilRows (E : Type) : S7.System E := ⟨fun _ => False⟩

theorem rev (v w : E → Prop) :
    (∀ e, keep s v e → keep s w e) ↔ (∀ e, s e → w e → v e) := by
  constructor
  · intro h e u p
    exact Classical.byContradiction fun n => h e (fun t => n t.2) ⟨u,p⟩
  · exact fun h e v' t => v' ⟨t.1,h e t.1 t.2⟩

theorem forth_iff :
    b.Each dep s loss ↔ (roles b dep s).covers (rows s loss) := by
  constructor
  · rintro a _ ⟨j,⟨e,u,f⟩,rfl⟩
    obtain ⟨z,p,h⟩ := a j
    let x : Cause b := ⟨z,p⟩
    exact ⟨_,⟨x,⟨e,u,h e u f⟩,rfl⟩,(rev s _ _).mpr h⟩
  · intro y j
    by_cases v : ∃ e, s e ∧ loss j e
    · obtain ⟨_,⟨x,_,rfl⟩,h⟩ := y _ ⟨j,v,rfl⟩
      exact ⟨x.val,x.property,(rev s _ _).mp h⟩
    · obtain ⟨z,p,_⟩ := b.emptyCover dep s
      exact ⟨z,p,fun e u f => (v ⟨e,u,f⟩).elim⟩

theorem back_iff :
    back b dep s loss ↔ (rows s loss).covers (roles b dep s) := by
  constructor
  · rintro h _ ⟨z,⟨e,u,t⟩,rfl⟩
    obtain ⟨p,v⟩ := h z.val z.property
    obtain ⟨j,rfl,w⟩ := v e u t
    refine ⟨_,⟨j,⟨e,u,w⟩,rfl⟩,(rev s _ _).mpr ?_⟩
    intro x g c
    obtain ⟨l,a,o⟩ := v x g c
    exact (Option.some.inj a).symm ▸ o
  · intro y z p
    by_cases t : ∃ e, s e ∧ touched dep z e
    · let j : Cause b := ⟨z,p⟩
      obtain ⟨_,⟨i,_,rfl⟩,h⟩ := y _ ⟨j,t,rfl⟩
      exact ⟨some i,fun e u v => ⟨i,rfl,(rev s _ _).mp h e u v⟩⟩
    · exact ⟨none,fun e u v => (t ⟨e,u,v⟩).elim⟩

def front (b : File I) (dep : E → I → Prop) (s : Pick E) :=
  (nilRows E).basis (roles b dep s)

/-- Every bidirectional catalogue contains every maximal nonempty
    *projected effect*. No finiteness of roles, evidence or sources here. -/
theorem mandatory (eq : faithful b dep s loss) :
    ∀ q, (front b dep s).row q → (rows s loss).row q := by
  intro q h
  obtain ⟨u,w,d⟩ := (back_iff b dep s loss).mp eq.2 q h.1.1
  obtain ⟨v,x,y⟩ := (forth_iff b dep s loss).mp eq.1 u w
  have z : v = q := h.2 v ⟨x,fun ⟨_,n,_⟩ => n.elim⟩ (fun e k => d e (y e k))
  subst v
  have t : u = q := funext fun e => propext ⟨d e,y e⟩
  exact t ▸ w

/-- The basis alone suffices under finite evidence. This proof borrows
    S7's existing finite least-family theorem via the complemented row order. -/
theorem frontCovers (names : List E) (full : ∀ e, e ∈ names) :
    (front b dep s).covers (roles b dep s) := by
  apply (S7.System.universal _ _).mp
  intro p h
  exact ((nilRows E).finiteLeast (roles b dep s) names full).1 p
    (fun _ x => False.elim x) h

/-- The front is represented by distinct rows, not an arbitrary number of
    copies of the very same cause. -/
def compact (b : File I) (dep : E → I → Prop) (s : Pick E)
    (j : {q // (front b dep s).row q}) (e : E) := ¬j.val e

theorem compact_eq : rows s (compact b dep s) = front b dep s := by
  apply congrArg S7.System.mk
  funext q
  apply propext
  have key (j : {q // (front b dep s).row q}) :
      (∃ e, s e ∧ compact b dep s j e) ∧ keep s (compact b dep s j) = j.val := by
    obtain ⟨z,⟨e,t,v⟩,p⟩ := j.property.1.1
    constructor
    · exact ⟨e,t,fun x => (show keep s (event b dep z) e from p ▸ x) ⟨t,v⟩⟩
    · funext i
      apply propext
      change (¬(s i ∧ ¬j.val i)) ↔ j.val i
      constructor
      · intro u
        apply Classical.byContradiction
        intro n
        apply u
        refine ⟨?_,n⟩
        exact Classical.byContradiction fun ns => n (p.symm ▸
          (show keep s (event b dep z) i from fun h => ns h.1))
      · exact fun v x => x.2 v
  constructor
  · rintro ⟨j,_,rfl⟩
    rw [(key j).2]
    exact j.property
  · intro h
    let j : {q // (front b dep s).row q} := ⟨q,h⟩
    exact ⟨j,(key j).1,(key j).2.symm⟩

theorem smallest (names : List E) (full : ∀ e, e ∈ names) :
    faithful b dep s (compact b dep s) ∧ ∀ (J : Type) (z : J → E → Prop),
      faithful b dep s z → ∀ q, (rows s (compact b dep s)).row q → (rows s z).row q := by
  constructor
  · rw [faithful,forth_iff,back_iff,compact_eq]
    exact ⟨fun q h => ⟨q,h.1.1,fun _ x => x⟩,frontCovers _ _ _ names full⟩
  · intro J z h
    rw [compact_eq]
    exact mandatory _ _ _ _ h

end Joint637.Events
