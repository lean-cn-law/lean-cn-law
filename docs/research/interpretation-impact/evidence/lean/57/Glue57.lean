import Std

namespace Glue57

variable {I V B C : Type}

def Agree (u : I → Prop) (x y : I → V) : Prop :=
  ∀ i, u i → x i = y i

def LocalOn (u : I → Prop) (P : (I → V) → Prop) : Prop :=
  ∀ x y, Agree u x y → P x → P y

-- x is a carrier for the values on u. Its other entries are ignored.
def Project (R : (I → V) → Prop) (u : I → Prop) (x : I → V) : Prop :=
  ∃ y, R y ∧ Agree u y x

def Rejoin (bag : B → I → Prop) (R : (I → V) → Prop) (x : I → V) : Prop :=
  ∀ b, Project R (bag b) x

-- Each independently given rule can be checked in one bag.
theorem recover {bag : B → I → Prop} {R : (I → V) → Prop}
    {rule : C → (I → V) → Prop}
    (sem : ∀ x, R x ↔ ∀ c, rule c x)
    (cover : ∀ c, ∃ b, LocalOn (bag b) (rule c)) (x : I → V) :
    Rejoin bag R x ↔ R x := by
  constructor
  · intro h
    apply (sem x).mpr
    intro c
    obtain ⟨b, hb⟩ := cover c
    obtain ⟨y, hy, he⟩ := h b
    exact hb y x he ((sem y).mp hy c)
  · intro hx b
    exact ⟨x, hx, fun _ _ => rfl⟩

-- A parent precedes its child. It contains every old coordinate of the child.
-- Every allowed parent row must have a matching child row on the separator.
inductive Plan (bag : B → I → Prop) (T : B → (I → V) → Prop) (r : B) :
    List B → Prop where
  | root : Plan bag T r [r]
  | attach (l : List B) (b p : B) (prev : Plan bag T r l) (parent : p ∈ l)
      (sep : ∀ i, bag b i → ∀ a, a ∈ l → bag a i → bag p i)
      (edge : ∀ y, T p y → ∃ z, T b z ∧ ∀ i, bag b i → bag p i → z i = y i) :
      Plan bag T r (b :: l)

theorem extendRoot {bag : B → I → Prop} {T : B → (I → V) → Prop}
    {r : B} {bs : List B} (loc : ∀ b, LocalOn (bag b) (T b))
    (plan : Plan bag T r bs) (x : I → V) (hx : T r x) :
    r ∈ bs ∧ ∃ y, (∀ a, a ∈ bs → T a y) ∧ Agree (bag r) y x := by
  classical
  induction plan with
  | root =>
    refine ⟨by simp, x, ?_, fun _ _ => rfl⟩
    intro a ha
    have e : a = r := by simpa using ha
    subst a
    exact hx
  | attach l b p _ hp sep edge ih =>
    obtain ⟨hr, y, hy, hroot⟩ := ih
    obtain ⟨z, hz, matchOn⟩ := edge y (hy p hp)
    let w : I → V := fun i => if bag b i then z i else y i
    have old : ∀ a, a ∈ l → Agree (bag a) y w := by
      intro a ha i hi
      change y i = (if bag b i then z i else y i)
      by_cases hb : bag b i
      · rw [ite_eq_left hb]
        exact (matchOn i hb (sep i hb a ha hi)).symm
      · rw [ite_eq_right hb]
    have fresh : Agree (bag b) z w := by
      intro i hi
      change z i = (if bag b i then z i else y i)
      rw [ite_eq_left hi]
    refine ⟨List.mem_cons.mpr (Or.inr hr), w, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with hab | hm
      · subst a
        exact loc b z w fresh hz
      · exact loc a y w (old a hm) (hy a hm)
    · intro i hi
      exact (old r hr i hi).symm.trans (hroot i hi)

theorem rootTable {bag : B → I → Prop} {T : B → (I → V) → Prop}
    {r : B} {bs : List B} {R : (I → V) → Prop}
    (sem : ∀ x, R x ↔ ∀ b, T b x) (loc : ∀ b, LocalOn (bag b) (T b))
    (plan : Plan bag T r bs) (whole : ∀ b, b ∈ bs) (x : I → V) :
    Project R (bag r) x ↔ T r x := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact loc r y x he ((sem y).mp hy r)
  · intro hx
    obtain ⟨_, y, hy, he⟩ := extendRoot loc plan x hx
    exact ⟨y, (sem y).mpr (fun b => hy b (whole b)), he⟩

-- Change just one invisible coordinate to avoid the excluded row z.
theorem puncture (z : I → Bool) (u : I → Prop) (hmiss : ∃ i, ¬ u i)
    (x : I → Bool) : Project (fun y => y ≠ z) u x := by
  classical
  obtain ⟨i, hi⟩ := hmiss
  let y : I → Bool := fun j => if j = i then Bool.not (z i) else x j
  refine ⟨y, ?_, ?_⟩
  · intro e
    have hn : Bool.not (z i) ≠ z i := by cases z i <;> decide
    apply hn
    have he := congrFun e i
    change (if i = i then Bool.not (z i) else x i) = z i at he
    rw [ite_eq_left rfl] at he
    exact he
  · intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    change (if j = i then Bool.not (z i) else x j) = x j
    rw [ite_eq_right hji]

theorem missingOne (k : Nat) (z : Fin k → Bool) :
    ∃ R S : (Fin k → Bool) → Prop,
      R z ∧ ¬ S z ∧ (∀ x, x ≠ z → (R x ↔ S x)) ∧
      ∀ u : Fin k → Prop, (∃ i, ¬ u i) → ∀ x, Project R u x ↔ Project S u x := by
  refine ⟨fun _ => True, fun x => x ≠ z, True.intro, fun h => h rfl, ?_, ?_⟩
  · intro x hx
    exact ⟨fun _ => hx, fun _ => True.intro⟩
  · intro u hu x
    exact ⟨fun _ => puncture z u hu x, fun _ => ⟨x, True.intro, fun _ _ => rfl⟩⟩

theorem universal (bag : B → I → Prop) :
    (∀ (R : (I → Bool) → Prop) (x : I → Bool), Rejoin bag R x ↔ R x) ↔
      ∃ b, ∀ i, bag b i := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hmiss : ∀ b, ∃ i, ¬ bag b i := by
      intro b
      apply Classical.byContradiction
      intro hno
      exact hn ⟨b, fun i => Classical.byContradiction (fun hi => hno ⟨i, hi⟩)⟩
    let z : I → Bool := fun _ => false
    have hp : Rejoin bag (fun y => y ≠ z) z := fun b => puncture z (bag b) (hmiss b) z
    exact ((h (fun y => y ≠ z) z).mp hp) rfl
  · rintro ⟨b, hall⟩ R x
    constructor
    · intro h
      obtain ⟨y, hy, he⟩ := h b
      have e : y = x := funext (fun i => he i (hall i))
      exact e ▸ hy
    · intro hx a
      exact ⟨x, hx, fun _ _ => rfl⟩

end Glue57

#print axioms Glue57.recover
#print axioms Glue57.extendRoot
#print axioms Glue57.rootTable
#print axioms Glue57.puncture
#print axioms Glue57.missingOne
#print axioms Glue57.universal
