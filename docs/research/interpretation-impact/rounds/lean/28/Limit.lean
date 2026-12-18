namespace Limit30
open Compact30
variable {Y : Type}
def real (P : Y → Test) (y : Y) := ∃ x, ∀ n, P y n x
def upper (P : Y → Test) (n : Nat) (y : Y) := ∃ x, P y n x

theorem limit (P : Y → Test) (inc : ∀ y, nested (P y)) (cls : ∀ y, closed (P y))
    (y : Y) : (∀ n, upper P n y) ↔ real P y :=
  compact _ (inc y) (cls y)

theorem sandwich {P : Y → Test} {L : Nat → Y → Prop}
    (correct : ∀ n y, L n y → real P y) (n : Nat) (y : Y)
    (done : upper P n y → L n y) : (L n y ↔ real P y) ∧ (upper P n y ↔ real P y) := by
  have up : real P y → upper P n y := fun ⟨x,h⟩ => ⟨x,h n⟩
  exact ⟨⟨correct n y,fun h => done (up h)⟩,⟨fun h => correct n y (done h),up⟩⟩

theorem one (P : Y → Test) (L : Nat → Y → Prop)
    (inc : ∀ y, nested (P y)) (cls : ∀ y, closed (P y))
    (positive : ∀ y, real P y → ∃ n, L n y)
    (growL : ∀ i j, i ≤ j → ∀ y, L i y → L j y) (y : Y) :
    ∃ n, ∀ m, n ≤ m → upper P m y → L m y := by
  by_cases r : real P y
  · obtain ⟨n,h⟩ := positive y r
    exact ⟨n,fun m v _ => growL _ _ v y h⟩
  · obtain ⟨n,h⟩ := finiteRefutation _ (inc y) (cls y) r
    exact ⟨n,fun m a ⟨x,b⟩ => (h x (inc y n m a x b)).elim⟩

theorem uniform (P : Y → Test) (L : Nat → Y → Prop)
    (inc : ∀ y, nested (P y)) (cls : ∀ y, closed (P y))
    (correct : ∀ n y, L n y → real P y)
    (positive : ∀ y, real P y → ∃ n, L n y)
    (growL : ∀ i j, i ≤ j → ∀ y, L i y → L j y)
    (ys : List Y) :
    ∃ n, ∀ m, n ≤ m → ∀ y ∈ ys,
      (L m y ↔ real P y) ∧ (upper P m y ↔ real P y) := by
  induction ys with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨n,b⟩ := one P L inc cls positive growL a
    obtain ⟨k,c⟩ := ih
    refine ⟨max n k,?_⟩
    intro m t y h
    rcases List.mem_cons.mp h with rfl|u
    · exact sandwich correct m y (b _ (by omega))
    · exact c m (by omega) y u

theorem noPositive : let P := fun (_ : Unit) (_ : Nat) (_ : Stream) => True
                     let L := fun (_ : Nat) (_ : Unit) => False
                     (∀ n, upper P n ()) ∧ real P () ∧ ¬∃ n, L n () :=
  ⟨fun _ => ⟨fun _ => false,trivial⟩,⟨fun _ => false,fun _ => trivial⟩,fun ⟨_,h⟩ => h⟩

def late (y : Nat) (n : Nat) (_ : Stream) := n ≤ y
theorem noUniform : (∀ y, nested (late y) ∧ closed (late y) ∧ ¬real late y) ∧
    ∀ n, ∃ y, upper late n y := by
  refine ⟨?_,fun n => ⟨n,fun _ => false,Nat.le_refl _⟩⟩
  intro y
  refine ⟨fun _ _ h _ a => Nat.le_trans h a,fun _ _ h => ⟨0,fun _ _ => h⟩,?_⟩
  rintro ⟨x,h⟩
  exact Nat.not_succ_le_self y (h (y+1))

theorem freshEvidence (P Q : Y → Test) (y : Y)
    (preserve : ∀ x, (∀ n,P y n x) → (∀ n,Q y n x))
    (refine : ∀ n x, Q y n x → P y n x) : real P y ↔ real Q y :=
  ⟨fun ⟨x,p⟩ => ⟨x,preserve x p⟩,fun ⟨x,q⟩ => ⟨x,fun n => refine n x (q n)⟩⟩
end Limit30

#print axioms Limit30.limit
#print axioms Limit30.sandwich
#print axioms Limit30.one
#print axioms Limit30.uniform
#print axioms Limit30.noPositive
#print axioms Limit30.noUniform
#print axioms Limit30.freshEvidence
