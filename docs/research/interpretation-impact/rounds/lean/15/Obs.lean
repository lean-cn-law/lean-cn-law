import Init
namespace Observation
variable {I X V Y : Type}
def Cert (feas : X → Prop) (read : X → I → V) (out : X → Y) (x : X) (s : I → Prop) :=
  ∀ y, feas y → (∀ i, s i → read x i = read y i) → out x = out y
def Hits (feas : X → Prop) (read : X → I → V) (out : X → Y) (x : X) (s : I → Prop) :=
  ∀ y, feas y → out x ≠ out y → ∃ i, s i ∧ read x i ≠ read y i
theorem certIff (feas : X → Prop) (read : X → I → V) (out : X → Y) (x : X) (s : I → Prop) :
    Cert feas read out x s ↔ Hits feas read out x s := by
  constructor
  · intro c y fy d
    apply Classical.byContradiction
    intro no
    apply d
    apply c y fy
    intro i p
    exact Classical.byContradiction (fun h => no ⟨i,p,h⟩)
  · intro hits y fy eq
    apply Classical.byContradiction
    intro d
    obtain ⟨i,p,n⟩ := hits y fy d
    exact n (eq i p)
theorem indispensable (feas : X → Prop) (read : X → I → V) (out : X → Y) (x : X)
    (s : I → Prop) (i : I) (y : X) (fy : feas y) (d : out x ≠ out y)
    (h : ∀ j, s j → j ≠ i → read x j = read y j)
    (t : I → Prop) (sub : ∀ j, t j → s j) (c : Cert feas read out x t) : t i := by
  obtain ⟨j,p,n⟩ := (certIff _ _ _ _ _).mp c y fy d
  by_cases k : j = i
  · exact k ▸ p
  · exact False.elim (n (h j (sub j p) k))
theorem jointKey {A B : Type} (feas : X → Prop) (read : X → I → V)
    (f : X → A) (g : X → B) (x : X) (s : I → Prop) :
    Cert feas read (fun v => (f v,g v)) x s ↔
      Cert feas read f x s ∧ Cert feas read g x s := by
  constructor
  · intro c
    exact ⟨fun y h e => congrArg Prod.fst (c y h e),
      fun y h e => congrArg Prod.snd (c y h e)⟩
  · rintro ⟨a,b⟩ y h e
    exact Prod.ext (a y h e) (b y h e)
theorem projectionTrap : (∃ x : Bool, x = true) ∧ (∃ x : Bool, (!x) = true) ∧
    ¬∃ x : Bool, x = true ∧ (!x) = true := by
  refine ⟨⟨true,rfl⟩,⟨false,rfl⟩,?_⟩
  rintro ⟨x,rfl,b⟩
  cases b
end Observation

#print axioms Observation.certIff
#print axioms Observation.indispensable
#print axioms Observation.jointKey
#print axioms Observation.projectionTrap
