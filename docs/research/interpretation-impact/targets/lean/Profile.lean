import Boundary

namespace Joint
open Boundary Envelopes
variable {Q A T W : Type}

/-- What an observer can actually read from one complete interpretation. -/
def image (domain : A → Prop) (view : A → T) (z : T) : Prop :=
  ∃ x, domain x ∧ view x = z

/-- Equality of attainable tuples is the weakest uniform requirement for
    every Boolean test on the tuple. Singleton tests suffice. -/
theorem probes (D : A → Prop) (E : W → Prop) (m : A → T) (u : W → T) :
    (∀ z, image D m z ↔ image E u z) ↔
    ∀ (ask : T → Prop) b, can D (fun a => ask (m a)) b ↔ can E (fun w => ask (u w)) b := by
  constructor
  · intro h ask b
    constructor
    · rintro ⟨x,hx,v⟩
      obtain ⟨y,hy,eq⟩ := (h (m x)).mp ⟨x,hx,rfl⟩
      exact ⟨y,hy,(Iff.of_eq (congrArg ask eq)).trans v⟩
    · rintro ⟨y,hy,v⟩
      obtain ⟨x,hx,eq⟩ := (h (u y)).mpr ⟨y,hy,rfl⟩
      exact ⟨x,hx,(Iff.of_eq (congrArg ask eq)).trans v⟩
  · intro h z
    simpa [can,image] using h (· = z) true

/-- Form an entire answer profile *before* projecting to selected questions. -/
def profile (P : Q → A → Prop) (x : A) := fun q => P q x

theorem matching (D : A → Prop) (E : W → Prop) (P : Q → A → Prop) (R : Q → W → Prop) :
    (∀ z, image D (profile P) z ↔ image E (profile R) z) ↔
    ((∀ x, D x → ∃ y, E y ∧ ∀ q, P q x ↔ R q y) ∧
     (∀ y, E y → ∃ x, D x ∧ ∀ q, P q x ↔ R q y)) := by
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨y,hy,e⟩ := (h _).mp ⟨x,hx,rfl⟩
      exact ⟨y,hy,fun q => Iff.of_eq (congrFun e.symm q)⟩
    · intro y hy
      obtain ⟨x,hx,e⟩ := (h _).mpr ⟨y,hy,rfl⟩
      exact ⟨x,hx,fun q => Iff.of_eq (congrFun e q)⟩
  · rintro ⟨f,g⟩ z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨y,hy,e⟩ := f x hx
      exact ⟨y,hy,funext fun q => propext (e q).symm⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨x,hx,e⟩ := g y hy
      exact ⟨x,hx,funext fun q => propext (e q)⟩

/-- Compose the finite scope forest with an arbitrary external multiple-output question. -/
theorem sourceProfile (rs : List (List A)) (tests : Q → A → Bool)
    (real : W → Prop) (external : Q → W → Prop) :
    let obs := fun q => Hit (tests q)
    (∀ (ask : (Q → Prop) → Prop) b,
      can (· ∈ rs) (fun x => ask (profile obs x)) b ↔
      can real (fun y => ask (profile external y)) b) ↔
    ((∀ x ∈ rs, ∃ y, real y ∧ ∀ q, Hit (tests q) x ↔ external q y) ∧
     (∀ y, real y → ∃ x ∈ rs, ∀ q, Hit (tests q) x ↔ external q y)) := by
  intro obs
  exact (probes _ _ (profile obs) (profile external)).symm.trans (matching _ _ obs external)

/-- Two readings both make every single object optional. Only one family
    permits both together. These are presence tests, not verdicts. -/
theorem crossed :
    let together := [[],[true,false]]
    let apart := [[true],[false]]
    (∀ b : Bool, flag together (· == b) = flag apart (· == b)) ∧
    flag together (fun _ => true) = .variableReading ∧
    flag apart (fun _ => true) = .mandatory ∧
    together.any (fun l => l.contains true && l.contains false) = true ∧
    apart.any (fun l => l.contains true && l.contains false) = false := by decide

end Joint

#print axioms Joint.probes
#print axioms Joint.matching
#print axioms Joint.sourceProfile
#print axioms Joint.crossed
