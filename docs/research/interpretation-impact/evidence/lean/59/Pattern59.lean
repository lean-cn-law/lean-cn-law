import Code59
import Class57
namespace Pattern59
open Closure59 Code59 Class57
variable {N W Y K : Type} [DecidableEq N]
variable (bs : List (Book N)) (cols : List N) (ys : List Y) (q : W → Y → List N)
def valid : Bool := bs.any fun b => allowed b []
def signature (w : W) :=
  bs.map fun b => ys.map fun y => code b cols (q w y)
def Admissible (v : N → Prop) : Prop := ∃ b ∈ bs, Model b v
def Answers (v : N → Prop) (w : W) : Y → Prop := fun y => Extends (q w y) v

theorem validIff : valid bs = true ↔ ∃ v, Admissible bs v := by
  simp only [valid,List.any_eq_true,existsModel,Admissible]
  constructor
  · rintro ⟨b,mb,v,m,_⟩
    exact ⟨v,b,mb,m⟩
  · rintro ⟨v,b,mb,m⟩
    exact ⟨b,mb,v,m,by simp [Extends]⟩

theorem mapIff {A B : Type} {l : List A} {f g : A → B} :
    l.map f = l.map g ↔ ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

theorem complete (allY : ∀ y, y ∈ ys) (allC : ∀ w y, q w y ⊆ cols) (x z : W) :
    signature bs cols ys q x = signature bs cols ys q z ↔
      ∀ v, Admissible bs v → Answers q v x = Answers q v z := by
  unfold signature
  rw [mapIff]
  constructor
  · rintro agree v ⟨b,mb,m⟩
    funext y
    have e := mapIff.mp (agree b mb) y (allY y)
    exact propext (((iffAll b cols _ _ (allC x y) (allC z y)).mp e) _ m)
  · intro test b mb
    apply mapIff.mpr
    intro y _
    exact cohere b cols _ _ fun v m => Iff.of_eq (congrFun (test v ⟨b,mb,m⟩) y)

theorem coarsestKey (allY : ∀ y, y ∈ ys) (allC : ∀ w y, q w y ⊆ cols) (k : W → K) :
    Stable k (signature bs cols ys q) ↔
      ∀ v, Admissible bs v → Stable k (Answers q v) := by
  constructor
  · intro h v a x z e
    exact (complete bs cols ys q allY allC x z).mp (h x z e) v a
  · intro h x z e
    exact (complete bs cols ys q allY allC x z).mpr fun v a => h v a x z e

-- The certificate needs one code per entire answer record, not per projection.
theorem gate (allY : ∀ y, y ∈ ys) (allC : ∀ w y, q w y ⊆ cols)
    (k : W → K) (rs : List W) (rep : Reps k rs)
    (unique : ∀ x ∈ rs, ∀ z ∈ rs, k x = k z → x = z) :
    (valid bs = true ∧ Stable k (signature bs cols ys q)) ↔
      (∃ v, Admissible bs v) ∧ ∀ v, Admissible bs v → ∀ g : W → Y → Prop, Stable k g →
        ((∀ w ∈ rs, Answers q v w = g w) ↔ Answers q v = g) := by
  rw [validIff,coarsestKey bs cols ys q allY allC]
  constructor
  · rintro ⟨yes,h⟩
    exact ⟨yes,fun v mv g st => liftCheck k rs rep _ _ (h v mv) st⟩
  · rintro ⟨yes,h⟩
    refine ⟨yes,?_⟩
    intro v mv
    let pick := fun x => Classical.choose (rep x)
    have spec (x : W) : pick x ∈ rs ∧ k x = k (pick x) := Classical.choose_spec (rep x)
    let g := fun x => Answers q v (pick x)
    have stable : Stable k g := by
      intro x z same
      exact congrArg (Answers q v) (unique _ (spec x).1 _ (spec z).1
        ((spec x).2.symm.trans (same.trans (spec z).2)))
    have eq := (h v mv g stable).mp
      (fun x mx => congrArg (Answers q v) (unique x mx _ (spec x).1 (spec x).2))
    rw [eq]
    exact stable
end Pattern59
#print axioms Pattern59.validIff
#print axioms Pattern59.mapIff
#print axioms Pattern59.complete
#print axioms Pattern59.coarsestKey
#print axioms Pattern59.gate
