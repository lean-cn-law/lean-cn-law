import Separate47
namespace Minimum47
open Origin47 Separate47
variable {W H V Q B : Type} (D : W → Prop) (A : W → H → Prop) (v : W → V)
    (test : W → Q → B) (ad : (Q → Prop) → Prop) (fee : (Q → Prop) → Nat)

def best (S : Q → Prop) := ad S ∧ exactAt D A v test S ∧
  ∀ T, ad T → exactAt D A v test T → fee S ≤ fee T

-- Lift one uniform plan to R15's single-point certificate at a dummy point.
def admissible : Option (W × W) → Prop
  | none => True
  | some (x,y) => conflict D A v x y
def bit : Option (W × W) → Q → Prop
  | none,_ => False
  | some (x,y),q => test x q ≠ test y q

theorem reduction (S : Q → Prop) :
    Minimum.Valid (admissible D A v) (bit test) Option.isSome none S ↔
      exactAt D A v test S := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    obtain ⟨x,y,c,s⟩ := (blocked _ _ _ _ _).mp bad
    have e := h.2 (some (x,y)) c (fun q k =>
      propext ⟨False.elim,fun n => n (s q k)⟩)
    contradiction
  · intro h
    refine ⟨True.intro,?_⟩
    rintro (_|⟨x,y⟩) d g
    · rfl
    · obtain ⟨q,k,n⟩ := (separation _ _ _ _ _).mp h x y d
      exact False.elim (Eq.mpr (g q k) n : False)

theorem reduceBest (S : Q → Prop) :
    best D A v test ad fee S ↔
      Minimum.Opt (admissible D A v) (bit test) Option.isSome none ad fee S := by
  simp only [best,Minimum.Opt,reduction]

theorem existsBest (start : ∃ S, ad S ∧ exactAt D A v test S) :
    ∃ S, best D A v test ad fee S := by
  obtain ⟨t,a,h⟩ := start
  obtain ⟨s,o⟩ := Minimum.attain (admissible D A v) (bit test) Option.isSome none
    ad fee ⟨t,a,(reduction _ _ _ _ _).mpr h⟩
  exact ⟨s,(reduceBest _ _ _ _ _ _ _).mpr o⟩

theorem optimum (S : Q → Prop) :
    best D A v test ad fee S ↔ ad S ∧ covers D A v test S ∧
      ∀ T, ad T → fee T < fee S →
        ∃ x y, conflict D A v x y ∧ Cover19.same test T x y := by
  rw [best,← separation]
  constructor
  · exact fun ⟨a,h,l⟩ => ⟨a,h,fun t b lt => (blocked _ _ _ _ _).mp
      (fun e => Nat.not_le.mpr lt (l t b e))⟩
  · exact fun ⟨a,h,w⟩ => ⟨a,h,fun t b e => Nat.le_of_not_gt fun lt =>
      (blocked _ _ _ _ _).mpr (w t b lt) e⟩

variable {P : Type} (part : P → Q → Prop) (ok : P → Bool) (plans : List P)
    (spec : ∀ p ∈ plans, ok p = true ↔ ad (part p) ∧ exactAt D A v test (part p))
    (full : ∀ S, ad S → ∃ p ∈ plans, part p = S)
include spec full
theorem finiteOpt {p : P} (run : Search29.seek (fee ∘ part) ok plans = some p) :
    best D A v test ad fee (part p) := by
  obtain ⟨m,e,l⟩ := Search29.minimal _ _ _ run
  obtain ⟨a,h⟩ := (spec _ m).mp e
  refine ⟨a,h,?_⟩
  intro t b f
  obtain ⟨u,n,rfl⟩ := full _ b
  exact l u n ((spec _ n).mpr ⟨b,f⟩)

theorem noneIff :
    Search29.seek (fee ∘ part) ok plans = none ↔
      ∀ S, ad S → ¬ exactAt D A v test S := by
  rw [Search29.noneIff]
  constructor
  · intro n S a h
    obtain ⟨p,m,rfl⟩ := full S a
    exact n p m ((spec p m).mpr ⟨a,h⟩)
  · intro n p m y
    obtain ⟨a,h⟩ := (spec p m).mp y
    exact n _ a h
end Minimum47

#print axioms Minimum47.reduction
#print axioms Minimum47.reduceBest
#print axioms Minimum47.existsBest
#print axioms Minimum47.optimum
#print axioms Minimum47.finiteOpt
#print axioms Minimum47.noneIff
