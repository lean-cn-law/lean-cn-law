-- Append to FiniteGrounded.lean. Fixed points below are not required to be
-- conflict-free. This distinction matters for the greatest fixed point.
namespace Extremes
open Ground
variable {n : Nat}
def survives (g : Graph n) (P : Fin n → Prop) (x : Fin n) : Prop :=
  g.live x = true ∧ ¬ ∃ a, P a ∧ hit g a x = true

theorem reverses (g : Graph n) (P Q : Fin n → Prop)
    (pq : ∀ a, P a → Q a) (x : Fin n) :
    survives g Q x → survives g P x := by
  rintro ⟨lx,h⟩
  refine ⟨lx,?_⟩
  rintro ⟨a,pa,e⟩
  exact h ⟨a,pq a pa,e⟩

theorem twice (g : Graph n) (P : Fin n → Prop) (x : Fin n) :
    survives g (survives g P) x ↔ characteristic g P x := by
  constructor
  · rintro ⟨lx,none⟩
    refine ⟨lx,?_⟩
    intro a ax
    have la : g.live a = true := by
      simp [hit] at ax
      exact ax.1.1
    exact Classical.byContradiction fun no => none ⟨a,⟨la,no⟩,ax⟩
  · rintro ⟨lx,d⟩
    refine ⟨lx,?_⟩
    rintro ⟨a,ha,ax⟩
    exact ha.2 (d a ax)

theorem flipFixed (g : Graph n) (P : Fin n → Prop) (h : fixedPoint g P) :
    fixedPoint g (survives g P) := by
  have eq : survives g (survives g P) = P := by
    funext x
    exact propext ((twice g P x).trans (h x).symm)
  intro x
  rw [← twice g (survives g P),eq]

def upper (g : Graph n) := survives g (accepted g)

theorem greatest (g : Graph n) :
    fixedPoint g (upper g) ∧ ∀ P, fixedPoint g P → ∀ x, P x → upper g x := by
  refine ⟨flipFixed g _ (semanticFixed g),?_⟩
  intro P h x hx
  have lo := (correct g).2 _ (flipFixed g P h)
  exact reverses g _ _ lo x ((twice g P x).mpr ((h x).mp hx))

theorem gap (g : Graph n) (x : Fin n) :
    label g x = .unresolved ↔ upper g x ∧ ¬ accepted g x := by
  rw [(labelsCorrect g x).2.2.2]
  unfold upper survives
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a,c⟩,b⟩
  · rintro ⟨⟨a,c⟩,b⟩
    exact ⟨a,b,c⟩

theorem disputed (g : Graph n) (x : Fin n) :
    label g x = .unresolved ↔
      ∃ P Q, fixedPoint g P ∧ fixedPoint g Q ∧ P x ∧ ¬ Q x := by
  rw [gap]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨upper g,accepted g,(greatest g).1,semanticFixed g,a,b⟩
  · rintro ⟨P,Q,p,q,hx,nx⟩
    exact ⟨(greatest g).2 P p x hx, fun a => nx ((correct g).2 Q q x a)⟩

theorem multipleIff (g : Graph n) :
    (∃ P Q, fixedPoint g P ∧ fixedPoint g Q ∧ P ≠ Q) ↔
      (∃ x, label g x = .unresolved) := by
  constructor
  · rintro ⟨P,Q,hp,hq,ne⟩
    apply Classical.byContradiction
    intro no
    apply ne
    funext x
    apply propext
    constructor
    · intro px
      exact Classical.byContradiction fun nqx =>
        no ⟨x,(disputed g x).mpr ⟨P,Q,hp,hq,px,nqx⟩⟩
    · intro qx
      exact Classical.byContradiction fun npx =>
        no ⟨x,(disputed g x).mpr ⟨Q,P,hq,hp,qx,npx⟩⟩
  · rintro ⟨x,h⟩
    obtain ⟨P,Q,hp,hq,px,nqx⟩ := (disputed g x).mp h
    exact ⟨P,Q,hp,hq,fun eq => nqx (eq ▸ px)⟩

def selfLoop : Graph 1 := ⟨fun _ => true,fun _ _ => true⟩
theorem notTwoAdmissibleOpinions :
    label selfLoop 0 = .unresolved ∧ upper selfLoop 0 ∧
    (∀ P : Fin 1 → Prop, (∀ a x, P a → P x → hit selfLoop a x = true → False) → ¬ P 0) := by
  have u : label selfLoop 0 = .unresolved := by decide
  exact ⟨u,((gap selfLoop 0).mp u).1,fun P cf h => cf 0 0 h h rfl⟩
end Extremes

#print axioms Extremes.reverses
#print axioms Extremes.twice
#print axioms Extremes.flipFixed
#print axioms Extremes.greatest
#print axioms Extremes.gap
#print axioms Extremes.disputed
#print axioms Extremes.multipleIff
#print axioms Extremes.notTwoAdmissibleOpinions
