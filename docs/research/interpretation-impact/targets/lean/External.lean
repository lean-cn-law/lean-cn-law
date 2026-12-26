import Verdict
import Examples

namespace External
open Joint Verdict
variable {W A H Q K : Type}

def Reusable (k : W → K) (v : H → W → A) :=
  ∃ d : K → A, ∀ h x, d (k x) = v h x

/-- Each world-function can be decoded, yet the same decoder might not work.
    This extra requirement concerns the SAME row across hypotheses. -/
theorem reuse_iff (k : W → K) (v : H → W → A) (firstH : H) (fallback : A) :
    Reusable k v ↔ (∀ h, Exact k (v h)) ∧ ∀ h h' x, v h x = v h' x := by
  constructor
  · rintro ⟨d,r⟩
    refine ⟨?_,fun h h' x => (r h x).symm.trans (r h' x)⟩
    intro h x y he
    rw [← r,← r,he]
  · rintro ⟨good,stable⟩
    obtain ⟨d,s⟩ := (possible k (fun x a => a = v firstH x) fallback).mpr
      ⟨v firstH,fun _ => rfl,good firstH⟩
    exact ⟨d,fun h x => (s x).trans (stable firstH h x)⟩

/-- A supplied decoder has its own necessary and sufficient condition. -/
theorem old_iff (k : W → K) (v : H → W → A) (d : K → A) (firstH : H) :
    (∀ h x, d (k x) = v h x) ↔
      (∀ x, d (k x) = v firstH x) ∧ (∀ h x, v firstH x = v h x) := by
  exact ⟨fun p => ⟨p firstH,fun h x => (p firstH x).symm.trans (p h x)⟩,
    fun p h x => (p.1 x).trans (p.2 h x)⟩

theorem single_row :
    (∀ h : Bool, Exact (fun _ : Unit => ()) (fun _ => h)) ∧
    ¬ Reusable (fun _ : Unit => ()) (fun (h : Bool) _ => h) := by
  refine ⟨fun _ _ _ _ => rfl,?_⟩
  rintro ⟨d,h⟩
  have wrong : true = false := (h true ()).symm.trans (h false ())
  cases wrong

/-- One-sided transfer is valid even if R is a coarse *outer* relaxation.
    Every real row must be represented by this relaxation. -/
theorem sandwich {k : W → K} {v : H → W → A} {R : W → A → Prop}
    (contains : ∀ h x, R x (v h x)) :
    (Matches k R .safe → ∀ h, Exact k (v h)) ∧
    (Matches k R .forced → ∀ h, ¬ Exact k (v h)) := by
  exact ⟨fun m h => m.2.2 _ (contains h),fun m h => m.2.2 _ (contains h)⟩

/-- Full bridge. Each observed slot uses a certified external answer envelope.
    Transfer to every outside obligation separately requires query dominance.
    A nonempty family of genuinely possible worlds is a separate premise. -/
theorem bridge [DecidableEq W] [DecidableEq A] [DecidableEq K]
    (k : W → K) (v : H → W → Q → A) (checked hi : Q → Prop)
    (r : Q → W → A → Bool) (ws : List W) (ys : List A) (defaultA : A)
    (domain : ∀ w, w ∈ ws) (alphabet : ∀ a, a ∈ ys)
    (feasibleH : Nonempty H)
    (evidence : ∀ q, checked q → ∀ h x, r q x (v h x q) = true)
    (tested : ∀ q, checked q → classify k (r q) ws ys = .safe)
    (outside : ∀ h, Cover.Covers (Cover.answers (v h) checked) (v h) hi)
    (nonempty : Nonempty W) :
    (∃ h x, x ∈ ws ∧ Cover.Covers k (v h) hi) ∧
      ∀ h actual, (∀ q, actual q → hi q) → Cover.Covers k (v h) actual := by
  have all : ∀ h, Cover.Covers k (v h) hi := by
    intro h
    apply (Cover.external_iff (v h) checked hi).mpr (outside h) K k
    intro q hq
    have ok := (complete k (r q) ws ys domain alphabet defaultA .safe).mp (tested q hq)
    exact ok.2.2 (fun x => v h x q) (evidence q hq h)
  obtain ⟨h⟩ := feasibleH
  obtain ⟨x⟩ := nonempty
  exact ⟨⟨h,x,domain x,all h⟩,fun a _ sub q hq => all a q (sub q hq)⟩

theorem force_gap [DecidableEq W] [DecidableEq A] [DecidableEq K]
    (k : W → K) (v : H → W → Q → A) (scope : Q → Prop)
    (r : W → A → Bool) (ws : List W) (ys : List A) (defaultA : A)
    (domain : ∀ w, w ∈ ws) (alphabet : ∀ a, a ∈ ys) (q : Q)
    (needed : scope q) (contains : ∀ h x, r x (v h x q) = true)
    (test : classify k r ws ys = .forced) :
    ∀ h, ∃ x y, k x = k y ∧ v h x q ≠ v h y q ∧ ¬ Cover.Covers k (v h) scope := by
  intro h
  have m := (complete k r ws ys domain alphabet defaultA .forced).mp test
  have bad : ¬ Exact k (fun x => v h x q) := m.2.2 _ (contains h)
  have no : ¬ Cover.Covers k (v h) scope := fun ok => bad (ok q needed)
  apply Classical.byContradiction
  intro none
  exact bad (fun x y eq => Classical.byContradiction (fun n => none ⟨x,y,eq,n,no⟩))

end External

#print axioms External.reuse_iff
#print axioms External.old_iff
#print axioms External.single_row
#print axioms External.sandwich
#print axioms External.bridge
#print axioms External.force_gap
