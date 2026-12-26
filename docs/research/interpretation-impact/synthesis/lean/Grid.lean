import Radius
namespace S5Source
open S5
variable {W E I : Type} (rows : List W) (roots : List I)
    (dep : I → E → Bool) (allow : E → W → Bool) (s : List E)
    (test : W → Bool) (n : Nat)

def Reach := ∃ x ∈ (book rows roots n dep allow).live s, test x = true
def Edge (a : Nat) :=
  Reach rows roots dep allow s test a ∧
  ∀ k, Reach rows roots dep allow s test k → a ≤ k

theorem boundary (h : Edge rows roots dep allow s test n) (k : Nat) :
    Reach rows roots dep allow s test k ↔ n ≤ k := by
  refine ⟨h.2 k,?_⟩
  intro l
  obtain ⟨x,m,t⟩ := h.1
  exact ⟨x,more _ _ _ _ _ _ _ l m,t⟩

theorem fromRow {x : W} {u : List I}
    (m : x ∈ rows) (d : test x = true)
    (a : threshold roots dep allow s x = some u)
    (least : ∀ y ∈ rows, test y = true → ∀ v, threshold roots dep allow s y = some v →
      u.length ≤ v.length) : Edge rows roots dep allow s test u.length := by
  refine ⟨⟨x,((radius rows roots dep allow s x a).2.2.2 _).mpr ⟨m,Nat.le_refl _⟩,d⟩,?_⟩
  rintro k ⟨y,i,g⟩
  have p := (may_iff ..).mp i
  cases t : threshold roots dep allow s y with
  | none =>
    have w := (S5Block.no ..).mp t
    obtain ⟨v,j,_,e⟩ := p.2
    exact (w (fun z q => (e z q).elim fun b h => ⟨b,j h.1,h.2⟩)).elim
  | some v =>
    exact Nat.le_trans (least y p.1 g v t) (((radius rows roots dep allow s y t).2.2.2 k).mp i).2

-- The two ends test different issues. Increasing k can resolve an
-- inconsistency or activate an antecedent before breaking a constraint.
theorem window (trigger bad : W → Bool) (a b : Nat)
    (low : Edge rows roots dep allow s trigger a)
    (hi : Edge rows roots dep allow s bad b) :
    ((book rows roots n dep allow).present s trigger = true ∧
     (book rows roots n dep allow).which s bad = .holds) ↔ a ≤ n ∧ n < b := by
  let c := book rows roots n dep allow
  have e : c.present s trigger = true ↔ a ≤ n := by
    rw [Book.present,List.any_eq_true]
    exact boundary rows roots dep allow s trigger a low n
  have u := boundary rows roots dep allow s bad b hi n
  rw [e,Book.holds_iff]
  constructor
  · rintro ⟨v,h⟩
    refine ⟨v,Nat.lt_of_not_ge ?_⟩
    intro l
    obtain ⟨w,i,g⟩ := u.mpr l
    exact h.2 w ((Book.mem ..).mp i) g
  · rintro ⟨v,h⟩
    obtain ⟨w,i,_⟩ := (boundary _ _ _ _ _ _ _ low n).mpr v
    exact ⟨v,⟨w,(Book.mem ..).mp i⟩,fun y j g =>
      Nat.not_le.mpr h (u.mp ⟨y,(Book.mem ..).mpr j,g⟩)⟩

theorem completeRoots (ok : ∀ e ∈ s, ∃ i ∈ roots, dep i e = true) :
    ∀ x ∈ rows, x ∈ (book rows roots roots.length dep allow).live s := by
  intro x m
  exact (may_iff ..).mpr ⟨m,roots,List.Subset.refl _,Nat.le_refl _,
    fun e a => ok e (List.mem_filter.mp a).1⟩

end S5Source
