import Missing60
namespace Residual60
open Missing60
variable {W O A K V : Type}
-- The external domain can be infinite. Admissible extra observations are subsets of a finite catalog.
def Safe (real : W → Prop) (obs : W → O) (ans : W → A)
    (test : K → W → V) (ks : List K) :=
  ∀ x y, real x → real y → obs x = obs y → (∀ k ∈ ks, test k x = test k y) → ans x = ans y

def Reduces (real : W → Prop) (sample : List W) (obs : W → O) (ans : W → A)
    (test : K → W → V) (cat : List K) :=
  ∀ x y, real x → real y → obs x = obs y → ans x ≠ ans y →
    ∃ a b, Conflict sample obs ans a b ∧
      ∀ k ∈ cat, test k a ≠ test k b → test k x ≠ test k y

theorem onList (xs : List W) (obs : W → O) (ans : W → A)
    (test : K → W → V) (ks : List K) :
    Sufficient xs (enrich obs test ks) ans ↔ Safe (· ∈ xs) obs ans test ks := by
  constructor
  · intro h x y u v o e
    exact h x u y v ((enrich_eq _ _ _ _ _).mpr ⟨o,e⟩)
  · intro h x u y v e
    obtain ⟨o,k⟩ := (enrich_eq _ _ _ _ _).mp e
    exact h x y u v o k

theorem project {real : W → Prop} {xs : List W} (sub : ∀ x ∈ xs, real x)
    {obs : W → O} {ans : W → A} {test : K → W → V} {ks : List K}
    (ok : Safe real obs ans test ks) : Sufficient xs (enrich obs test ks) ans :=
  (onList _ _ _ _ _).mpr fun x y a b => ok x y (sub x a) (sub y b)

-- Every forgotten conflict must have a sampled conflict with no more separating tests.
-- Conversely, take exactly the catalog elements on which that forgotten pair agrees.
theorem transfer (real : W → Prop) (xs : List W) (obs : W → O) (ans : W → A)
    (test : K → W → V) (cat : List K) :
    (∀ ks, List.Sublist ks cat → Sufficient xs (enrich obs test ks) ans →
      Safe real obs ans test ks) ↔ Reduces real xs obs ans test cat := by
  classical
  constructor
  · intro h x y rx ry o d
    let ks := cat.filter (fun k => decide (test k x = test k y))
    have mem : ∀ k, k ∈ ks ↔ k ∈ cat ∧ test k x = test k y := by
      intro k
      simp only [ks,List.mem_filter,decide_eq_true_eq]
    apply Classical.byContradiction
    intro bad
    have s : Sufficient xs (enrich obs test ks) ans := by
      apply (onList _ _ _ _ _).mpr
      intro a b ma mb ab e
      apply Classical.byContradiction
      intro ne
      exact bad ⟨a,b,⟨ma,mb,ab,ne⟩,fun k mk p q => p (e k ((mem k).mpr ⟨mk,q⟩))⟩
    exact d (h ks List.filter_sublist s x y rx ry o (fun k hk => ((mem k).mp hk).2))
  · intro cover ks sub s x y rx ry o same
    apply Classical.byContradiction
    intro bad
    obtain ⟨a,b,⟨ma,mb,ab,ne⟩,small⟩ := cover x y rx ry o bad
    exact ne ((onList _ _ _ _ _).mp s a b ma mb ab (fun k hk =>
      Classical.byContradiction (fun u => small k (sub.subset hk) u (same k hk))))

theorem equivalent {real : W → Prop} {xs : List W} (sub : ∀ x ∈ xs, real x)
    (obs : W → O) (ans : W → A) (test : K → W → V) (cat : List K) :
    (∀ ks, List.Sublist ks cat → (Sufficient xs (enrich obs test ks) ans ↔
      Safe real obs ans test ks)) ↔ Reduces real xs obs ans test cat := by
  rw [← transfer]
  exact ⟨fun h k m => (h k m).mp,fun h k m => ⟨h k m,project sub⟩⟩

-- To certify just the returned minimum it suffices to check its own external boundary.
theorem validateOne [DecidableEq O] [DecidableEq A] [DecidableEq V]
    {real : W → Prop} {xs : List W} {obs : W → O} {ans : W → A}
    {test : K → W → V} {cat ks : List K} {cost : List K → Nat}
    (sub : ∀ x ∈ xs, real x) (h : solve xs obs ans test cat cost = .ok ks)
    (check : Safe real obs ans test ks) :
    List.Sublist ks cat ∧ Safe real obs ans test ks ∧
    ∀ q, List.Sublist q cat → Safe real obs ans test q → cost ks ≤ cost q :=
  ⟨(solve_ok h).1,check,fun q hq ok => (solve_ok h).2.2 q hq (project sub ok)⟩

theorem optimum [DecidableEq O] [DecidableEq A] [DecidableEq V]
    {real : W → Prop} {xs : List W} {obs : W → O} {ans : W → A}
    {test : K → W → V} {cat ks : List K} {cost : List K → Nat}
    (sub : ∀ x ∈ xs, real x)
    (red : Reduces real xs obs ans test cat)
    (h : solve xs obs ans test cat cost = .ok ks) :
    List.Sublist ks cat ∧ Safe real obs ans test ks ∧
    ∀ q, List.Sublist q cat → Safe real obs ans test q → cost ks ≤ cost q :=
  validateOne sub h ((transfer _ _ _ _ _ _).mpr red ks (solve_ok h).1 (solve_ok h).2.1)

theorem impossible [DecidableEq O] [DecidableEq A] [DecidableEq V]
    {real : W → Prop} {xs : List W} {obs : W → O} {ans : W → A}
    {test : K → W → V} {cat : List K} {cost : List K → Nat} {p : W × W}
    (sub : ∀ x ∈ xs, real x) (h : solve xs obs ans test cat cost = .error p) :
    real p.1 ∧ real p.2 ∧ obs p.1 = obs p.2 ∧ ans p.1 ≠ ans p.2 ∧
      (∀ k ∈ cat, test k p.1 = test k p.2) ∧
      ∀ q : List K, q ⊆ cat → ¬ Safe real obs ans test q := by
  obtain ⟨⟨a,b,o,n⟩,e,u⟩ := solve_error h
  exact ⟨sub _ a,sub _ b,o,n,e,fun q m s => u q m (project sub s)⟩
end Residual60

#print axioms Residual60.onList
#print axioms Residual60.project
#print axioms Residual60.transfer
#print axioms Residual60.equivalent
#print axioms Residual60.validateOne
#print axioms Residual60.optimum
#print axioms Residual60.impossible
