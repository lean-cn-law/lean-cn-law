import Limit49
namespace Uniform49
open Limit49 Compact30
variable {H V : Type} (P : Test) (g : Stream → H) (o : Nat → Stream → V)
def left (z : Stream) : Stream := fun i => z (2*i)
def right (z : Stream) : Stream := fun i => z (2*i+1)
def join (x y : Stream) : Stream := fun n => if n % 2 = 0 then x (n/2) else y (n/2)
def separate := ∀ x y, actual P x → actual P y → (∀ i, o i x = o i y) → g x = g y
def ready (n : Nat) := ∀ x y, P n x → P n y → (∀ i, i < n → o i x = o i y) → g x = g y
def obstacle (n : Nat) (z : Stream) :=
  P n (left z) ∧ P n (right z) ∧ g (left z) ≠ g (right z) ∧
  ∀ i, i < n → o i (left z) = o i (right z)

theorem splitJoin (x y : Stream) : left (join x y) = x ∧ right (join x y) = y := by
  constructor
  · funext i
    change (if (2*i)%2 = 0 then x ((2*i)/2) else y ((2*i)/2)) = x i
    rw [ite_eq_left (by omega), show 2*i/2 = i by omega]
  · funext i
    change (if (2*i+1)%2 = 0 then x ((2*i+1)/2) else y ((2*i+1)/2)) = y i
    rw [ite_eq_right (by omega), show (2*i+1)/2 = i by omega]

theorem projections {k n : Nat} {x y : Stream} (e : matchTo (2*k) x y) (l : n ≤ k) :
    matchTo n (left x) (left y) ∧ matchTo n (right x) (right y) :=
  ⟨fun i a => e (2*i) (by omega),fun i a => e (2*i+1) (by omega)⟩

theorem obstacleNested (nest : nested P) : nested (obstacle P g o) := by
  intro i j le x a
  exact ⟨nest i j le _ a.1,nest i j le _ a.2.1,a.2.2.1,
     fun k lt => a.2.2.2 k (Nat.lt_of_lt_of_le lt le)⟩

theorem obstacleClosed (cls : closed P) (fg : fixed g) (fo : ∀ i, fixed (o i)) :
    closed (obstacle P g o) := by
  intro i z no
  by_cases a : P i (left z)
  · by_cases b : P i (right z)
    · by_cases d : g (left z) = g (right z)
      · obtain ⟨n,l⟩ := fg (left z)
        obtain ⟨m,r⟩ := fg (right z)
        refine ⟨2*(n+m),fun w e h => h.2.2.1 ?_⟩
        exact (l _ (projections e (by omega : n ≤ n+m)).1).symm.trans
          (d.trans (r _ (projections e (by omega : m ≤ n+m)).2))
      · have fail : ¬∀ j, j < i → o j (left z) = o j (right z) :=
          fun same => no ⟨a,b,d,same⟩
        obtain ⟨j,h⟩ := Classical.not_forall.mp fail
        obtain ⟨n,l⟩ := fo j (left z)
        obtain ⟨m,r⟩ := fo j (right z)
        refine ⟨2*(n+m),fun w e v => h fun lt => ?_⟩
        exact (l _ (projections e (by omega : n ≤ n+m)).1).trans
          ((v.2.2.2 j lt).trans (r _ (projections e (by omega : m ≤ n+m)).2).symm)
    · obtain ⟨k,c⟩ := cls i (right z) b
      exact ⟨2*k,fun w e h => c _ (projections e (Nat.le_refl k)).2 h.2.1⟩
  · obtain ⟨k,c⟩ := cls i (left z) a
    exact ⟨2*k,fun w e h => c _ (projections e (Nat.le_refl k)).1 h.1⟩

/-- Uniform finite separation on outer domains. No finite list of legal
outcomes is required, and no global modulus is supplied. -/
theorem finiteSeparation (nest : nested P) (cls : closed P) (fg : fixed g)
    (fo : ∀ i, fixed (o i)) :
    separate P g o ↔ ∃ n, ready P g o n := by
  constructor
  · intro sep
    have none : ¬∃ z, ∀ i, obstacle P g o i z := by
      rintro ⟨z,h⟩
      exact (h 0).2.2.1 (sep _ _ (fun n => (h n).1) (fun n => (h n).2.1)
        (fun i => (h (i+1)).2.2.2 i (by omega)))
    obtain ⟨n,no⟩ := finiteRefutation _ (obstacleNested P g o nest)
      (obstacleClosed P g o cls fg fo) none
    refine ⟨n,?_⟩
    intro x y a b e
    apply Classical.byContradiction
    intro d
    apply no (join x y)
    obtain ⟨l,r⟩ := splitJoin x y
    unfold obstacle
    rw [l,r]
    exact ⟨a,b,d,e⟩
  · rintro ⟨n,h⟩ x y a b e
    exact h x y (a n) (b n) (fun i _ => e i)

theorem persists (nest : nested P) {i j : Nat} (le : i ≤ j) (r : ready P g o i) :
    ready P g o j :=
  fun x y a b same => r x y (nest i j le _ a) (nest i j le _ b)
    (fun n lt => same n (Nat.lt_of_lt_of_le lt le))

theorem uniformModulus (fg : fixed g) :
    ∃ n, ∀ x y, matchTo n x y → g x = g y := by
  have sep : separate (fun _ _ => True) g (fun i x => x i) :=
    fun x y _ _ same => congrArg g (funext same)
  obtain ⟨n,h⟩ := (finiteSeparation _ _ _ (fun _ _ _ _ _ => trivial)
    (fun _ _ no => (no trivial).elim) fg
    (fun i _ => ⟨i+1,fun y e => e i (by omega)⟩)).mp sep
  exact ⟨n,fun x y e => h x y trivial trivial e⟩

/-- Even observing every bit eventually cannot certify this discontinuous
answer at any fixed finite stage. -/
theorem allButNever :
    separate (fun _ _ => True) spike (fun i x => x i) ∧
    ¬∃ n, ready (fun _ _ => True) spike (fun i x => x i) n := by
  constructor
  · exact fun _ _ _ _ e => congrArg spike (funext e)
  · rintro ⟨n,h⟩
    obtain ⟨x,p,t⟩ := escapeAnswer.2.2.1 n
    have e : spike x = spike (fun _ => false) := h _ _ trivial trivial p
    have a : spike (fun _ => false) := e ▸ t
    obtain ⟨i,k⟩ := a
    cases k
end Uniform49

#print axioms Uniform49.splitJoin
#print axioms Uniform49.projections
#print axioms Uniform49.obstacleNested
#print axioms Uniform49.obstacleClosed
#print axioms Uniform49.finiteSeparation
#print axioms Uniform49.persists
#print axioms Uniform49.uniformModulus
#print axioms Uniform49.allButNever
