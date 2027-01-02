namespace Decide31
open Atom28 Compact30 Formula30 Twin31
def prepend (b : Bool) (x : Stream) : Stream
  | 0 => b
  | i+1 => x i
def pool : Nat → List Stream
  | 0 => [fun _ => false]
  | n+1 => (pool n).flatMap (fun x => [prepend false x,prepend true x])

theorem represent (n : Nat) (x : Stream) : ∃ y ∈ pool n, matchTo n x y := by
  induction n generalizing x with
  | zero => exact ⟨_,List.mem_cons_self,fun i t => (Nat.not_lt_zero i t).elim⟩
  | succ n ih =>
    obtain ⟨y,h,t⟩ := ih (fun i => x (i+1))
    refine ⟨prepend (x 0) y,List.mem_flatMap.mpr ⟨y,h,?_⟩,?_⟩
    · cases x 0 <;> simp
    · intro i p
      cases i with
      | zero => rfl
      | succ i => exact t i (by omega)

def need : F → Nat
  | .atom i => i+1
  | .neg a => need a
  | .conj a b | .alt a b => max (need a) (need b)
theorem depends (e : F) (x y : Stream) {n : Nat} (bound : need e ≤ n)
    (h : matchTo n x y) : eval x e = eval y e := by
  induction e with
  | atom i => exact h i bound
  | neg a ih => exact congrArg Bool.not (ih bound)
  | conj a b i j =>
    simp only [need] at bound
    exact pairEq _ (i (by omega)) (j (by omega))
  | alt a b i j =>
    simp only [need] at bound
    exact pairEq _ (i (by omega)) (j (by omega))

def sat (e : F) := (pool (need e)).any (fun x => eval x e)
theorem decides (e : F) : sat e = true ↔ ∃ x, eval x e = true := by
  rw [sat,List.any_eq_true]
  constructor
  · rintro ⟨x,_,p⟩
    exact ⟨x,p⟩
  · rintro ⟨x,p⟩
    obtain ⟨y,h,m⟩ := represent (need e) x
    exact ⟨y,h,(depends e _ _ (Nat.le_refl _) m).symm.trans p⟩

def stack (r : Nat → F) (q : F) : Nat → F
  | 0 => q
  | n+1 => .conj (stack r q n) (r n)
theorem stackSpec (r : Nat → F) (q : F) (n : Nat) (x : Stream) :
    eval x (stack r q n) = true ↔ prior r q true n x := by
  induction n with
  | zero => simp [prior,stack]
  | succ n ih =>
    rw [stack,eval,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      refine ⟨a,fun i l => ?_⟩
      by_cases h : i = n
      · exact h.symm ▸ c
      · exact b i (by omega)
    · rintro ⟨a,b⟩
      exact ⟨⟨a,fun i h => b i (by omega)⟩,b n (by omega)⟩

def check (r obs : Nat → F) (q : F) (n : Nat) :=
  !(sat (stack (pairRule r obs) (defect q) n))
theorem checkIff (r obs : Nat → F) (q : F) (n : Nat) :
    check r obs q n = true ↔ finite r obs q n := by
  rw [finiteTest]
  simp only [check,←stackSpec,←decides]
  cases sat (stack (pairRule r obs) (defect q) n) <;> decide

theorem haltsIff (r obs : Nat → F) (q : F) :
    (∃ n, check r obs q n = true) ↔ separated r obs q := by
  simp only [checkIff,finiteBasis]
end Decide31

#print axioms Decide31.represent
#print axioms Decide31.depends
#print axioms Decide31.decides
#print axioms Decide31.stackSpec
#print axioms Decide31.checkIff
#print axioms Decide31.haltsIff
