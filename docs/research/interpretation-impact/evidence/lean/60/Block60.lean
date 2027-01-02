import Residual60
namespace Block60
open Residual60
variable {K V Y B : Type}

-- A block is a list of primitive tests. Tests shared by two inputs outside the block
-- cannot tell their answers apart. The inputs need not range over the full cube.
def Free (blocks : List (List K)) : Prop :=
  blocks.Pairwise (fun i j => ∀ k ∈ i, k ∉ j)
def Hits (ks : List K) (blocks : List (List K)) : Prop :=
  ∀ s ∈ blocks, ∃ k ∈ ks, k ∈ s

theorem packing (ks : List K) (blocks : List (List K)) (free : Free blocks)
    (hits : Hits ks blocks) : blocks.length ≤ ks.length := by
  classical
  induction blocks generalizing ks with
  | nil => simp
  | cons s tail ih =>
    obtain ⟨k,mem,here⟩ := hits s (by simp)
    obtain ⟨separate,rest⟩ := List.pairwise_cons.mp free
    have hh : Hits (ks.erase k) tail := by
      intro t ht
      obtain ⟨j,inKs,hj⟩ := hits t (List.mem_cons_of_mem _ ht)
      have ne : j ≠ k := fun eq => separate t ht k here (eq ▸ hj)
      exact ⟨j,(List.mem_erase_of_ne ne).mpr inKs,hj⟩
    have bound := ih (ks.erase k) rest hh
    rw [List.length_erase_of_mem mem] at bound
    have nz := List.length_pos_of_mem mem
    rw [List.length_cons]; omega

variable {W : Type}
def Sensitive (real : W → Prop) (obs : W → B) (ans : W → Y) (test : K → W → V)
    (x : W) (s : List K) :=
  ∃ y, real x ∧ real y ∧ obs x = obs y ∧ ans x ≠ ans y ∧
    ∀ k, k ∉ s → test k x = test k y

theorem necessary {real : W → Prop} {obs : W → B} {ans : W → Y}
    {test : K → W → V} {x : W} {s ks : List K}
    (safe : Safe real obs ans test ks) (sens : Sensitive real obs ans test x s) :
    ∃ k ∈ ks, k ∈ s := by
  obtain ⟨y,hx,hy,e,d,other⟩ := sens
  exact Classical.byContradiction fun no =>
    d (safe x y hx hy e (fun k m => other k (fun h => no ⟨k,m,h⟩)))

theorem lower {real : W → Prop} {obs : W → B} {ans : W → Y}
    {test : K → W → V} {x : W} {blocks : List (List K)} {ks : List K}
    (safe : Safe real obs ans test ks) (free : Free blocks)
    (sensitive : ∀ s ∈ blocks, Sensitive real obs ans test x s) :
    blocks.length ≤ ks.length :=
  packing ks blocks free fun _ m => necessary safe (sensitive _ m)

def flip [DecidableEq K] (x : K → Bool) (s : List K) (i : K) :=
  if i ∈ s then !(x i) else x i
theorem boolean [DecidableEq K] (real : (K → Bool) → Prop) (ans : (K → Bool) → Y)
    (obs : (K → Bool) → B) (x : K → Bool) (s : List K) (hx : real x) (ok : real (flip x s))
    (e : obs x = obs (flip x s)) (d : ans x ≠ ans (flip x s)) :
    Sensitive real obs ans (fun i v => v i) x s :=
  ⟨flip x s,hx,ok,e,d,fun i h => by simp [flip,h]⟩

-- At a joint-motion baseline, a complete record and a matched term have to arrive together.
def target (x : Bool → Bool) := x false && x true
def zero : Bool → Bool := fun _ => false
theorem hidden :
    (∀ i, target (flip zero [i]) = target zero) ∧
      target (flip zero [false,true]) ≠ target zero := by
  constructor
  · intro i
    cases i <;> rfl
  · decide

-- A failure of the free-cube argument in a restricted domain.
theorem constrained :
    (∀ i, (flip zero [i]) false ≠ (flip zero [i]) true) ∧
    (flip zero [false,true]) false = (flip zero [false,true]) true ∧
    Safe (fun x : Bool → Bool => x false = x true) (fun _ => ()) target
       (fun i x => x i) [false] := by
  refine ⟨fun i => ?_,rfl,?_⟩
  · cases i <;> decide
  · intro x y a b _ same
    have h : x false = y false := same false (by simp)
    unfold target
    rw [← a,← b,h]
end Block60

#print axioms Block60.packing
#print axioms Block60.necessary
#print axioms Block60.lower
#print axioms Block60.boolean
#print axioms Block60.hidden
#print axioms Block60.constrained
