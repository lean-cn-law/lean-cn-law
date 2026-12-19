import Cases

namespace Cost42
open Source42 Back42 Cases42 Bridge42
variable {X : Type}

def terms : F X → Bool → Nat
  | .atom _, _ => 1
  | .neg p, b => terms p (!b)
  | .either p q, true => terms p true + terms q true
  | .either p q, false => terms p false * terms q false

theorem productSize (u v : List (Term X)) :
    (product u v).length = u.length * v.length := by
  induction u with
  | nil => simp [product]
  | cons p u ih =>
    unfold product at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih,Nat.succ_mul]
    exact Nat.add_comm _ _
theorem costExact (a : F X) (v : Bool) : (cubes a v).length = terms a v := by
  induction a generalizing v with
  | atom _ => rfl
  | neg p ih => rw [cubes,terms,ih]
  | either p q lp lq =>
    cases v
    · rw [cubes,terms,productSize,lp,lq]
    · rw [cubes,terms,List.length_append,lp,lq]

def chain : Nat → F Nat
  | 0 => a 0
  | n+1 => both (chain n) (a (n+1))
def blow : Nat → F Nat
  | 0 => .neg (a 0)
  | n+1 => both (blow n) (topF n)
theorem one (n : Nat) : (cubes (chain n) true).length = 1 := by
  rw [costExact]
  induction n with
  | zero => rfl
  | succ n ih =>
    change terms (chain n) true * 1 = 1
    rw [ih]
theorem many (n : Nat) : (cubes (blow n) true).length = 2^n := by
  rw [costExact]
  induction n with
  | zero => rfl
  | succ n ih =>
    change terms (blow n) true * 2 = 2^(n+1)
    rw [ih,Nat.pow_succ]
theorem easyWitness (n : Nat) : eval (fun _ => false) (blow n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [blow,conjunction,ih,topOk]; rfl

def policy [DecidableEq X] (limit : Nat) (fallback : F X → Bool) (a : F X) : Bool :=
  if terms a true ≤ limit then can a true else fallback a
theorem switchExact [DecidableEq X] (limit : Nat) (fallback : F X → Bool)
    (other : ∀ a, fallback a = true ↔ ∃ t, eval t a = true) (a : F X) :
    policy limit fallback a = true ↔ ∃ t, eval t a = true := by
  unfold policy
  split
  · exact solve a true
  · exact other a

def five := both (both (both (both (a 0) (a 1)) (.neg (a 2))) (a 3)) (a 4)
def pairs : List (F Nat × F Nat) := [
  (risk,risk),(risk,except riskCore (a 3)),(risk,except riskCore (.either (a 5) (a 6))),
  (ride,ride),(ride,except (both riskCore (a 3)) (a 5)),(nowClaim,duty),
  (stopRule,topF 0),(five,both five (a 5))]
def inspect (p : F Nat × F Nat) := (gap p.1 p.2,terms (except p.1 p.2) true)
def table := pairs.flatMap fun p => [inspect p,inspect p.swap]
theorem calibration :
    table = [(false,5),(false,5),(false,4),(true,5),(true,5),(true,5),
      (false,6),(false,6),(false,5),(true,6),(false,5),(true,6),
      (false,1),(true,2),(true,6),(false,5)] := by decide
#eval table.map fun p => [p.1.toNat,p.2]
end Cost42

#print axioms Cost42.productSize
#print axioms Cost42.costExact
#print axioms Cost42.one
#print axioms Cost42.many
#print axioms Cost42.easyWitness
#print axioms Cost42.switchExact
#print axioms Cost42.calibration
