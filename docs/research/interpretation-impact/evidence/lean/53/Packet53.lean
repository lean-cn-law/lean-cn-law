import Submission53
namespace Packet53
open Text31 Source42 Signal53 Pilot53 Acceptance53 Submission53 Submit53
/-- The expected values must come from the external intake record. Typed
equality checks transmission, not the authenticity of the supplying party. -/
structure Context where
  snapshot : String
  question : Head
  role : String
  seed : Bool
  rules : List (F Bool)
  deriving DecidableEq

def expected : Context := ⟨"5618e02872c79a309d7a89acf0013160bcb8500f",h,
  "pedestrian-explicitly-signals-motorist-first",false,[]⟩
def joint (a b : Bool) (x : Receipt51.State Signal53.all R) :=
  locate a x && locate b x
def check (d : Data) (m : Context) (a b : Bool) :=
  decide (m = expected) && Frontier53.run Signal53.all book R [h] xs groups d (joint a b)

theorem twice (d : Data) (a b : Bool) :
    Frontier53.run Signal53.all book R [h] xs groups d (joint a b) = true ↔
      a = b ∧ test d a = true := by
  by_cases e : a = b
  · subst b
    have same : joint a a = locate a := by
      funext x
      simp [joint]
    simp [same,test]
  · have no : joint a b = (fun _ => false) := by
      funext x
      cases ha : locate a x <;> cases hb : locate b x
      · simp [joint,ha]
      · simp [joint,ha]
      · simp [joint,hb]
      · exact (e ((of_decide_eq_true ha).symm.trans (of_decide_eq_true hb))).elim
    simp [e,no,Frontier53.run,xs]

theorem bound (d : Data) (keyed : d.key = key) (m : Context) (a b : Bool) :
    check d m a b = true ↔ m = expected ∧ a = b ∧
      validFile Signal53.all law v R live [h] d expected.seed expected.rules queryH () (material a) := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq,twice,actual d keyed]
  exact Iff.rfl

theorem reject (d : Data) (a b : Bool) (e : a ≠ b) :
    check d expected a b = false := by
  have n : ¬Frontier53.run Signal53.all book R [h] xs groups d (joint a b) = true :=
    fun h => e ((twice d a b).mp h).1
  simp [check,Bool.eq_false_iff.mpr n]

def tests := [
    check signed expected true true,
    check signed expected false false,
    check signed { expected with snapshot := "other" } true true,
    check signed { expected with question := { h with target := .reduction } } true true,
    check signed { expected with role := "motorist-signals-pedestrian" } true true,
    check signed { expected with seed := true } true true,
    check signed { expected with rules := [.atom true] } true true,
    check signed expected false true,
    check signed expected true false,
    check short expected false false,
    check flipped expected false false]

theorem controls : tests = [true,true,false,false,false,false,false,false,false,false,false] := by
  decide

/-- Rebuild the key at intake. The author of the rows cannot supply it. -/
def bindRows (rows : List (Ledger51.Entry Signal53.all R [h] × Bool)) : Data :=
  ⟨key,rows⟩
def receive (rows : List (Ledger51.Entry Signal53.all R [h] × Bool)) (m : Context) (a b : Bool) :=
  check (bindRows rows) m a b
def foreignKey : Data := ⟨fun _ => false,short.rows⟩

theorem trustworthyKey (rows : List (Ledger51.Entry Signal53.all R [h] × Bool))
    (m : Context) (a b : Bool) :
    receive rows m a b = true ↔ m = expected ∧ a = b ∧
      validFile Signal53.all law v R live [h] (bindRows rows)
        expected.seed expected.rules queryH () (material a) := bound _ rfl _ _ _

theorem collapsedKey :
    check foreignKey expected false false = true ∧
    receive foreignKey.rows expected false false = false ∧
    receive signed.rows expected false false = true := by decide
end Packet53

#print axioms Packet53.twice
#print axioms Packet53.bound
#print axioms Packet53.reject
#print axioms Packet53.controls
#print axioms Packet53.trustworthyKey
#print axioms Packet53.collapsedKey
