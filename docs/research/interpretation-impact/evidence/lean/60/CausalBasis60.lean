import Basis60
import Civil60
namespace CausalBasis60
open Basis60 Residual60 Civil60
abbrev K := Fin 10
def all : List K := [0,1,2,3,4,5,6,7,8,9]
def five : List K := [0,6,7,8,9]
def code (k : K) (x : Causes) : Bool :=
  match k.val with
  | 0 => x.other
  | 1 => x.missingN
  | 2 => x.asked
  | 3 => x.missingE
  | 4 => x.noticed
  | 5 => x.understood
  | 6 => x.nn
  | 7 => x.ne
  | 8 => x.en
  | _ => x.ee
def decode (n : Nat) : Causes :=
  ⟨n.testBit 0,n.testBit 1,n.testBit 2,n.testBit 3,n.testBit 4,n.testBit 5,
   n.testBit 6,n.testBit 7,n.testBit 8,n.testBit 9⟩
def noneYet (_ : Causes) := ()
def label (x : Causes) :=
  [mayClaim x false false,mayClaim x false true,mayClaim x true false,mayClaim x true true]
def guard (x : Causes) : Bool :=
  (!x.missingE || x.asked) &&
  (!x.nn || (x.missingN && !x.noticed)) && (!x.ne || (x.missingN && !x.understood)) &&
  (!x.en || (x.missingE && !x.noticed)) && (!x.ee || (x.missingE && !x.understood))
def valid (x : Causes) := guard x = true
def raw (_ : Causes) := True
def reduced (x : Causes) (cross both : Bool) :=
  x.other && required both (x.nn || (cross && x.en)) (x.ee || (cross && x.ne))
theorem reduce (x : Causes) (ok : valid x) (cross both : Bool) :
    mayClaim x cross both = reduced x cross both := by
  have n : witnessN x cross = (x.nn || (cross && x.en)) := by
    simp [valid,guard,witnessN,missingExplanation] at ok ⊢
    grind
  have e : witnessE x cross = (x.ee || (cross && x.ne)) := by
    simp [valid,guard,witnessE,missingExplanation] at ok ⊢
    grind
  simp only [mayClaim,n,e,reduced]
theorem sufficient : Safe valid noneYet label code five := by
  intro x y a b _ h
  have e0 : x.other = y.other := h 0 (by decide)
  have e6 : x.nn = y.nn := h 6 (by decide)
  have e7 : x.ne = y.ne := h 7 (by decide)
  have e8 : x.en = y.en := h 8 (by decide)
  have e9 : x.ee = y.ee := h 9 (by decide)
  simp only [label,reduce x a,reduce y b,reduced,e0,e6,e7,e8,e9]
theorem allOK : Safe raw noneYet label code all := by
  intro x y _ _ _ h
  have a : x.other = y.other := h 0 (by decide)
  have b : x.missingN = y.missingN := h 1 (by decide)
  have c : x.asked = y.asked := h 2 (by decide)
  have d : x.missingE = y.missingE := h 3 (by decide)
  have e : x.noticed = y.noticed := h 4 (by decide)
  have f : x.understood = y.understood := h 5 (by decide)
  have g : x.nn = y.nn := h 6 (by decide)
  have i : x.ne = y.ne := h 7 (by decide)
  have j : x.en = y.en := h 8 (by decide)
  have l : x.ee = y.ee := h 9 (by decide)
  cases x; cases y; congr 1; simp_all
def pair (k : K) : Nat × Nat :=
  match k.val with
  | 0 => (66,67)
  | 1 => (65,67)
  | 2 => (265,269)
  | 3 => (261,269)
  | 4 => (67,83)
  | 5 => (131,163)
  | 6 => (3,67)
  | 7 => (3,131)
  | 8 => (13,269)
  | _ => (13,525)
def a (k : K) := decode (pair k).1
def b (k : K) := decode (pair k).2
theorem evidence : ∀ k : K, label (a k) ≠ label (b k) ∧
    (∀ i : K, i ≠ k → code i (a k) = code i (b k)) ∧
    (k ∈ five → guard (a k) = true ∧ guard (b k) = true) := by decide
theorem pinsAll : Pins raw noneYet label code all := by
  intro k _
  exact ⟨a k,b k,trivial,trivial,rfl,(evidence k).1,(evidence k).2.1⟩
theorem pinsFive : Pins valid noneYet label code five := by
  intro k hm
  obtain ⟨ha,hb⟩ := (evidence k).2.2 hm
  exact ⟨a k,b k,ha,hb,rfl,(evidence k).1,(evidence k).2.1⟩
theorem exactMinimum (s : List K) :
    (Safe raw noneYet label code s ↔ all ⊆ s) ∧
    (Safe valid noneYet label code s ↔ five ⊆ s) :=
  ⟨sandwich (fun _ m => m) allOK pinsAll s,sandwich (fun _ m => m) sufficient pinsFive s⟩
theorem lower (s : List K) :
    (Safe raw noneYet label code s → 10 ≤ s.length) ∧
    (Safe valid noneYet label code s → 5 ≤ s.length) :=
  ⟨(leastCost allOK pinsAll (by decide)).2 s,(leastCost sufficient pinsFive (by decide)).2 s⟩
-- Omitting the guarantee on a causal link invalidates the five-bit projection.
theorem offDomain : valid (decode 67) ∧ ¬ valid (decode 65) ∧
    (∀ k : K, k ∈ five → code k (decode 67) = code k (decode 65)) ∧
    label (decode 67) ≠ label (decode 65) := by
  unfold valid
  decide
end CausalBasis60

#print axioms CausalBasis60.reduce
#print axioms CausalBasis60.sufficient
#print axioms CausalBasis60.allOK
#print axioms CausalBasis60.evidence
#print axioms CausalBasis60.pinsAll
#print axioms CausalBasis60.pinsFive
#print axioms CausalBasis60.exactMinimum
#print axioms CausalBasis60.lower
#print axioms CausalBasis60.offDomain
