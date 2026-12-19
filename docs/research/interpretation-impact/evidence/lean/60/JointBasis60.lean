import Basis60
import Lane60
namespace JointBasis60
open Basis60 Residual60 Lane60
abbrev K := Fin 11
def keys : List K := [0,1,2,3,4,5,6,7,8,9,10]
def team : List K := [5,6,9,10]
def code (k : K) (x : File) : Bool :=
  match k.val with
  | 0 => x.online
  | 1 => x.requested
  | 2 => x.jointMotion
  | 3 => x.n.submitted
  | 4 => x.n.formOnly
  | 5 => x.n.aligned
  | 6 => x.n.meets
  | 7 => x.e.submitted
  | 8 => x.e.formOnly
  | 9 => x.e.aligned
  | _ => x.e.meets
def decode (i : Nat) : File :=
  ⟨i.testBit 0,i.testBit 1,i.testBit 2,⟨i.testBit 3,i.testBit 4,i.testBit 5,i.testBit 6⟩,
      ⟨i.testBit 7,i.testBit 8,i.testBit 9,i.testBit 10⟩⟩
def noneYet (_ : File) := ()
def raw (_ : File) := True
def filed (x : File) := joint x = true
def gap (x : File) := joint x && (nProof x != eProof x)
theorem precise (x : File) :
    gap x = true ↔ result x .lane ≠ result x .both := by
  rw [pivotIff]
  simp [gap,on]
theorem rawOK : Safe raw noneYet gap code keys := by
  intro x y _ _ _ h
  have a : x.online = y.online := h 0 (by decide)
  have b : x.requested = y.requested := h 1 (by decide)
  have c : x.jointMotion = y.jointMotion := h 2 (by decide)
  have d : x.n.submitted = y.n.submitted := h 3 (by decide)
  have e : x.n.formOnly = y.n.formOnly := h 4 (by decide)
  have f : x.n.aligned = y.n.aligned := h 5 (by decide)
  have g : x.n.meets = y.n.meets := h 6 (by decide)
  have i : x.e.submitted = y.e.submitted := h 7 (by decide)
  have j : x.e.formOnly = y.e.formOnly := h 8 (by decide)
  have l : x.e.aligned = y.e.aligned := h 9 (by decide)
  have m : x.e.meets = y.e.meets := h 10 (by decide)
  simp only [gap,joint,nScope,eScope,only,nProof,eProof,proof,a,b,c,d,e,f,g,i,j,l,m]
theorem reduce (x : File) (hx : filed x) : gap x = (proof x.n != proof x.e) := by
  have req : x.requested = true := by simp [filed,joint,eScope] at hx; exact hx.2.1.2
  simp [gap,show joint x = true from hx,eProof,nProof,req]
theorem filedOK : Safe filed noneYet gap code team := by
  intro x y a b _ h
  have f : x.n.aligned = y.n.aligned := h 5 (by decide)
  have g : x.n.meets = y.n.meets := h 6 (by decide)
  have l : x.e.aligned = y.e.aligned := h 9 (by decide)
  have m : x.e.meets = y.e.meets := h 10 (by decide)
  simp only [reduce x a,reduce y b,proof,f,g,l,m]
def pair (k : K) : Nat × Nat :=
  match k.val with
  | 0 => (510,511)
  | 1 => (509,511)
  | 2 => (507,511)
  | 3 => (503,511)
  | 4 => (495,511)
  | 5 => (479,511)
  | 6 => (447,511)
  | 7 => (383,511)
  | 8 => (255,511)
  | 9 => (1439,1951)
  | _ => (927,1951)
def a (k : K) := decode (pair k).1
def b (k : K) := decode (pair k).2
theorem evidence : ∀ k : K, gap (a k) ≠ gap (b k) ∧
    (∀ i : K, i ≠ k → code i (a k) = code i (b k)) ∧
    (k ∈ team → joint (a k) = true ∧ joint (b k) = true) := by decide
theorem pinsAll : Pins raw noneYet gap code keys := by
  intro k _
  exact ⟨a k,b k,trivial,trivial,rfl,(evidence k).1,(evidence k).2.1⟩
theorem pinsTeam : Pins filed noneYet gap code team := by
  intro k hm
  obtain ⟨ha,hb⟩ := (evidence k).2.2 hm
  exact ⟨a k,b k,ha,hb,rfl,(evidence k).1,(evidence k).2.1⟩
theorem minimum (s : List K) :
    (Safe raw noneYet gap code s ↔ keys ⊆ s) ∧
    (Safe filed noneYet gap code s ↔ team ⊆ s) :=
  ⟨sandwich (fun _ m => m) rawOK pinsAll s,sandwich (fun _ m => m) filedOK pinsTeam s⟩
theorem lower (s : List K) :
    (Safe raw noneYet gap code s → 11 ≤ s.length) ∧
    (Safe filed noneYet gap code s → 4 ≤ s.length) :=
  ⟨(leastCost rawOK pinsAll (by decide)).2 s,(leastCost filedOK pinsTeam (by decide)).2 s⟩
def localOK (s : List K) :=
  ∀ y, filed y → (∀ k ∈ s, code k (decode 415) = code k y) → gap y = false
theorem corners :
    gap (decode 415) = false ∧ joint (decode 415) = true ∧
    joint (decode 511) = true ∧ gap (decode 511) = true ∧
    joint (decode 1951) = true ∧ gap (decode 1951) = true ∧
    (∀ i : K, i ≠ 5 → i ≠ 6 → code i (decode 415) = code i (decode 511)) ∧
    (∀ i : K, i ≠ 9 → i ≠ 10 → code i (decode 415) = code i (decode 1951)) := by decide
theorem exactLocal (s : List K) :
    localOK s ↔ (5 ∈ s ∨ 6 ∈ s) ∧ (9 ∈ s ∨ 10 ∈ s) := by
  obtain ⟨_,_,n,ng,e,eg,p,q⟩ := corners
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction
      intro none
      have k := h (decode 511) n fun i m => p i
        (fun z => none (Or.inl (z ▸ m))) (fun z => none (Or.inr (z ▸ m)))
      rw [ng] at k
      cases k
    · apply Classical.byContradiction
      intro none
      have k := h (decode 1951) e fun i m => q i
        (fun z => none (Or.inl (z ▸ m))) (fun z => none (Or.inr (z ▸ m)))
      rw [eg] at k
      cases k
  · rintro ⟨l,r⟩ y hy eq
    have left : proof y.n = false := by
      rcases l with m | m
      · have z : false = y.n.aligned := eq 5 m
        simp [proof,← z]
      · have z : false = y.n.meets := eq 6 m
        simp [proof,← z]
    have right : proof y.e = false := by
      rcases r with m | m
      · have z : false = y.e.aligned := eq 9 m
        simp [proof,← z]
      · have z : false = y.e.meets := eq 10 m
        simp [proof,← z]
    simp [reduce y hy,left,right]
theorem two : localOK [5,9] ∧ ¬ localOK [] ∧ ∀ k, ¬ localOK [k] := by
  refine ⟨(exactLocal _).mpr (by decide),fun h => ?_,fun k h => ?_⟩
  · have x := (exactLocal _).mp h
    simp at x
  · have x := (exactLocal _).mp h
    simp at x
    grind
end JointBasis60

#print axioms JointBasis60.precise
#print axioms JointBasis60.rawOK
#print axioms JointBasis60.reduce
#print axioms JointBasis60.filedOK
#print axioms JointBasis60.evidence
#print axioms JointBasis60.pinsAll
#print axioms JointBasis60.pinsTeam
#print axioms JointBasis60.minimum
#print axioms JointBasis60.lower
#print axioms JointBasis60.corners
#print axioms JointBasis60.exactLocal
#print axioms JointBasis60.two
