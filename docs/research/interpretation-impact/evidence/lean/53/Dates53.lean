import Upstream53
import Rank53
namespace Dates53
open CnLaw.Interpretation
variable {K : Type}

def test (a : AuthorityBasis) (s : CandidateStatus) : Candidate Bool :=
  { id := "technical-slice", provisionId := "scope-test", methods := [.literal],
    basis := a, status := s, applies := fun x => x = true, holds := fun _ => True }
def eligible (a : AuthorityBasis) (s : CandidateStatus) (d : Nat) (x : Bool) :=
  s.inCurrentRuleSet && a.activeOn d && x
def basis (d : Nat) (e : Option Nat) : AuthorityBasis :=
  {kind := .counterfactualOrDraft,sourceTitle := "technical-window",effectiveDate := some d,endDate := e}
def supports (windows : AuthorityBasis → Prop) (key : Nat → K) :=
  ∀ d e, key d = key e → ∀ a, windows a → ∀ s x,
    (test a s).eligibleAt d x ↔ (test a s).eligibleAt e x

theorem connects (a : AuthorityBasis) (s : CandidateStatus) (d : Nat) (x : Bool) :
    eligible a s d x = true ↔ (test a s).eligibleAt d x := by
  simp [eligible,test,Candidate.eligibleAt,Candidate.isCurrent,and_assoc]

theorem minimal (windows : AuthorityBasis → Prop) (key : Nat → K) :
    supports windows key ↔ ∀ d e, key d = key e → ∀ a, windows a →
      a.activeOn d = a.activeOn e := by
  constructor
  · intro h d e k a w
    have r := h d e k a w .admissibleOpen true
    rw [← connects,← connects] at r
    simp [eligible,CandidateStatus.inCurrentRuleSet] at r
    exact r
  · intro h d e k a w s x
    rw [← connects,← connects,eligible,eligible,h d e k a w]

def profile (xs : List AuthorityBasis) (d : Nat) := xs.map fun a => a.activeOn d
theorem finiteWindows (xs : List AuthorityBasis) (key : Nat → K) :
    supports (fun a => a ∈ xs) key ↔
      ∀ d e, key d = key e → profile xs d = profile xs e := by
  exact (minimal _ _).trans (forall_congr' fun _ => forall_congr' fun _ =>
    imp_congr Iff.rfl List.map_inj_left.symm)

theorem dateNeeded (windows : AuthorityBasis → Prop)
    (openStarts : ∀ d, windows (basis d none)) (key : Nat → K) :
    supports windows key ↔ ∀ d e, key d = key e → d = e := by
  rw [minimal]
  constructor
  · intro h d e k
    have de := h d e k _ (openStarts d)
    have ed := h e d k.symm _ (openStarts e)
    simp [basis,AuthorityBasis.activeOn] at de ed
    omega
  · intro h d e k a _
    rw [h d e k]

def base := basis 20200101 (some 20210101)
def revised := basis 20200701 (some 20210101)
theorem delayed :
    profile [base] 20200101 = profile [base] 20200701 ∧
    eligible revised .admissibleOpen 20200101 true = false ∧
    eligible revised .admissibleOpen 20200701 true = true ∧
    eligible base .admissibleOpen 20210101 true = false ∧
    eligible base .unverified 20200101 true = false := by decide

theorem oldCannotCover :
    ¬supports (fun a => a ∈ [base,revised]) (profile [base]) := by
  intro h
  have q := (minimal _ _).mp h _ _ delayed.1 revised (by simp)
  have no : revised.activeOn 20200101 ≠ revised.activeOn 20200701 := by decide
  exact no q

theorem masked (a : AuthorityBasis) (d e : Nat) :
    eligible a .unverified d true = eligible a .unverified e true ∧
    eligible a .admissibleOpen d false = eligible a .admissibleOpen e false := by
  simp [eligible,CandidateStatus.inCurrentRuleSet]
end Dates53

#print axioms Dates53.connects
#print axioms Dates53.minimal
#print axioms Dates53.finiteWindows
#print axioms Dates53.dateNeeded
#print axioms Dates53.delayed
#print axioms Dates53.oldCannotCover
#print axioms Dates53.masked
