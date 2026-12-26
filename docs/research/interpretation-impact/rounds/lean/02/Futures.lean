-- Standalone extract from Shinyeiceblue/lean-cn-law at 7ba0af1d955993fd80de967c65b47b45089245c0.
-- CnLaw/Kernel/Organization.lean 45-51, 58-62, 72-79.
-- CnLaw/Semantics/Economic/FinancialRegulation/Futures/SupervisionMeasures.lean
-- 464-469, 473-474, 541-547, 552-554, 559-561, 566-568.
-- Project attributes and namespaces omitted. Models below retain their original fields.
inductive FactStatus where
  | established
  | negated
  | undetermined
  deriving DecidableEq, Repr, Inhabited

namespace FactStatus
def and : FactStatus → FactStatus → FactStatus
  | .negated, _ => .negated
  | _, .negated => .negated
  | .established, .established => .established
  | _, _ => .undetermined
def not : FactStatus → FactStatus
  | .established => .negated
  | .negated => .established
  | .undetermined => .undetermined

def all : List FactStatus → FactStatus
  | [] => .established
  | x :: xs => and x (all xs)
end FactStatus

structure ReleaseReview where
  measuresInPlace : FactStatus
  rectifiedCompliant : FactStatus
  verificationCompleted : FactStatus
  daysSinceVerification : Nat
  released : FactStatus

def releaseObligation (r : ReleaseReview) : FactStatus :=
  FactStatus.all [r.measuresInPlace, r.rectifiedCompliant, r.verificationCompleted]

structure ClearedCase where
  review : ReleaseReview
  investigationClosed : FactStatus
  violationFound : FactStatus
  rectificationNeeded : FactStatus
  releaseApplication : FactStatus
  releaseApproval : FactStatus

def clearedBasisRelease (c : ClearedCase) : FactStatus :=
  FactStatus.all [c.review.measuresInPlace, c.investigationClosed,
    c.violationFound.not, c.rectificationNeeded.not]

def analogyRelease (c : ClearedCase) : FactStatus :=
  FactStatus.all [c.review.measuresInPlace, c.investigationClosed,
    c.violationFound.not, c.review.verificationCompleted]

def applicationRelease (c : ClearedCase) : FactStatus :=
  FactStatus.all [c.review.measuresInPlace, c.investigationClosed,
    c.violationFound.not, c.releaseApplication, c.releaseApproval]

-- Independent research claims. No reading is promoted to current law.
open FactStatus

def unanimous (c : ClearedCase) (s : FactStatus) : Prop :=
  releaseObligation c.review = s ∧ clearedBasisRelease c = s ∧
  analogyRelease c = s ∧ applicationRelease c = s

theorem yesAnd (x y : FactStatus) :
    x.and y = established ↔ x = established ∧ y = established := by
  cases x <;> cases y <;> decide

theorem noAnd (x y : FactStatus) :
    x.and y = negated ↔ x = negated ∨ y = negated := by
  cases x <;> cases y <;> decide

theorem notStatus (x : FactStatus) :
    (x.not = established ↔ x = negated) ∧ (x.not = negated ↔ x = established) := by
  cases x <;> decide

theorem unanimousYes (c : ClearedCase) :
    unanimous c established ↔
      c.review.measuresInPlace = established ∧ c.review.rectifiedCompliant = established ∧
      c.review.verificationCompleted = established ∧ c.investigationClosed = established ∧
      c.violationFound = negated ∧ c.rectificationNeeded = negated ∧
      c.releaseApplication = established ∧ c.releaseApproval = established := by
  simp only [unanimous, releaseObligation, clearedBasisRelease, analogyRelease,
    applicationRelease, FactStatus.all, yesAnd, (notStatus _).1]
  grind

theorem unanimousNo (c : ClearedCase) :
    unanimous c negated ↔
      c.review.measuresInPlace = negated ∨
      (c.review.rectifiedCompliant = negated ∧ c.investigationClosed = negated) ∨
      (c.review.verificationCompleted = negated ∧ c.investigationClosed = negated) ∨
      (c.review.rectifiedCompliant = negated ∧ c.violationFound = established) ∨
      (c.review.verificationCompleted = negated ∧ c.violationFound = established) ∨
      (c.review.verificationCompleted = negated ∧ c.rectificationNeeded = established ∧
        c.releaseApplication = negated) ∨
      (c.review.verificationCompleted = negated ∧ c.rectificationNeeded = established ∧
        c.releaseApproval = negated) := by
  simp only [unanimous, releaseObligation, clearedBasisRelease, analogyRelease,
    applicationRelease, FactStatus.all, noAnd, (notStatus _).2]
  grind

def specimen (app approval : FactStatus) : ClearedCase :=
  ⟨⟨established, negated, negated, 1, negated⟩, established, negated,
    established, app, approval⟩

theorem unknownApproval :
    releaseObligation (specimen established undetermined).review = negated ∧
    clearedBasisRelease (specimen established undetermined) = negated ∧
    analogyRelease (specimen established undetermined) = negated ∧
    applicationRelease (specimen established undetermined) = undetermined ∧
    applicationRelease (specimen established negated) = negated ∧
    applicationRelease (specimen established established) = established := by decide

-- Synthetic mutation of C only. Does not amend the source model.
def omitApproval (c : ClearedCase) : FactStatus :=
  FactStatus.all [c.review.measuresInPlace, c.investigationClosed,
    c.violationFound.not, c.releaseApplication]

theorem omittedApprovalExact (c : ClearedCase) :
    (omitApproval c = established ∧ applicationRelease c = negated) ↔
    c.review.measuresInPlace = established ∧ c.investigationClosed = established ∧
    c.violationFound = negated ∧ c.releaseApplication = established ∧
    c.releaseApproval = negated := by
  simp only [omitApproval, applicationRelease, FactStatus.all, yesAnd, noAnd,
    (notStatus _).1, (notStatus _).2]
  grind

theorem overturned :
    unanimous (specimen established negated) negated ∧
      omitApproval (specimen established negated) = established := by
  unfold unanimous
  decide

-- Exact failure of a previous unanimous negative answer for this mutation.
theorem lostNoExact (c : ClearedCase) :
    (unanimous c negated ∧ omitApproval c = established) ↔
      c.review.measuresInPlace = established ∧ c.review.verificationCompleted = negated ∧
      c.investigationClosed = established ∧ c.violationFound = negated ∧
      c.rectificationNeeded = established ∧ c.releaseApplication = established ∧
      c.releaseApproval = negated := by
  rw [unanimousNo]
  simp only [omitApproval, FactStatus.all, yesAnd, (notStatus _).1]
  grind

-- Fixed scenario chosen for sensitivity. This is a technical filter only.
def narrow (c : ClearedCase) : Prop :=
  c.review.measuresInPlace = established ∧ c.review.rectifiedCompliant = negated ∧
  c.investigationClosed = established ∧ c.violationFound = negated ∧
  c.rectificationNeeded = negated

theorem narrowSplit (c : ClearedCase) (h : narrow c) :
    releaseObligation c.review = negated ∧ clearedBasisRelease c = established := by
  rcases h with ⟨hm,hr,hc,hw,hn⟩
  simp only [releaseObligation, clearedBasisRelease, FactStatus.all, hm, hr, hc, hw, hn]
  exact ⟨rfl,rfl⟩

theorem narrowChangeExact (c : ClearedCase) (h : narrow c) :
    (omitApproval c = established ∧ applicationRelease c = negated) ↔
      c.releaseApplication = established ∧ c.releaseApproval = negated := by
  rcases h with ⟨hm,_,hc,hw,_⟩
  rw [omittedApprovalExact]
  simp only [hm, hc, hw, true_and]

-- Agreement can still depend entirely on one missing fact.
def allAligned (m : FactStatus) : ClearedCase :=
  ⟨⟨m, established, established, 0, negated⟩, established, negated, negated,
    established, established⟩

theorem singleFact (m : FactStatus) : unanimous (allAligned m) m := by
  cases m <;> unfold unanimous <;> decide

#print axioms yesAnd
#print axioms noAnd
#print axioms notStatus
#print axioms unanimousYes
#print axioms unanimousNo
#print axioms unknownApproval
#print axioms omittedApprovalExact
#print axioms overturned
#print axioms lostNoExact
#print axioms narrowSplit
#print axioms narrowChangeExact
#print axioms singleFact

-- An unresolved case may hide a disagreement under a common completion.
theorem hiddenUnresolved :
    applicationRelease (specimen undetermined undetermined) = undetermined ∧
    omitApproval (specimen undetermined undetermined) = undetermined ∧
    applicationRelease (specimen established negated) = negated ∧
    omitApproval (specimen established negated) = established := by decide

-- A generic rule for a deleted conjunct in the independent completion model.
-- shared is the status of the other conjuncts. 'possible' assumes their truth
-- can be achieved together with the deleted conjunct being false.
def allows (x : FactStatus) (b : Bool) : Prop :=
  x = undetermined ∨ x = (if b then established else negated)

theorem completionDifference (shared deleted : FactStatus) :
    (∃ x y : Bool, allows shared x ∧ allows deleted y ∧ (x && y) ≠ x) ↔
    shared ≠ negated ∧ deleted ≠ established := by
  cases shared <;> cases deleted <;> simp [allows]

theorem sameButPotential (shared deleted : FactStatus) :
    (shared.and deleted = shared ∧ shared ≠ negated ∧ deleted ≠ established) ↔
      (shared = undetermined ∧ deleted = undetermined) := by
  cases shared <;> cases deleted <;> decide

theorem dropEquals (c : ClearedCase) :
    applicationRelease c = (omitApproval c).and c.releaseApproval := by
  have asso : ∀ a b d : FactStatus, a.and (b.and d) = (a.and b).and d := by
    intro a b d
    cases a <;> cases b <;> cases d <;> rfl
  have unit : ∀ a : FactStatus, a.and established = a := by
    intro a
    cases a <;> rfl
  simp only [applicationRelease, omitApproval, FactStatus.all, unit, asso]

theorem concealedApproval (c : ClearedCase) :
    (applicationRelease c = omitApproval c ∧
      ∃ x y : Bool, allows (omitApproval c) x ∧ allows c.releaseApproval y ∧ (x && y) ≠ x) ↔
      (omitApproval c = undetermined ∧ c.releaseApproval = undetermined) := by
  rw [dropEquals, completionDifference, sameButPotential]

#print axioms hiddenUnresolved
#print axioms completionDifference
#print axioms sameButPotential
#print axioms dropEquals
#print axioms concealedApproval
