import Consequence

/- Rules 31 and 32. 'named' = award made, no contract; 'signed' = signed
   but not yet performed. Replaying a record is separate from reconstructing
   these facts; the latter needs independent evidence. -/
namespace S2Route
open RuleGauge RuleGauge.Contest

def clearFor (e : Evidence) : Prop :=
  e.withdrawalWritten = false ∧ rejectGround e = false ∧ e.findings = some true

theorem gate_iff (e : Evidence) (s : Subject) (p : Phase) (i : Impact)
    (a : Alternatives) (loss : Bool) (out : Outcome) :
    dispose e s p i a loss = .upheld out ↔ clearFor e ∧ resolve s p i a loss = out := by
  unfold dispose clearFor
  cases w : e.withdrawalWritten <;> cases g : rejectGround e <;>
    by_cases h : e.findings = some true <;> simp [h]

theorem waived_alone (s : Subject) (p : Phase) (i : Impact) (a : Alternatives) (b : Bool) :
    let e : Evidence := {respondentSubmitted := false}
    waivedExplanation e = true ∧ dispose e s p i a b = .awaitInvestigation := by
  exact ⟨rfl,rfl⟩

-- The two tests concern different lists. A previously selected bidder
-- cannot select itself, even if it is still counted for the threshold.
def countOK (a : Alternatives) := 0 < a.threshold ∧ a.threshold ≤ a.counted.length
def poolOK (a : Alternatives) :=
  ∃ n, n ∈ a.recommended ∧ n ≠ a.original ∧ n ∈ a.qualified ∧ n ∉ a.unavailable

theorem pool_nonempty (a : Alternatives) : a.pool.isEmpty = false ↔ poolOK a := by
  have eq : poolOK a ↔ ∃ n, n ∈ a.pool := by
    simp only [poolOK, pool_iff]
  rw [eq]
  cases a.pool <;> simp

theorem eligible (a : Alternatives) :
    a.replace = true ↔ countOK a ∧ poolOK a := by
  rw [← pool_nonempty a]
  simp [Alternatives.replace, Alternatives.meets,countOK]

theorem replacement_gate (e : Evidence) (s : Subject) (p : Phase) (i : Impact)
    (a : Alternatives) (loss : Bool) :
    (∃ o, dispose e s p i a loss = .upheld o ∧ o.replaces = true) ↔
    clearFor e ∧ (s = .procedure ∨ s = .result) ∧ (p = .named ∨ p = .signed) ∧
       i ≠ .none ∧ countOK a ∧ poolOK a := by
  constructor
  · rintro ⟨o,h,yes⟩
    obtain ⟨gate,rfl⟩ := (gate_iff ..).mp h
    obtain ⟨hs,hp,hi,ha⟩ := (replace_iff ..).mp yes
    exact ⟨gate,hs,hp,hi,(eligible a).mp ha⟩
  · rintro ⟨gate,hs,hp,hi,ha⟩
    exact ⟨_,(gate_iff ..).mpr ⟨gate,rfl⟩,(replace_iff ..).mpr
      ⟨hs,hp,hi,(eligible a).mpr ha⟩⟩

-- These cases form a *domain* of an observation, not a default when
-- clearance, impact or status is unspecified. No arbitrary threshold.
inductive Docket where
  | file | process | result
  deriving DecidableEq, Repr
def asSubject : Docket → Subject
  | .file => .documents
  | .process => .procedure
  | .result => .result
def flexible : Docket → Bool
  | .file => false
  | _ => true

inductive Stage where
  | awarded | contracted
  deriving DecidableEq, Repr
def asPhase : Stage → Phase
  | .awarded => .named
  | .contracted => .signed

def effect : Stage → Bool → Outcome
  | .awarded, false => .invalidateRestart
  | .awarded, true => .invalidateReplace
  | .contracted, false => .rescindRestart
  | .contracted, true => .rescindReplace

def optionOf (s : Docket) (a : Alternatives) := flexible s && a.replace

theorem actual (e : Evidence) (s : Docket) (p : Stage) (i : Impact)
    (a : Alternatives) (loss : Bool) (ok : clearFor e) (hi : i ≠ .none) :
    dispose e (asSubject s) (asPhase p) i a loss =
      .upheld (effect p (optionOf s a)) := by
  apply (gate_iff ..).mpr
  refine ⟨ok,?_⟩
  cases s <;> cases p <;> cases alt : a.replace <;>
    simp [resolve,hi,outcome,asSubject,asPhase,optionOf,flexible,alt,effect]

theorem effect_iff (p q : Stage) (x y : Bool) :
    effect p x = effect q y ↔ p = q ∧ x = y := by
  cases p <;> cases q <;> cases x <;> cases y <;> simp [effect]

-- Equal outputs on these two ports are exactly a two-coordinate test.
theorem transfer_iff (e f : Evidence) (s t : Docket) (p q : Stage) (i j : Impact)
    (a b : Alternatives) (x y : Bool)
    (he : clearFor e) (hf : clearFor f) (hi : i ≠ .none) (hj : j ≠ .none) :
    dispose e (asSubject s) (asPhase p) i a x =
      dispose f (asSubject t) (asPhase q) j b y ↔
        p = q ∧ optionOf s a = optionOf t b := by
  rw [actual e s p i a x he hi, actual f t q j b y hf hj, Disposal.upheld.injEq, effect_iff]

-- A real connection to the frozen first-stage theorem. The reverse
-- implication is *inside the model*, not permission to infer a contract fact.
theorem file_gate (e : Evidence) (p : Phase) (i : Impact)
    (a : Alternatives) (loss : Bool) :
    dispose e .documents p i a loss = .upheld .invalidateRestart ↔
      clearFor e ∧ i ≠ .none ∧ p = .named := by
  rw [JMOutcome.invalidate_iff]
  simp only [clearFor,and_assoc]

def can : Alternatives := ⟨[1,2,3,4], 3, 1, [1,2], [1]⟩
def few : Alternatives := ⟨[1,2,3], 3, 1, [1,2], [1]⟩
def noNext : Alternatives := ⟨[1,2,3,4], 3, 1, [1], [1]⟩
def neither : Alternatives := ⟨[1,2,3], 3, 1, [1], [1]⟩

theorem four_cells :
    (can.meets, !can.pool.isEmpty, can.replace) = (true,true,true) ∧
    (few.meets, !few.pool.isEmpty, few.replace) = (false,true,false) ∧
    (noNext.meets, !noNext.pool.isEmpty, noNext.replace) = (true,false,false) ∧
    (neither.meets, !neither.pool.isEmpty, neither.replace) = (false,false,false) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

-- The enrollment threshold may not be taken from the raw list length.
theorem repeated_and_unknown :
    let repeated : Alternatives := ⟨[1,2,2,3],3,1,[2],[1]⟩
    let zero : Alternatives := ⟨[1,2,3],0,1,[2],[]⟩
    repeated.qualified.length ≥ repeated.threshold ∧ repeated.meets = false ∧
      zero.replace = false ∧ can.replace = true := by
  exact ⟨by decide,rfl,rfl,rfl⟩

theorem cannot_infer_eligibility (e : Evidence) (he : clearFor e) :
    dispose e .documents .named .possible can false =
      dispose e .documents .named .possible few false ∧
    dispose e .result .named .possible can false ≠
      dispose e .result .named .possible few false := by
  exact ⟨(transfer_iff e e .file .file .awarded .awarded .possible .possible
      can few false false he he (by decide) (by decide)).mpr ⟨rfl,rfl⟩,
    fun eq => Bool.noConfusion (show true = false from
      ((transfer_iff e e .result .result .awarded .awarded .possible .possible
      can few false false he he (by decide) (by decide)).mp eq).2)⟩
end S2Route
