namespace Model26
open CnLaw.Interpretation Cover26 Search26
open CnLaw.Semantics.LiquidatedDamagesAdjustment CnLaw.Semantics.TortLiabilityBoundaries
open CnLaw.Examples.GuidingCases
variable {X K : Type}

def scope (d : Nat) (c : Candidate X) (x : X) := c.eligibleAt d x ∧ c.holds x
theorem qualification (d e : Nat) (c f : Candidate X) (ok : (Unit → Prop) → Prop) :
    link (scope d c) (fun _ : Unit => scope e f) ok (fun i => i = ()) ↔
      (∃ x, scope d c x) ∧ ok (fun i => i = ()) ∧
        EquivalentOn (fun _ => True) (scope d c) (scope e f) := by
  rw [single]
  simp [EquivalentOn]

theorem rename (d : Nat) (c : Candidate X) (name : String) :
    EquivalentOn (fun _ => True) (scope d c) (scope d { c with id := name }) :=
  fun _ _ => Iff.rfl

theorem negativeBranch (d : Nat) (c : Candidate X) (x : X)
    (yes : c.eligibleAt d x) (h : ¬ c.holds x) :
    ¬ scope d c x ∧ ¬ scope d {c with applies := fun _ => False} x ∧
    ¬ ({c with applies := fun _ => False} : Candidate X).eligibleAt d x ∧ c.eligibleAt d x :=
  ⟨fun p => h p.2,fun p => p.1.2.2,fun p => p.2.2,yes⟩

-- Use a complete observation: the input, plus the outcome (including none).
abbrev Point := LdAdjustmentInput × Option Nat
def target (p : Point) := p.1.request ≠ .none ∧ adjustedLdReferenceFen p.1 = p.2
def direction (i : Bool) : AdjustmentRequest := if i then .increase else .decrease
def part (i : Bool) (p : Point) := p.1.request = direction i ∧ adjustedLdReferenceFen p.1 = p.2
def allKeys (_ : Bool) := True
def probe (i : Bool) (award : Option Nat := some 100) : LdAdjustmentInput :=
  ⟨some 100,100,direction i,false,false,award⟩
theorem splitMerge :
    link target part (fun _ => True) allKeys := by
  rw [evidence]
  refine ⟨⟨(probe true,some 100),by decide,by decide⟩,trivial,?_,?_,?_⟩
  · intro p h
    rcases h with ⟨r,v⟩
    cases t : p.1.request with
    | none => exact (r t).elim
    | increase => exact ⟨true,trivial,t,v⟩
    | decrease => exact ⟨false,trivial,t,v⟩
  · rintro i _ p ⟨r,v⟩
    exact ⟨by rw [r]; cases i <;> decide,v⟩
  · intro i _
    refine ⟨(probe i,some 100),?_,?_,?_⟩
    · cases i <;> unfold target <;> decide
    · cases i <;> unfold part <;> decide
    · intro j _ h
      have eq : direction i = direction j := h.1
      cases i <;> cases j <;> simp [direction] at eq ⊢

theorem missingMatters (i : Bool) : target (probe i none,none) ∧
    ¬ target (probe i none,some 0) := by
  cases i <;> unfold target <;> decide

theorem notSingle (i : Bool) : ¬ EquivalentOn (fun _ => True) target (part i) := by
  intro eq
  have t : target (probe (!i),some 100) := by cases i <;> unfold target <;> decide
  have z : direction (!i) = direction i := ((eq _ trivial).mp t).1
  cases i <;> simp [direction] at z

-- A complete panel covers three signatures, even though money ranges over Nat.
def panel : List Point := [(probe true,some 100),(probe false,some 100),(probe true,none)]
def keys := [true,false]
theorem represented : representative target part keys panel := by
  intro p
  by_cases q : target p
  · obtain ⟨i,_,u⟩ := (evidence _ _ _ _).mp splitMerge |>.2.2.1 p q
    refine ⟨(probe i,some 100),?_,?_,?_⟩
    · cases i <;> simp [panel]
    · have h : target (probe i,some 100) := by cases i <;> unfold target <;> decide
      exact iff_of_true q h
    · intro j _
      have v : adjustedLdReferenceFen (probe i) = some 100 := by cases i <;> decide
      change (_ ∧ _) ↔ (direction i = direction j ∧ adjustedLdReferenceFen (probe i) = some 100)
      exact ⟨fun h => ⟨u.1.symm.trans h.1,v⟩,fun h => ⟨u.1.trans h.1,u.2⟩⟩
  · have no : ¬ target (probe true,none) := by unfold target; decide
    refine ⟨(probe true,none),by simp [panel],iff_of_false q no,?_⟩
    intro j _
    have back := ((evidence _ _ _ _).mp splitMerge).2.2.2.1 j trivial
    exact iff_of_false (fun h => q (back p h)) (fun h => no (back _ h))

def tb (p : Point) := decide (p.1.request ≠ .none ∧ adjustedLdReferenceFen p.1 = p.2)
def pb (i : Bool) (p : Point) := decide (p.1.request = direction i ∧ adjustedLdReferenceFen p.1 = p.2)
theorem automatic : gen keys (runCheck tb pb (fun _ => true) panel) = [[true,false]] := by decide
theorem automaticIff (s : Bool → Prop) :
    link target part (fun _ => True) s ↔ s = allKeys := by
  have et : (fun x => tb x = true) = target := by funext x; simp [tb,target]
  have ep : (fun i x => pb i x = true) = part := by funext i x; simp [pb,part]
  have rep : representative (fun x => tb x = true) (fun i x => pb i x = true) keys panel := by
    rw [et,ep]; exact represented
  have e := complete keys panel tb pb (fun _ => true) (fun _ => True) (by simp) rep s
  rw [automatic] at e
  have h : sub s (sel keys) := by intro i _; cases i <;> simp [sel,keys]
  have u : sel [true,false] = allKeys := by funext i; cases i <;> simp [sel,allKeys]
  simp only [et,ep,List.mem_singleton,exists_eq_left,u,h,true_and] at e
  exact e.symm.trans eq_comm

theorem riskAll (i g : Bool) : selfRiskParticipantOutcome true true true i g = .noLiability ↔
    i = false ∧ g = false := by cases i <;> cases g <;> decide
theorem riskBlind : selfRiskParticipantOutcome true true true false false = .noLiability ∧
    selfRiskParticipantOutcome true true true false true ≠ .noLiability := by decide
theorem case90 : stopDuty gc90 = true ∧ moving gc90 = false ∧ stopDuty invited = false := by decide
theorem case189 : route189 sample189 = .mayConsiderBenefit ∧
    route189 {sample189 with benefitEstablished := none} = .benefitEvidenceNeeded := by decide
end Model26

#print axioms Model26.qualification
#print axioms Model26.rename
#print axioms Model26.negativeBranch
#print axioms Model26.splitMerge
#print axioms Model26.missingMatters
#print axioms Model26.notSingle
#print axioms Model26.represented
#print axioms Model26.automatic
#print axioms Model26.automaticIff
#print axioms Model26.riskAll
#print axioms Model26.riskBlind
#print axioms Model26.case90
#print axioms Model26.case189
