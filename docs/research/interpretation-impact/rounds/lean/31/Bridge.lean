namespace Bridge31
open Feed31 Text31 Atom28 CnLaw.Semantics.LiquidatedDamagesAdjustment
open CnLaw.Examples.GuidingCases CnLaw.Interpretation

def fires (x : Key → Bool) (r : Head × Cue Key) := eval x (compile r).2
theorem sole (x : Key → Bool) :
    fires x objection = true ↔ (x .invoked = true ∧ x .other = false) ∧ x .clause = true := by
  simp [fires,compile,objection,Text31.lower,eval,and_assoc,and_comm]
theorem strict (a l : Nat) : above a l = isExcessiveLd a l := rfl
def ledger (x : LdAdjustmentInput) : Key → Bool
  | .requested => x.request == .decrease
  | .malicious => x.maliciousBreach
  | .clause => x.noAdjustmentClause
  | _ => false
theorem usual (x : LdAdjustmentInput) :
    fires (ledger x) ordinary = ordinarilyDenyReduction x := rfl

def award (a : Option Nat) : LdAdjustmentInput := ⟨some 130,100,.decrease,false,true,a⟩
theorem notJudgment :
    ordinarilyDenyReduction (award (some 129)) = true ∧
    ordinarilyDenyReduction (award (some 130)) = true ∧
    adjustedLdReferenceFen (award (some 129)) = some 129 ∧
    adjustedLdReferenceFen (award (some 130)) = some 130 ∧
    adjustedLdReferenceFen (award none) = none ∧
    adjustedLdReferenceFen (award (some 131)) = none := by decide
theorem referenceGap :
    let a : Key → Bool := fun k => k == .requested || k == .over
    let b : Key → Bool := fun k => a k || k == .excessiveLegal
    fires a threshold = true ∧ fires b threshold = true ∧
    fires a mayReduce = false ∧ fires b mayReduce = true := by decide

def traffic (e : Encounter) : Key → Bool
  | .moving => moving e
  | .stationary => !moving e
  | .signal => e.signal
  | _ => false
theorem duty (e : Encounter) : fires (traffic e) stop = stopDuty e := by
  cases e with
  | mk m s => cases m <;> cases s <;> decide

def live (e : Stream189) : Key → Bool
  | .exclusive => decide (e.activeExclusive = some true)
  | .similar => decide (e.similarElsewhere = some true)
  | .confirmedNoConsent => decide (e.consent = some false)
  | .requested => decide (e.reductionRequested = some true)
  | .lossHard => decide (e.lossHardToDetermine = some true)
  | _ => false
theorem reference (e : Stream189) : route189 e = .mayConsiderBenefit ↔
    fires (live e) income = true ∧ e.benefitEstablished = some true := by
  rw [Bridge27.benefit]
  simp [fires,compile,income,Text31.lower,eval,live,and_assoc]
theorem nonconsent :
    route189 {sample189 with consent := none} = .missing ∧
    route189 {sample189 with consent := some true} = .outside ∧
    route189 sample189 = .mayConsiderBenefit ∧
    fires (live {sample189 with benefitEstablished := none}) income = true ∧
    route189 {sample189 with benefitEstablished := none} = .benefitEvidenceNeeded := by decide

-- Only this observation, at this day, on this record.
variable {C W : Type}
def registered (xs : List (Candidate C)) (d : Nat) (f : C) (p : Prop) :=
  ∃ c ∈ xs, c.eligibleAt d f ∧ (c.holds f ↔ p)
def outside (D : W → Prop) (q : W → Prop) (p : Prop) :=
  ∃ w, D w ∧ (q w ↔ p)
theorem consensus (xs : List (Candidate C)) (d : Nat) (f : C) (p : Prop) :
    ConclusionAt xs d f p ↔ registered xs d f p ∧ ¬registered xs d f (¬p) := by
  classical
  constructor
  · rintro ⟨⟨c,m,h⟩,a⟩
    refine ⟨⟨c,m,h,a c m h⟩,?_⟩
    rintro ⟨b,t,u,v⟩
    have e := (a b t u).symm.trans v
    exact (e.mp (e.mpr (fun z => (e.mp z) z))) (e.mpr (fun z => (e.mp z) z))
  · rintro ⟨⟨c,m,h,_⟩,a⟩
    refine ⟨⟨c,m,h⟩,fun b t u => ?_⟩
    by_cases v : b.holds f
    · exact iff_of_true v (by
        exact Classical.byContradiction fun g => a ⟨b,t,u,iff_of_true v g⟩)
    · exact iff_of_false v (fun g => a ⟨b,t,u,iff_of_false v (fun k => k g)⟩)

theorem transport (xs : List (Candidate C)) (d : Nat) (f : C)
    (D : W → Prop) (q : W → Prop)
    (cover : ∀ t, registered xs d f t ↔ outside D q t) (p : Prop) :
    ConclusionAt xs d f p ↔ outside D q p ∧ ¬outside D q (¬ p) := by
  rw [consensus,cover,cover]

def toy (b : Bool) : Candidate Unit :=
  { id := if b then "s1" else "s2", provisionId := "demo", methods := []
    basis := ⟨.guidingCase,"synthetic","",some 20250101,some 20260101,""⟩
    status := .admissibleOpen, applies := fun _ => True, holds := fun _ => b = true }
theorem hidden :
    ConclusionAt [toy true] 20250101 () True ∧
    ¬ ConclusionAt [toy true,toy false] 20250101 () True ∧
    ¬ ConclusionAt [toy true,toy false] 20250101 () False ∧
    ¬ ConclusionAt [toy true] 20260101 () True := by
  refine ⟨⟨⟨toy true,List.mem_cons_self,⟨rfl,rfl,True.intro⟩⟩,?_⟩,?_,?_,?_⟩
  · intro c k _
    rw [List.mem_singleton.mp k]
    exact iff_of_true rfl True.intro
  · intro h
    exact Bool.false_ne_true ((h.2 (toy false) (by simp) ⟨rfl,rfl,True.intro⟩).mpr True.intro)
  · intro h
    exact (h.2 (toy true) List.mem_cons_self ⟨rfl,rfl,True.intro⟩).mp rfl
  · rintro ⟨⟨c,m,e⟩,_⟩
    rw [List.mem_singleton.mp m] at e
    exact Bool.false_ne_true e.2.1
theorem compare :
    NodeObservation.compareKnown (none : Option Bool) (some true) = .unresolved ∧
    NodeObservation.compareKnown (some true) (some false) = .distinguished := by decide

def fields (m : Nat) : Key → Bool
  | .clause => m.testBit 0
  | .invoked => m.testBit 1
  | .other => m.testBit 2
  | .requested => m.testBit 3
  | .malicious => m.testBit 4
  | .over => m.testBit 5
  | _ => false
def report (m : Nat) : Nat :=
  let x := fields m
  if (x .invoked && !x .clause) || (m.testBit 6 && !x .requested) then 16 else
    (fires x objection).toNat + 2*(fires x ordinary).toNat +
      4*(fires x threshold).toNat + 8*(m.testBit 6).toNat
#eval "table:" ++ reprStr ((List.range 128).map report)
#eval "edge:" ++ reprStr ([129,130,131].map fun a => (above a 100).toNat)
end Bridge31

#print axioms Bridge31.sole
#print axioms Bridge31.strict
#print axioms Bridge31.usual
#print axioms Bridge31.notJudgment
#print axioms Bridge31.referenceGap
#print axioms Bridge31.duty
#print axioms Bridge31.reference
#print axioms Bridge31.nonconsent
#print axioms Bridge31.consensus
#print axioms Bridge31.transport
#print axioms Bridge31.hidden
#print axioms Bridge31.compare
