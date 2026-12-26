namespace Applications39
open CnLaw.Interpretation CnLaw.Interpretation.NodeObservation CnLaw.Examples.GuidingCases
open Applications36

/-- All four roles intentionally share one projection. -/
def injected (v r p g : Bool) := exempt v r p false g
def reducedSpec (v r p g : Bool) := v && r && p && !g
theorem reducedCorrect (v r p g : Bool) :
    injected v r p g = reducedSpec v r p g := by
  simp [injected, reducedSpec, risk]

def replay (v r p g : Bool) := injected v r p g == exempt v r p false g
def review (v r p g : Bool) := injected v r p g == reducedSpec v r p g
theorem allInternal (v r p g : Bool) :
    replay v r p g = true ∧ review v r p g = true := by
  constructor
  · simp [replay,injected]
  · simp [review,reducedCorrect]

theorem externallyWrong (v r p i g : Bool) :
    injected v r p g ≠ exempt v r p i g ↔
      v = true ∧ r = true ∧ p = true ∧ i = true ∧ g = false := by
  exact ne_comm.trans (missedIntent ..)

theorem noShared {A : Type} (audit : Unit → A) :
    ¬ Observe39.exactTest (fun _ : Bool => True)
      (fun i => injected true true true false ≠ exempt true true true i false)
      (fun _ => audit ()) := by
  exact Observe39.shared _ _ (fun _ => ()) true false trivial trivial rfl
    (by decide) (by decide) audit

theorem signalPair :
    Observe39.omits Encounter.motion stopDuty (fun _ => True) :=
  ⟨gc90,⟨.haltedByCar,true⟩,trivial,trivial,rfl,by decide⟩

theorem sameMotionChange (m n : Motion) (signal : Bool) :
    stopDuty ⟨m,signal⟩ = stopDuty ⟨n,signal⟩ := by rw [stop,stop]

theorem separate189 :
    route189 sample189 = .mayConsiderBenefit ∧
    route189 {sample189 with consent := some true} = .outside ∧
    route189 {sample189 with consent := none} = .missing ∧
    route189 {sample189 with lossHardToDetermine := some false} = .breachOnly ∧
    route189 {sample189 with benefitEstablished := none} = .benefitEvidenceNeeded := by decide

/-- A one-way requirement cannot settle all outputs outside the stated antecedent. -/
theorem oneWay {X : Type} (a : X → Prop) (x : X) (off : ¬ a x) :
    ∃ f g : X → Prop, (∀ t, a t → f t) ∧ (∀ t, a t → g t) ∧ f x ∧ ¬ g x :=
  ⟨fun _ => True,a,fun _ _ => trivial,fun _ h => h,trivial,off⟩

def ready (s : CandidateStatus) (d : Nat) (x : Bool) :=
  (item s true).isCurrent && decide (20200101 ≤ d ∧ d < 20210101) && x
theorem checkReady (s : CandidateStatus) (d : Nat) (x : Bool) :
    ready s d x = true ↔ (item s true).eligibleAt d x := by
  rw [eligibility]
  simp [ready,Candidate.isCurrent,item,and_assoc]

theorem dates :
    ready .admissibleOpen 20200101 true = true ∧
    ready .unverified 20200101 true = false ∧
    ready .admissibleOpen 20210101 true = false := by decide

theorem unknown :
    andKnown (some false) none = some false ∧ andKnown (some true) none = none ∧
    compareKnown (andKnown (some true) none) (some false) = .unresolved := by decide

theorem hidden :
    exempt false false true false false = false ∧
    exempt true false true false false = false ∧
    exempt false true true false false = false ∧
    exempt true true true false false = true := by decide

def trit : List (Option Bool) := [some false,some true,none]
def encode : Route189 → String
  | .missing => "M" | .outside => "O" | .breachOnly => "B"
  | .benefitEvidenceNeeded => "E" | .mayConsiderBenefit => "Y"
def lattice := trit.flatMap fun a => trit.flatMap fun b => trit.flatMap fun c =>
  trit.flatMap fun d => trit.flatMap fun e => trit.map fun f =>
    encode (route189 ⟨a,b,c,d,e,f⟩)
def windows := [CandidateStatus.unverified,.admissibleOpen].flatMap fun s =>
  [20191231,20200101,20210101].flatMap fun d => bs.map fun x => ready s d x
#eval IO.println ("TRI " ++ String.join lattice)
#eval display "DAYS" windows [id]
#eval display "INJ" facts1176 [fun (v,r,p,_,g) => injected v r p g,
  fun (v,r,p,_,g) => replay v r p g && review v r p g]
end Applications39

#print axioms Applications39.reducedCorrect
#print axioms Applications39.allInternal
#print axioms Applications39.externallyWrong
#print axioms Applications39.noShared
#print axioms Applications39.signalPair
#print axioms Applications39.sameMotionChange
#print axioms Applications39.separate189
#print axioms Applications39.oneWay
#print axioms Applications39.checkReady
#print axioms Applications39.dates
#print axioms Applications39.unknown
#print axioms Applications39.hidden
