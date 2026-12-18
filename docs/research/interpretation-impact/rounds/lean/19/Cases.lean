namespace Cases19
open Source19 Cover19 Focus19
open CnLaw.Semantics.GiftRevocation CnLaw.Semantics.LiquidatedDamagesAdjustment
open CnLaw.Examples.GuidingCases

inductive K where | before | notarized | protectedByLaw
  deriving DecidableEq
open K
def f658 : Rule K := .exceptIf (.atom before) (.any (.atom notarized) (.atom protectedByLaw))
def row (t n p : Bool) : K → Bool
  | before => t
  | notarized => n
  | protectedByLaw => p

theorem giftAll (g : Gift) :
    atWill g .donor = eval (row (!g.rightsTransferred) g.notarized g.protectedPurpose) f658 := by
  rcases g with ⟨d,r,n,p⟩
  cases r <;> cases n <;> cases p <;> rfl

theorem deliveryProxyFails (d : Bool) :
    atWill ⟨d,false,false,false⟩ .donor ≠ atWill ⟨d,true,false,false⟩ .donor := by cases d <;> decide

def outcome (r : K → Bool) (a : Bool) := eval r f658 = a

theorem necessary (S : K → Prop)
    (h : enough (fun _ => True) (fun x => x) outcome S) : ∀ i, S i := by
  intro i
  let base := row true false false
  let flip := fun j => if j = i then !(base j) else base j
  have a : apart outcome base flip := by
    refine ⟨true,rfl,?_⟩
    unfold outcome
    dsimp [flip,base]
    cases i <;> decide
  obtain ⟨j,hj,b⟩ := (hit _ _ _ _).mp h base flip trivial trivial a
  by_cases e : j = i
  · exact e ▸ hj
  · exact (b (by simp [flip,e])).elim

theorem shortPanel :
    enough (fun r : K → Bool => r notarized = r protectedByLaw)
      (fun x => x) outcome (fun i => i ≠ protectedByLaw) := by
  intro x y hx hy s a
  have t := s before (by decide)
  have n := s notarized (by decide)
  have p := hx.symm.trans (n.trans hy)
  change x before = y before at t
  change x notarized = y notarized at n
  simp only [outcome,f658,eval,t,n,p]

def ctx : List (Frame K) := [.alternative (.atom protectedByLaw), .excludes (.atom before)]
theorem probeN (t n p : Bool) :
    liftOut (row t n p) ctx n ≠ liftOut (row t n p) ctx false ↔
      t = true ∧ n = true ∧ p = false := by
  cases t <;> cases n <;> cases p <;> decide

theorem bothDropped :
    let a := row true true true
    eval a f658 = false ∧
    eval a (.exceptIf (.atom before) (.atom notarized)) = false ∧
    eval a (.exceptIf (.atom before) (.atom protectedByLaw)) = false ∧
    eval a (.atom before) = true := by decide

-- A model-wide signal, not a decree or a forecast.
theorem malicious (g l : Nat) (r : AdjustmentRequest) (x b : Bool) (w : Option Nat) :
    ordinarilyDenyReduction ⟨some g,l,r,x,b,w⟩ = true ↔ r = .decrease ∧ b = true := by
  cases r <;> cases b <;> simp [ordinarilyDenyReduction]

theorem signalsCoexist (l : Nat) :
    isExcessiveLd (2*l+1) l = true ∧
    ordinarilyDenyReduction ⟨some (2*l+1),l,.decrease,false,true,none⟩ = true ∧
    adjustedLdReferenceFen ⟨some (2*l+1),l,.decrease,false,true,none⟩ = none := by
  refine ⟨?_,rfl,rfl⟩
  simp only [isExcessiveLd,decide_eq_true_eq]
  omega

theorem road (m : Motion) (s : Bool) :
    stopDuty ⟨m,s⟩ = !s ∧ assess90 (some s) = some (!s) := by
  cases m <;> exact ⟨rfl,rfl⟩

theorem roadUnknown : assess90 none = none ∧
    stopDuty ⟨.waiting,true⟩ ≠ stopDuty ⟨.waiting,false⟩ := by decide

def entry (e a c r d g : Bool) :=
  route189 ⟨some e,some a,some c,some r,some d,some g⟩

theorem stream (e a c r d g : Bool) :
    entry e a c r d g = .mayConsiderBenefit ↔
      e = true ∧ a = true ∧ c = false ∧ r = true ∧ d = true ∧ g = true := by
  cases e <;> cases a <;> cases c <;> cases r <;> cases d <;> cases g <;> decide

theorem streamUnknown :
    route189 {sample189 with consent := none} = .missing ∧
    route189 {sample189 with benefitEstablished := none} = .benefitEvidenceNeeded ∧
    route189 {sample189 with consent := some true} = .outside := by decide
end Cases19

#print axioms Cases19.giftAll
#print axioms Cases19.deliveryProxyFails
#print axioms Cases19.necessary
#print axioms Cases19.shortPanel
#print axioms Cases19.probeN
#print axioms Cases19.bothDropped
#print axioms Cases19.malicious
#print axioms Cases19.signalsCoexist
#print axioms Cases19.road
#print axioms Cases19.roadUnknown
#print axioms Cases19.stream
#print axioms Cases19.streamUnknown
