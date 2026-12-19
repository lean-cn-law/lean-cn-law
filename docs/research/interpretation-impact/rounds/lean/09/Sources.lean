import Init

namespace CnLaw.RulePair
structure Rule (Facts Effect : Type) where
  applies : Facts → Bool
  blocked : Facts → Bool
  effect : Effect

def Rule.active (r : Rule Facts Effect) (f : Facts) : Bool :=
  r.applies f && !r.blocked f
end CnLaw.RulePair

namespace CnLaw.AdministrativeJudgment
inductive Defect where
  | slightDelay | slightNoticeOrService | otherSlight | nonMinor
  deriving DecidableEq, Repr

inductive Impact where
  | none | otherActual | substantialProcedural
  deriving DecidableEq, Repr

structure Procedure where
  defect : Defect
  impact : Impact

def minor (p : Procedure) : Bool :=
  p.defect != .nonMinor && p.impact != .substantialProcedural

inductive Ground where
  | insufficientEvidence | legalError | excessOfPower | abuseOfPower | manifestImpropriety
  deriving Repr

inductive Nullity where
  | unqualifiedActor | burdenWithoutLegalBasis | impossibleContent | otherMajorAndManifest
  deriving Repr

inductive Response where
  | switchInTime | switchTooLate | refuse
  deriving Repr

inductive Request where
  | annul | invalidity (onFailure : Response)
  deriving Repr

structure Facts where
  procedure : Option Procedure
  independent : Option Ground
  /-- 撤销将给国家利益或社会公共利益造成重大损害。 -/
  majorHarm : Bool

inductive Result where
  | invalid | unlawfulWithoutAnnulment | annulInWholeOrPart
  | dismissAction | rejectClaim | outsideArticle70
  deriving DecidableEq, Repr

def proceduralException : RulePair.Rule Procedure Result where
  applies := minor
  blocked := fun p => p.impact != .none
  effect := .unlawfulWithoutAnnulment

def ordinary (f : Facts) : Result :=
  match f.independent, f.procedure with
  | none, none => .outsideArticle70
  | some _, _ => if f.majorHarm then .unlawfulWithoutAnnulment else .annulInWholeOrPart
  | none, some p =>
    if proceduralException.active p then proceduralException.effect
    else if f.majorHarm then .unlawfulWithoutAnnulment else .annulInWholeOrPart

def judge (r : Request) (n : Option Nullity) (f : Facts) : Result :=
  match n, r with
  | some _, _ => .invalid
  | none, .annul | none, .invalidity .switchInTime => ordinary f
  | none, .invalidity .switchTooLate => .dismissAction
  | none, .invalidity .refuse => .rejectClaim
end CnLaw.AdministrativeJudgment

namespace CnLaw.Semantics.FoodSafetyTenfold
def minPunitiveFloorFen : Nat := 100000

inductive DefendantRole where
  | producer
  | seller
  deriving DecidableEq, Repr

inductive PunitiveBasis where
  | tenfoldPrice
  | threefoldLoss
  deriving DecidableEq, Repr

structure FoodSafetyCase where
  role                   : DefendantRole
  nonCompliantFood       : Bool
  sellerKnowinglyOperated : Bool
  harmlessLabelDefectOnly : Bool
  basis                  : PunitiveBasis
  priceFen               : Option Nat
  actualLossFen          : Option Nat
  deriving DecidableEq, Repr

def punitiveTriggered (c : FoodSafetyCase) : Bool :=
  c.nonCompliantFood &&
  !c.harmlessLabelDefectOnly &&
  match c.role with
  | .producer => true
  | .seller   => c.sellerKnowinglyOperated

def rawPunitiveFen (c : FoodSafetyCase) : Option Nat :=
  if punitiveTriggered c then
    match c.basis with
    | .tenfoldPrice  => c.priceFen.map (fun p => 10 * p)
    | .threefoldLoss => c.actualLossFen.map (fun l => 3 * l)
  else
    none

def increasedCompensationFen (c : FoodSafetyCase) : Option Nat :=
  (rawPunitiveFen c).map (fun r => max r minPunitiveFloorFen)
end CnLaw.Semantics.FoodSafetyTenfold

namespace CnLaw.Semantics.FoodSplitQuantity
structure Facts where
  knownAtEveryPurchase : Bool
  failsSafetyStandard : Bool
  sameBuyerProducerFoodPrice : Bool
  shortPeriod : Bool
  onlyHarmlessNonMisleadingDefect : Bool
  /-- 单诉按次请求，或多诉且已确认共享同一合理量。 -/
  separateSuits : Bool
  sharedAllowanceConfirmed : Bool
  deriving Repr

def inScope (f : Facts) : Bool :=
  f.knownAtEveryPurchase && f.failsSafetyStandard && f.sameBuyerProducerFoodPrice &&
  f.shortPeriod && !f.onlyHarmlessNonMisleadingDefect &&
  (!f.separateSuits || f.sharedAllowanceConfirmed)
end CnLaw.Semantics.FoodSplitQuantity

namespace CnLaw.Semantics.CriminalLaw
structure SentenceRange where
  lowerMonths : Nat
  upperMonths : Nat
  deriving Repr, DecidableEq

private def ordinaryFixedTerm (months : Nat) : Bool :=
  decide (6 ≤ months ∧ months ≤ 180)

def art69CapMonths (totalMonths : Nat) : Nat :=
  if totalMonths < 420 then 240 else 300

def art69FixedTermRange (terms : List Nat) : Option SentenceRange :=
  if 2 ≤ terms.length ∧ terms.all ordinaryFixedTerm = true then
    some ⟨terms.foldr Nat.max 0, min terms.sum (art69CapMonths terms.sum)⟩
  else none
end CnLaw.Semantics.CriminalLaw

namespace CnLaw.Semantics.WorkInjuryFortyEightHours
def fortyEightHoursMinutes : Nat := 2880

def withinFortyEightHours (m : Nat) : Bool :=
  decide (m ≤ fortyEightHoursMinutes)

inductive InjuryKind where
  | suddenIllness
  | commuteAccident
  deriving Repr, DecidableEq

structure SuddenIllnessCase where
  atWorkTimeAndPost : Bool
  suddenIllness : Bool
  deathMinutesAfterOnset : Option Nat
  deriving Repr, DecidableEq

inductive CommutePattern where
  | homeDormitory
  | familyResidence
  | dailyLifeErrand
  | otherReasonableRoute
  deriving Repr, DecidableEq

structure CommuteAccidentCase where
  pattern : CommutePattern
  withinReasonableTime : Bool
  onReasonableRoute : Bool
  trafficAccident : Bool
  notPrimarilyAtFault : Bool
  deriving Repr, DecidableEq

def deemedSuddenIllness (kind : InjuryKind) (s : SuddenIllnessCase) : Bool :=
  match kind with
  | .suddenIllness =>
    s.atWorkTimeAndPost && s.suddenIllness &&
      (match s.deathMinutesAfterOnset with
       | none => false
       | some m => withinFortyEightHours m)
  | .commuteAccident => false

def commuteOnWay (pattern : CommutePattern) (withinReasonableTime onReasonableRoute : Bool) : Bool :=
  match pattern with
  | .homeDormitory => withinReasonableTime && onReasonableRoute
  | .familyResidence => withinReasonableTime && onReasonableRoute
  | .dailyLifeErrand => withinReasonableTime && onReasonableRoute
  | .otherReasonableRoute => withinReasonableTime && onReasonableRoute

def recognizedCommuteAccident (kind : InjuryKind) (c : CommuteAccidentCase) : Bool :=
  match kind with
  | .commuteAccident =>
    commuteOnWay c.pattern c.withinReasonableTime c.onReasonableRoute &&
      c.trafficAccident && c.notPrimarilyAtFault
  | .suddenIllness => false
end CnLaw.Semantics.WorkInjuryFortyEightHours

namespace CnLaw.Semantics.LaborNoncompete
structure Exposure where
  knew : Bool
  accessed : Bool

def Exposure.any (e : Exposure) : Bool := e.knew || e.accessed

structure Clause where
  months : Nat
  tradeSecrets : Exposure
  ipConfidentialMatters : Exposure

def Clause.exposed (c : Clause) : Bool :=
  c.tradeSecrets.any || c.ipConfidentialMatters.any

structure Requests where
  nonEffect : Bool
  excessInvalidity : Bool

inductive Support where
  | nonEffect
  | invalidityOfExcess
  | noConclusion
  deriving DecidableEq, Repr

def support (c : Clause) (r : Requests) (partExcessive : Bool) : Support :=
  if c.exposed then
    if r.excessInvalidity && partExcessive then .invalidityOfExcess else .noConclusion
  else if r.nonEffect then .nonEffect else .noConclusion
end CnLaw.Semantics.LaborNoncompete
