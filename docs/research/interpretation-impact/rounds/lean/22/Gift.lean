import Std.Time.Date.PlainDate
namespace CnLaw.Semantics.GiftRevocation
open Std.Time
inductive Holder where
  | donor | heir | legalRepresentative | other
  deriving DecidableEq, Repr

structure Gift where
  delivered : Bool
  rightsTransferred : Bool
  notarized : Bool
  /-- 已认定属于依法不得撤销的公益、道德义务性质赠与。 -/
  protectedPurpose : Bool

def atWill (g : Gift) (h : Holder) : Bool :=
  h == .donor && !g.rightsTransferred && !g.notarized && !g.protectedPurpose

/-- 事由均指受赠人的行为。致赠与人死亡或丧失民事行为能力两项须已查明违法及其与结果的因果关系。 -/
inductive Ground where
  | seriousInjuryToDonorRights | seriousInjuryToCloseRelativeRights
  | unmetSupportDutyToDonor | unmetGiftContractDuty
  | unlawfulDeathOfDonor | unlawfulLossOfCivilCapacity
  | noneEstablished
  deriving DecidableEq, Repr

inductive Term where
  | oneYear | sixMonths
  deriving DecidableEq, Repr

def term : Holder → Ground → Option Term
  | .donor, .seriousInjuryToDonorRights
  | .donor, .seriousInjuryToCloseRelativeRights
  | .donor, .unmetSupportDutyToDonor
  | .donor, .unmetGiftContractDuty => some .oneYear
  | .heir, .unlawfulDeathOfDonor
  | .legalRepresentative, .unlawfulLossOfCivilCapacity => some .sixMonths
  | _, _ => none

/-- 经核实的首次知道与首次应知日。单侧缺省表示排除了该侧更早起算。 -/
def anchor : Option PlainDate → Option PlainDate → Option PlainDate
  | some a, some b => some (if a.toEpochDay.val ≤ b.toEpochDay.val then a else b)
  | a, none => a
  | none, b => b
end CnLaw.Semantics.GiftRevocation
