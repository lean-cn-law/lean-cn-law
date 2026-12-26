namespace Observation23
open CnLaw.Semantics.GiftRevocation CnLaw.Semantics.TortLiabilityBoundaries
open CnLaw.Semantics.PropertyOvercharge CnLaw.Examples.GuidingCases
def codeB : Bool → String
  | false => "0"
  | true => "1"
def codeE : Evidence → String
  | .no => "0"
  | .unknown => "1"
  | .yes => "2"
def codeL : LiabilityOutcome → String
  | .noLiability => "0"
  | .reducedLiability => "1"
  | .ordinaryLiability => "2"
  | .supplementaryLiability => "3"
  | .otherLawApplies => "4"
def codeT : Option Term → String
  | none => "0"
  | some .oneYear => "1"
  | some .sixMonths => "2"
def codeY : Route189 → String
  | .missing => "0"
  | .outside => "1"
  | .breachOnly => "2"
  | .benefitEvidenceNeeded => "3"
  | .mayConsiderBenefit => "4"
#eval "gift:" ++ String.join (([.donor,.heir,.legalRepresentative,.other] : List (Holder)).flatMap (fun a => ([false,true] : List (Bool)).flatMap (fun b => ([false,true] : List (Bool)).flatMap (fun c => ([false,true] : List (Bool)).flatMap (fun d => ([false,true] : List (Bool)).flatMap (fun e => [codeB (atWill ⟨b,c,d,e⟩ a)]))))))
#eval "period:" ++ String.join (([.donor,.heir,.legalRepresentative,.other] : List (Holder)).flatMap (fun a => ([.seriousInjuryToDonorRights,.seriousInjuryToCloseRelativeRights,.unmetSupportDutyToDonor,.unmetGiftContractDuty,.unlawfulDeathOfDonor,.unlawfulLossOfCivilCapacity,.noneEstablished] : List (Ground)).flatMap (fun b => [codeT (term a b)])))
#eval "risk:" ++ String.join (([false,true] : List (Bool)).flatMap (fun a => ([false,true] : List (Bool)).flatMap (fun b => ([false,true] : List (Bool)).flatMap (fun c => ([false,true] : List (Bool)).flatMap (fun d => ([false,true] : List (Bool)).flatMap (fun e => [codeL (selfRiskParticipantOutcome a b c d e)]))))))
#eval "safety:" ++ String.join (([false,true] : List (Bool)).flatMap (fun a => ([false,true] : List (Bool)).flatMap (fun b => ([false,true] : List (Bool)).flatMap (fun c => ([false,true] : List (Bool)).flatMap (fun d => ([false,true] : List (Bool)).flatMap (fun e => [codeL (safetyObligationOutcome a b c d e)]))))))
#eval "fee:" ++ String.join (([.strict,.existingTerm] : List (AdjustmentReading)).flatMap (fun a => ([.no,.unknown,.yes] : List (Evidence)).flatMap (fun b => ([.no,.unknown,.yes] : List (Evidence)).flatMap (fun c => [codeE (adjustmentAuthority a {Fee.witness with collectiveDecision := b, existingTermImplementation := c})]))))
#eval "road:" ++ String.join (([.walking,.haltedByCar,.waiting] : List (Motion)).flatMap (fun a => ([false,true] : List (Bool)).flatMap (fun b => [codeB (stopDuty ⟨a,b⟩)])))
#eval "stream:" ++ String.join (([none,some false,some true] : List (Option Bool)).flatMap (fun a => ([none,some false,some true] : List (Option Bool)).flatMap (fun b => ([none,some false,some true] : List (Option Bool)).flatMap (fun c => ([none,some false,some true] : List (Option Bool)).flatMap (fun d => ([none,some false,some true] : List (Option Bool)).flatMap (fun e => ([none,some false,some true] : List (Option Bool)).flatMap (fun f => [codeY (route189 ⟨a,b,c,d,e,f⟩)])))))))
end Observation23
