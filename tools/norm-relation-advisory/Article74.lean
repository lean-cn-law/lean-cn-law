import CnLawNormVerify.Comparison
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.DeputyProtection
import CnLawNational.N.Constitution.S001.Part002

/-! AI: Calibrate a known, genuine polarity disagreement at Constitution Article 74.
One compiled model, one independently extracted record, one exact source quote.
The adapter accepts only the two identified permission conditions. It does not
score completeness or claim that other provisions have passed. -/
namespace Article74ConditionAdvisory
open CnLaw NormSemanticsPilot CnLaw.Semantics.Constitution.DeputyProtection

private def snapshot : Snapshot :=
  ⟨"cn_01_001", "2018-03-11", [CnLawNational.N.Constitution.S001.i_158], []⟩

private def decodePolarity : List String → Option (Bool × Bool)
  | [sitting, recess] => do
    let first ← polarity sitting "全国人民代表大会会议主席团许可（开会期间）"
    let second ← polarity recess "全国人民代表大会常务委员会许可（闭会期间）"
    pure (first, second)
  | _ => none
where
  polarity (condition actor : String) : Option Bool :=
    if condition == "经" ++ actor then some true
    else if condition == "非经" ++ actor then some false else none

private def expected : Bool × Bool :=
  (protectionBinding.expected .sitting .established .undetermined == .established,
   protectionBinding.expected .recess .undetermined .established == .established)

private def source := protectionBinding.reading.source

private def conditionResult := snapshot.compareConditionRelation source .condition decodePolarity expected

-- AI: The known polarity disagreement is a diagnostic, not a permanent defect requirement.
#guard conditionResult == RelationComparison.differs (false, false) (true, true) ||
  conditionResult == RelationComparison.agrees
#guard snapshot.compareConditionRelation source .exclusion decodePolarity expected ==
  RelationComparison.unavailable .missingRelation
#guard snapshot.compareConditionRelation { source with quotation := "不受逮捕或者刑事审判。" }
  .condition decodePolarity expected == RelationComparison.unavailable .missingQuotation
#guard snapshot.compareConditionRelation
  { source with provision := { source.provision with edition := "2004-03-14" } }
  .condition decodePolarity expected == RelationComparison.unavailable .editionMismatch

#eval IO.println s!"Article 74: same-edition condition polarity: {reprStr conditionResult}; exclusion: {reprStr (snapshot.compareConditionRelation source .exclusion decodePolarity expected)}. Scope: this witness only."

end Article74ConditionAdvisory
