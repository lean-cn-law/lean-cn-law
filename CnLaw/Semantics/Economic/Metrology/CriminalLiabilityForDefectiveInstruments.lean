import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国计量法》第二十八条：不合格计量器具致伤亡或重大财产损失的刑事责任

现行《中华人民共和国计量法》（`cn_05_005`，2018-10-26 第五次修正施行）第二十八条：

违反本法规定，制造、修理、销售的计量器具不合格，造成人身伤亡或者重大财产损失的，依照刑法有关规定，对个人或者单位直接责任人员追究刑事责任。

本模块核验第28条：违反本法规定 ∧ 制造、修理、销售的计量器具不合格 ∧ 造成人身伤亡或者重大财产损失 ∧ 依照刑法有关规定对个人或者单位直接责任人员追究刑事责任 → 第28条要求成立。
违规、不合格、伤亡或重大损失及刑责的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Metrology.CriminalLiabilityForDefectiveInstruments

open CnLaw CnLaw.Organization

@[legal_model] structure CriminalLiabilityForDefectiveInstrumentsFacts where
  /-- 违反本法规定。 -/
  violatesThisLaw : FactStatus
  /-- 制造、修理、销售的计量器具不合格。 -/
  manufacturesRepairsOrSellsNonconformingMeasuringInstruments : FactStatus
  /-- 造成人身伤亡或者重大财产损失。 -/
  causesPersonalInjuryDeathOrMajorPropertyLoss : FactStatus
  /-- 依照刑法有关规定，对个人或者单位直接责任人员追究刑事责任。 -/
  pursuesCriminalLiabilityPerCriminalLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28CriminalLiabilityForDefectiveInstruments :
    LegalModel (CriminalLiabilityForDefectiveInstrumentsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 28 "1"
       "违反本法规定，制造、修理、销售的计量器具不合格，造成人身伤亡或者重大财产损失的，依照刑法有关规定，对个人或者单位直接责任人员追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法规定 ∧ 制造修理销售不合格计量器具 ∧ 造成人身伤亡或重大财产损失 ∧ 依刑法追究直接责任人员刑事责任的，第28条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第28条四要件：违规、器具不合格、伤亡或重大损失与追究刑责的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反本法规定，是否制造、修理、销售的计量器具不合格，是否造成人身伤亡或者重大财产损失，是否依照刑法有关规定对个人或者单位直接责任人员追究刑事责任。"] },
   fun f =>
     ((f.violatesThisLaw.and
        f.manufacturesRepairsOrSellsNonconformingMeasuringInstruments).and
        f.causesPersonalInjuryDeathOrMajorPropertyLoss).and
        f.pursuesCriminalLiabilityPerCriminalLaw⟩

theorem art28_criminal_liability_iff (f : CriminalLiabilityForDefectiveInstrumentsFacts) :
    art28CriminalLiabilityForDefectiveInstruments.expected f = .established ↔
      (f.violatesThisLaw = .established ∧
        f.manufacturesRepairsOrSellsNonconformingMeasuringInstruments = .established ∧
        f.causesPersonalInjuryDeathOrMajorPropertyLoss = .established ∧
        f.pursuesCriminalLiabilityPerCriminalLaw = .established) := by
  unfold art28CriminalLiabilityForDefectiveInstruments
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art28_criminal_liability_negated_iff (f : CriminalLiabilityForDefectiveInstrumentsFacts) :
    art28CriminalLiabilityForDefectiveInstruments.expected f = .negated ↔
      (f.violatesThisLaw = .negated ∨
        f.manufacturesRepairsOrSellsNonconformingMeasuringInstruments = .negated ∨
        f.causesPersonalInjuryDeathOrMajorPropertyLoss = .negated ∨
        f.pursuesCriminalLiabilityPerCriminalLaw = .negated) := by
  unfold art28CriminalLiabilityForDefectiveInstruments
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art28_criminal_liability_edges :
    art28CriminalLiabilityForDefectiveInstruments.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art28CriminalLiabilityForDefectiveInstruments.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art28CriminalLiabilityForDefectiveInstruments.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art28CriminalLiabilityForDefectiveInstruments.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art28CriminalLiabilityForDefectiveInstruments.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art28CriminalLiabilityForDefectiveInstruments.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art28CriminalLiabilityForDefectiveInstruments.reading.source.provision.article.base,
        art28CriminalLiabilityForDefectiveInstruments.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(28, "1")] := rfl

end CnLaw.Semantics.Economic.Metrology.CriminalLiabilityForDefectiveInstruments
