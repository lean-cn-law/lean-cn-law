import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第十七条：无住所外国主体在华申请专利的依据

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第十七条：

在中国没有经常居所或者营业所的外国人、外国企业或者外国其他组织在中国申请专利的，依照其所属国同中国签订的协议或者共同参加的国际条约，或者依照互惠原则，根据本法办理。

本模块采用强克莱尼条件规范模型（`condition.not.or consequence`）核验第17条：无经常居所或营业所的外国主体在华申请专利的，须依照协议、共同参加的国际条约或互惠原则并根据本法办理两项后果均成立。
本模块不认定立法缺陷；经常居所、营业所、协议、国际条约及互惠原则的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentForeignApplicants

open CnLaw CnLaw.Organization

@[legal_model] structure Art17Facts where
  /-- 在中国没有经常居所或者营业所的外国人、外国企业或者外国其他组织在中国申请专利。 -/
  foreignEntityWithoutHabitualResidenceOrBusinessOfficeAppliesForPatentInChina : FactStatus
  /-- 依照所属国与中国签订的协议、共同参加的国际条约或者互惠原则办理。 -/
  handledAccordingToAgreementOrInternationalTreatyOrReciprocity : FactStatus
  /-- 根据本法办理。 -/
  handledAccordingToThisLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17 :
    LegalModel (Art17Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 17 "1"
       "在中国没有经常居所或者营业所的外国人、外国企业或者外国其他组织在中国申请专利的，依照其所属国同中国签订的协议或者共同参加的国际条约，或者依照互惠原则，根据本法办理。"
     methods := [.literal]
     conclusion := "无经常居所或营业所的外国主体在华申请专利的，须依照协议、共同参加的国际条约或互惠原则 ∧ 根据本法办理；两项后果任一不成立的不成立。"
     scopeNote := "只核第17条无住所外国主体申请专利的依据：外国人、外国企业、外国其他组织、经常居所或营业所、协议、国际条约及互惠原则的认定由外部事实或有权解释核定；未申请情形不触发本款。"
     externalFacts := ["在中国没有经常居所或者营业所的外国人、外国企业或者外国其他组织是否在中国申请专利", "是否依照所属国同中国签订的协议或者共同参加的国际条约或者互惠原则办理", "是否根据本法办理"] },
   fun f =>
     f.foreignEntityWithoutHabitualResidenceOrBusinessOfficeAppliesForPatentInChina.not.or
       (f.handledAccordingToAgreementOrInternationalTreatyOrReciprocity.and
         f.handledAccordingToThisLaw)⟩

theorem art17_iff (f : Art17Facts) :
    art17.expected f = .established ↔
      (f.foreignEntityWithoutHabitualResidenceOrBusinessOfficeAppliesForPatentInChina = .negated ∨
        (f.handledAccordingToAgreementOrInternationalTreatyOrReciprocity = .established ∧
          f.handledAccordingToThisLaw = .established)) := by
  unfold art17
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art17_negated_iff (f : Art17Facts) :
    art17.expected f = .negated ↔
      (f.foreignEntityWithoutHabitualResidenceOrBusinessOfficeAppliesForPatentInChina = .established ∧
        (f.handledAccordingToAgreementOrInternationalTreatyOrReciprocity = .negated ∨
          f.handledAccordingToThisLaw = .negated)) := by
  unfold art17
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art17_edges :
    art17.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art17.expected ⟨.established, .established, .established⟩ = .established ∧
    art17.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art17.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art17.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art17.expected ⟨.undetermined, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art17.reading.source.provision.article.base,
      art17.reading.source.provision.paragraph) = (17, "1") := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentForeignApplicants
