import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第十八条：专利代理机构委托与保密义务

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第十八条分三款：

第一款：在中国没有经常居所或者营业所的外国人、外国企业或者外国其他组织在中国申请专利和办理其他专利事务的，应当委托依法设立的专利代理机构办理。

第二款：中国单位或者个人在国内申请专利和办理其他专利事务的，可以委托依法设立的专利代理机构办理。

第三款：专利代理机构应当遵守法律、行政法规，按照被代理人的委托办理专利申请或者其他专利事务；对被代理人发明创造的内容，除专利申请已经公布或者公告的以外，负有保密责任。专利代理机构的具体管理办法由国务院规定。

本模块按三款分别建模：第1款外国主体强制委托的条件规范；第2款中国主体可以委托的许可规范；第3款专利代理机构四项义务与国务院管理办法合取。
本模块不认定立法缺陷；主体资格、依法设立、委托办理、保密责任及管理办法，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAgency

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 无经常居所或营业所的外国主体在中国申请专利和办理其他专利事务。 -/
  foreignEntityWithoutHabitualResidenceOrBusinessOfficeAppliesOrHandlesOtherPatentMattersInChina : FactStatus
  /-- 委托依法设立的专利代理机构办理。 -/
  entrustsLegallyEstablishedPatentAgency : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 18 "1"
       "在中国没有经常居所或者营业所的外国人、外国企业或者外国其他组织在中国申请专利和办理其他专利事务的，应当委托依法设立的专利代理机构办理。"
     methods := [.literal]
     conclusion := "无经常居所或营业所的外国主体在华申请专利和办理其他专利事务的，应当委托依法设立的专利代理机构办理；未办理专利事务的视为未触发。"
     scopeNote := "只核第18条第1款外国主体强制委托：外国人、外国企业、外国其他组织、经常居所或营业所、依法设立专利代理机构的认定由外部事实或有权解释核定。"
     externalFacts := ["在中国没有经常居所或者营业所的外国人、外国企业或者外国其他组织是否在中国申请专利和办理其他专利事务", "是否委托依法设立的专利代理机构办理"] },
   fun f =>
     f.foreignEntityWithoutHabitualResidenceOrBusinessOfficeAppliesOrHandlesOtherPatentMattersInChina.not.or
       f.entrustsLegallyEstablishedPatentAgency⟩

theorem art18_paragraph1_iff (f : Paragraph1Facts) :
    art18Paragraph1.expected f = .established ↔
      (f.foreignEntityWithoutHabitualResidenceOrBusinessOfficeAppliesOrHandlesOtherPatentMattersInChina = .negated ∨
        f.entrustsLegallyEstablishedPatentAgency = .established) := by
  unfold art18Paragraph1
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art18_paragraph1_negated_iff (f : Paragraph1Facts) :
    art18Paragraph1.expected f = .negated ↔
      (f.foreignEntityWithoutHabitualResidenceOrBusinessOfficeAppliesOrHandlesOtherPatentMattersInChina = .established ∧
        f.entrustsLegallyEstablishedPatentAgency = .negated) := by
  unfold art18Paragraph1
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art18_paragraph1_edges :
    art18Paragraph1.expected ⟨.negated, .negated⟩ = .established ∧
    art18Paragraph1.expected ⟨.established, .established⟩ = .established ∧
    art18Paragraph1.expected ⟨.established, .negated⟩ = .negated ∧
    art18Paragraph1.expected ⟨.undetermined, .established⟩ = .established ∧
    art18Paragraph1.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art18Paragraph1.expected ⟨.undetermined, .undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 中国单位或者个人在国内申请专利和办理其他专利事务。 -/
  chineseEntityOrIndividualAppliesOrHandlesOtherPatentMattersDomestically : FactStatus
  /-- 可以委托依法设立的专利代理机构办理。 -/
  mayEntrustLegallyEstablishedPatentAgency : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 18 "2"
       "中国单位或者个人在国内申请专利和办理其他专利事务的，可以委托依法设立的专利代理机构办理。"
     methods := [.literal]
     conclusion := "中国单位或个人在国内申请专利和办理其他专利事务时，有权委托依法设立的专利代理机构办理；未办理专利事务的视为未触发。"
     scopeNote := "只核第18条第2款中国主体委托许可：“可以”为授权性规范而非强制委托；中国单位或个人、国内申请及依法设立专利代理机构的认定由外部事实或有权解释核定。"
     externalFacts := ["中国单位或者个人是否在国内申请专利和办理其他专利事务", "是否允许委托依法设立的专利代理机构办理"] },
   fun f =>
     f.chineseEntityOrIndividualAppliesOrHandlesOtherPatentMattersDomestically.not.or
       f.mayEntrustLegallyEstablishedPatentAgency⟩

theorem art18_paragraph2_iff (f : Paragraph2Facts) :
    art18Paragraph2.expected f = .established ↔
      (f.chineseEntityOrIndividualAppliesOrHandlesOtherPatentMattersDomestically = .negated ∨
        f.mayEntrustLegallyEstablishedPatentAgency = .established) := by
  unfold art18Paragraph2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art18_paragraph2_negated_iff (f : Paragraph2Facts) :
    art18Paragraph2.expected f = .negated ↔
      (f.chineseEntityOrIndividualAppliesOrHandlesOtherPatentMattersDomestically = .established ∧
        f.mayEntrustLegallyEstablishedPatentAgency = .negated) := by
  unfold art18Paragraph2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art18_paragraph2_edges :
    art18Paragraph2.expected ⟨.negated, .negated⟩ = .established ∧
    art18Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art18Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art18Paragraph2.expected ⟨.undetermined, .established⟩ = .established ∧
    art18Paragraph2.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art18Paragraph2.expected ⟨.undetermined, .undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph3Facts where
  /-- 专利代理机构遵守法律、行政法规。 -/
  patentAgenciesComplyWithLawsAndAdministrativeRegulations : FactStatus
  /-- 按照被代理人的委托办理专利申请或者其他专利事务。 -/
  handlePatentApplicationsOrOtherPatentMattersPursuantToEntrustment : FactStatus
  /-- 对被代理人发明创造内容，除已公布或公告外负保密责任。 -/
  bearConfidentialityResponsibilityForInventionContentExceptPublishedOrAnnounced : FactStatus
  /-- 具体管理办法由国务院规定。 -/
  specificManagementMeasuresPrescribedByStateCouncil : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 18 "3"
       "专利代理机构应当遵守法律、行政法规，按照被代理人的委托办理专利申请或者其他专利事务；对被代理人发明创造的内容，除专利申请已经公布或者公告的以外，负有保密责任。专利代理机构的具体管理办法由国务院规定。"
     methods := [.literal]
     conclusion := "第18条第3款四项内容全部成立的，第3款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第18条第3款专利代理机构四项义务与管理办法：遵守法律法规、按委托办理事务、公布公告前保密及国务院具体管理办法的认定由外部事实或有权解释核定；“除专利申请已经公布或者公告的以外”作为保密责任例外。"
     externalFacts := ["专利代理机构是否遵守法律、行政法规", "是否按照被代理人的委托办理专利申请或者其他专利事务", "是否对被代理人发明创造内容除已公布或公告外负保密责任", "专利代理机构具体管理办法是否由国务院规定"] },
   fun f =>
     (f.patentAgenciesComplyWithLawsAndAdministrativeRegulations.and
        f.handlePatentApplicationsOrOtherPatentMattersPursuantToEntrustment).and
        (f.bearConfidentialityResponsibilityForInventionContentExceptPublishedOrAnnounced.and
          f.specificManagementMeasuresPrescribedByStateCouncil)⟩

theorem art18_paragraph3_iff (f : Paragraph3Facts) :
    art18Paragraph3.expected f = .established ↔
      (f.patentAgenciesComplyWithLawsAndAdministrativeRegulations = .established ∧
        f.handlePatentApplicationsOrOtherPatentMattersPursuantToEntrustment = .established ∧
        f.bearConfidentialityResponsibilityForInventionContentExceptPublishedOrAnnounced = .established ∧
        f.specificManagementMeasuresPrescribedByStateCouncil = .established) := by
  unfold art18Paragraph3
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art18_paragraph3_negated_iff (f : Paragraph3Facts) :
    art18Paragraph3.expected f = .negated ↔
      (f.patentAgenciesComplyWithLawsAndAdministrativeRegulations = .negated ∨
        f.handlePatentApplicationsOrOtherPatentMattersPursuantToEntrustment = .negated ∨
        f.bearConfidentialityResponsibilityForInventionContentExceptPublishedOrAnnounced = .negated ∨
        f.specificManagementMeasuresPrescribedByStateCouncil = .negated) := by
  unfold art18Paragraph3
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art18_paragraph3_edges :
    art18Paragraph3.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art18Paragraph3.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art18Paragraph3.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art18Paragraph3.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art18Paragraph3.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art18Paragraph3.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art18Paragraph1.reading.source.provision.article.base,
        art18Paragraph1.reading.source.provision.paragraph),
     (art18Paragraph2.reading.source.provision.article.base,
        art18Paragraph2.reading.source.provision.paragraph),
     (art18Paragraph3.reading.source.provision.article.base,
        art18Paragraph3.reading.source.provision.paragraph)] =
      [(18, "1"), (18, "2"), (18, "3")] := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAgency
