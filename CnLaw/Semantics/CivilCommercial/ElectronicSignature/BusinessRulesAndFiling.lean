import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第十九条：电子认证业务规则的制定、公布、备案与内容

现行《中华人民共和国电子签名法》（`cn_03_019`，2004-08-28 通过，2019-04-23 修正）第十九条：

电子认证服务提供者应当制定、公布符合国家有关规定的电子认证业务规则，并向国务院信息产业主管部门备案。

电子认证业务规则应当包括责任范围、作业操作规范、信息安全保障措施等事项。

本模块分款核验第19条：
- 第1款：制定公布符合国家规定的业务规则 ∧ 向国务院信息产业主管部门备案 → 第1款要求成立。
- 第2款：规则包括责任范围 ∧ 作业操作规范 ∧ 信息安全保障措施 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.BusinessRulesAndFiling

open CnLaw CnLaw.Organization

@[legal_model] structure RulesFilingFacts where
  /-- 制定、公布符合国家有关规定的电子认证业务规则。 -/
  formulatesAndPublishesRulesConformingToStateRegulations : FactStatus
  /-- 向国务院信息产业主管部门备案。 -/
  filesRulesWithStateCouncilInformationIndustryDepartment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19RulesFiling :
    LegalModel (RulesFilingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 19 "1"
       "电子认证服务提供者应当制定、公布符合国家有关规定的电子认证业务规则，并向国务院信息产业主管部门备案。"
     methods := [.literal]
     conclusion := "制定公布符合国家规定的电子认证业务规则 ∧ 向国务院信息产业主管部门备案的，第19条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第19条第1款两要件：制定公布符合国家规定业务规则及备案的认定由外部事实或有权解释核定。"
     externalFacts := ["电子认证服务提供者是否制定、公布符合国家有关规定的电子认证业务规则", "是否向国务院信息产业主管部门备案"] },
   fun f =>
     f.formulatesAndPublishesRulesConformingToStateRegulations.and
       f.filesRulesWithStateCouncilInformationIndustryDepartment⟩

theorem art19_rules_filing_iff (f : RulesFilingFacts) :
    art19RulesFiling.expected f = .established ↔
      (f.formulatesAndPublishesRulesConformingToStateRegulations = .established ∧
        f.filesRulesWithStateCouncilInformationIndustryDepartment = .established) := by
  unfold art19RulesFiling
  simp only [FactStatus.and_eq_established_iff]

theorem art19_rules_filing_negated_iff (f : RulesFilingFacts) :
    art19RulesFiling.expected f = .negated ↔
      (f.formulatesAndPublishesRulesConformingToStateRegulations = .negated ∨
        f.filesRulesWithStateCouncilInformationIndustryDepartment = .negated) := by
  unfold art19RulesFiling
  simp only [FactStatus.and_eq_negated_iff]

theorem art19_rules_filing_edges :
    art19RulesFiling.expected ⟨.established, .established⟩ = .established ∧
    art19RulesFiling.expected ⟨.negated, .established⟩ = .negated ∧
    art19RulesFiling.expected ⟨.established, .negated⟩ = .negated ∧
    art19RulesFiling.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure RulesContentFacts where
  /-- 责任范围。 -/
  includesScopeOfLiability : FactStatus
  /-- 作业操作规范。 -/
  includesOperationalNorms : FactStatus
  /-- 信息安全保障措施。 -/
  includesInformationSecuritySafeguards : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19RulesContent :
    LegalModel (RulesContentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 19 "2"
       "电子认证业务规则应当包括责任范围、作业操作规范、信息安全保障措施等事项。"
     methods := [.literal]
     conclusion := "电子认证业务规则包括责任范围 ∧ 作业操作规范 ∧ 信息安全保障措施的，第19条第2款要求成立；三项之一不成立的不成立。"
     scopeNote := "只核第19条第2款三项：责任范围、作业操作规范及信息安全保障措施的认定由外部事实或有权解释核定；“等事项”不穷尽，由外部事实补充。"
     externalFacts := ["电子认证业务规则是否包括责任范围", "是否包括作业操作规范", "是否包括信息安全保障措施"] },
   fun f =>
     (f.includesScopeOfLiability.and f.includesOperationalNorms).and
        f.includesInformationSecuritySafeguards⟩

theorem art19_rules_content_iff (f : RulesContentFacts) :
    art19RulesContent.expected f = .established ↔
      (f.includesScopeOfLiability = .established ∧
        f.includesOperationalNorms = .established ∧
        f.includesInformationSecuritySafeguards = .established) := by
  unfold art19RulesContent
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art19_rules_content_negated_iff (f : RulesContentFacts) :
    art19RulesContent.expected f = .negated ↔
      (f.includesScopeOfLiability = .negated ∨
        f.includesOperationalNorms = .negated ∨
        f.includesInformationSecuritySafeguards = .negated) := by
  unfold art19RulesContent
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art19_rules_content_edges :
    art19RulesContent.expected ⟨.established, .established, .established⟩ = .established ∧
    art19RulesContent.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art19RulesContent.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art19RulesContent.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art19RulesContent.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art19RulesFiling.reading.source.provision.article.base,
        art19RulesFiling.reading.source.provision.paragraph),
     (art19RulesContent.reading.source.provision.article.base,
        art19RulesContent.reading.source.provision.paragraph)] =
      [(19, "1"), (19, "2")] := rfl

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.BusinessRulesAndFiling
