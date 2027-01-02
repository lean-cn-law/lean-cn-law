import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第六条：税目税额与地方适用税额的确定

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行）第六条分两款：

第一款：环境保护税的税目、税额，依照本法所附《环境保护税税目税额表》执行。

第二款：应税大气污染物和水污染物的具体适用税额的确定和调整，由省、自治区、直辖市人民政府统筹考虑本地区环境承载能力、污染物排放现状和经济社会生态发展目标要求，在本法所附《环境保护税税目税额表》规定的税额幅度内提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。

本模块按款分别建模：第1款税目与税额依照附表执行两项合取；第2款省级政府提出、三项考量因素、税额幅度内、同级人大常委会决定、报全国人大常委会和国务院备案共七项合取。
本模块不认定立法缺陷；税额幅度、考量因素及备案程序的具体认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxRates

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 环境保护税的税目依照所附《环境保护税税目税额表》执行。 -/
  taxItemsImplementedAccordingToAttachedTaxItemsAndAmountsTable : FactStatus
  /-- 环境保护税的税额依照所附《环境保护税税目税额表》执行。 -/
  taxAmountsImplementedAccordingToAttachedTaxItemsAndAmountsTable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 6 "1"
       "环境保护税的税目、税额，依照本法所附《环境保护税税目税额表》执行。"
     methods := [.literal]
     conclusion := "税目 ∧ 税额 均依照本法所附《环境保护税税目税额表》执行的，第6条第1款要求成立；任一项不成立的，不成立。"
     scopeNote := "只核第6条第1款税目与税额依照附表执行：附表中具体税目和税额的认定由外部事实或有权解释核定。"
     externalFacts := ["税目是否依照本法所附《环境保护税税目税额表》执行", "税额是否依照本法所附《环境保护税税目税额表》执行"] },
   fun f =>
     f.taxItemsImplementedAccordingToAttachedTaxItemsAndAmountsTable.and
       f.taxAmountsImplementedAccordingToAttachedTaxItemsAndAmountsTable⟩

theorem art6_paragraph1_iff (f : Paragraph1Facts) :
    art6Paragraph1.expected f = .established ↔
      (f.taxItemsImplementedAccordingToAttachedTaxItemsAndAmountsTable = .established ∧
        f.taxAmountsImplementedAccordingToAttachedTaxItemsAndAmountsTable = .established) := by
  unfold art6Paragraph1
  simp only [FactStatus.and_eq_established_iff]

theorem art6_paragraph1_negated_iff (f : Paragraph1Facts) :
    art6Paragraph1.expected f = .negated ↔
      (f.taxItemsImplementedAccordingToAttachedTaxItemsAndAmountsTable = .negated ∨
        f.taxAmountsImplementedAccordingToAttachedTaxItemsAndAmountsTable = .negated) := by
  unfold art6Paragraph1
  simp only [FactStatus.and_eq_negated_iff]

theorem art6_paragraph1_edges :
    art6Paragraph1.expected ⟨.established, .established⟩ = .established ∧
    art6Paragraph1.expected ⟨.negated, .established⟩ = .negated ∧
    art6Paragraph1.expected ⟨.established, .negated⟩ = .negated ∧
    art6Paragraph1.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 省、自治区、直辖市人民政府提出具体适用税额。 -/
  provincialGovernmentsProposeSpecificApplicableTaxAmounts : FactStatus
  /-- 统筹考虑本地区环境承载能力。 -/
  considersLocalEnvironmentalCarryingCapacity : FactStatus
  /-- 统筹考虑污染物排放现状。 -/
  considersCurrentPollutantEmissionStatus : FactStatus
  /-- 统筹考虑经济社会生态发展目标要求。 -/
  considersEconomicSocialEcologicalDevelopmentTargetRequirements : FactStatus
  /-- 在《环境保护税税目税额表》规定的税额幅度内提出。 -/
  staysWithinTaxAmountRangePrescribedInAttachedTable : FactStatus
  /-- 报同级人民代表大会常务委员会决定。 -/
  submittedToSameLevelPeoplesCongressStandingCommitteeForDecision : FactStatus
  /-- 报全国人民代表大会常务委员会和国务院备案。 -/
  reportedToNPCStandingCommitteeAndStateCouncilForFiling : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 6 "2"
       "应税大气污染物和水污染物的具体适用税额的确定和调整，由省、自治区、直辖市人民政府统筹考虑本地区环境承载能力、污染物排放现状和经济社会生态发展目标要求，在本法所附《环境保护税税目税额表》规定的税额幅度内提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。"
     methods := [.literal]
     conclusion := "省级政府提出具体适用税额时统筹考虑三项因素、在税额幅度内、报同级人大常委会决定并报全国人大常委会和国务院备案全部成立的，第6条第2款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第6条第2款地方适用税额确定和调整程序：税额幅度、三项考量因素、同级人大常委会决定及备案的认定由外部事实或有权解释核定；“省、自治区、直辖市人民政府”为提出主体，不另作主体类型门控。"
     externalFacts := ["省、自治区、直辖市人民政府是否提出具体适用税额", "是否统筹考虑本地区环境承载能力", "是否统筹考虑污染物排放现状", "是否统筹考虑经济社会生态发展目标要求", "是否在《环境保护税税目税额表》规定的税额幅度内提出", "是否报同级人民代表大会常务委员会决定", "是否报全国人民代表大会常务委员会和国务院备案"] },
   fun f =>
     ((f.provincialGovernmentsProposeSpecificApplicableTaxAmounts.and
        f.considersLocalEnvironmentalCarryingCapacity).and
        (f.considersCurrentPollutantEmissionStatus.and
          f.considersEconomicSocialEcologicalDevelopmentTargetRequirements)).and
        ((f.staysWithinTaxAmountRangePrescribedInAttachedTable.and
          f.submittedToSameLevelPeoplesCongressStandingCommitteeForDecision).and
          f.reportedToNPCStandingCommitteeAndStateCouncilForFiling)⟩

theorem art6_paragraph2_iff (f : Paragraph2Facts) :
    art6Paragraph2.expected f = .established ↔
      (f.provincialGovernmentsProposeSpecificApplicableTaxAmounts = .established ∧
        f.considersLocalEnvironmentalCarryingCapacity = .established ∧
        f.considersCurrentPollutantEmissionStatus = .established ∧
        f.considersEconomicSocialEcologicalDevelopmentTargetRequirements = .established ∧
        f.staysWithinTaxAmountRangePrescribedInAttachedTable = .established ∧
        f.submittedToSameLevelPeoplesCongressStandingCommitteeForDecision = .established ∧
        f.reportedToNPCStandingCommitteeAndStateCouncilForFiling = .established) := by
  unfold art6Paragraph2
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art6_paragraph2_negated_iff (f : Paragraph2Facts) :
    art6Paragraph2.expected f = .negated ↔
      (f.provincialGovernmentsProposeSpecificApplicableTaxAmounts = .negated ∨
        f.considersLocalEnvironmentalCarryingCapacity = .negated ∨
        f.considersCurrentPollutantEmissionStatus = .negated ∨
        f.considersEconomicSocialEcologicalDevelopmentTargetRequirements = .negated ∨
        f.staysWithinTaxAmountRangePrescribedInAttachedTable = .negated ∨
        f.submittedToSameLevelPeoplesCongressStandingCommitteeForDecision = .negated ∨
        f.reportedToNPCStandingCommitteeAndStateCouncilForFiling = .negated) := by
  unfold art6Paragraph2
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art6_paragraph2_edges :
    art6Paragraph2.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art6Paragraph2.expected ⟨.negated, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art6Paragraph2.expected ⟨.established, .negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art6Paragraph2.expected ⟨.established, .established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art6Paragraph2.expected ⟨.established, .established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art6Paragraph2.expected ⟨.established, .established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art6Paragraph2.expected ⟨.established, .established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art6Paragraph2.expected ⟨.established, .established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art6Paragraph2.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art6Paragraph1.reading.source.provision.article.base,
        art6Paragraph1.reading.source.provision.paragraph),
     (art6Paragraph2.reading.source.provision.article.base,
        art6Paragraph2.reading.source.provision.paragraph)] =
      [(6, "1"), (6, "2")] := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxRates
