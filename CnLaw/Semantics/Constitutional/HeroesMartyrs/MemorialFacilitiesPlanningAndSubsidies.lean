import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第八条：纪念设施规划保护、文物保护单位核定与中央财政补助

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第八条：

县级以上人民政府应当将英雄烈士纪念设施建设和保护纳入国民经济和社会发展规划、城乡规划，加强对英雄烈士纪念设施的保护和管理；对具有重要纪念意义、教育意义的英雄烈士纪念设施依照《中华人民共和国文物保护法》的规定，核定公布为文物保护单位。

中央财政对革命老区、民族地区、边疆地区、贫困地区英雄烈士纪念设施的修缮保护，应当按照国家规定予以补助。

本模块分款核验第8条：
- 第1款：纳入国民经济和社会发展规划城乡规划 ∧ 加强保护管理 ∧ 重要纪念教育意义设施依法定文物单位 → 第1款要求成立。
- 第2款：属革命老区、民族地区、边疆地区、贫困地区纪念设施 → 中央财政按国家规定补助修缮保护（条件式）。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilitiesPlanningAndSubsidies

open CnLaw CnLaw.Organization

@[legal_model] structure PlanningFacts where
  /-- 将英雄烈士纪念设施建设和保护纳入国民经济和社会发展规划、城乡规划。 -/
  includedInNationalEconomicSocialAndUrbanRuralPlans : FactStatus
  /-- 加强对英雄烈士纪念设施的保护和管理。 -/
  strengthensProtectionAndManagementOfMemorialFacilities : FactStatus
  /-- 对具有重要纪念意义、教育意义的纪念设施依照《文物保护法》核定公布为文物保护单位。 -/
  significantFacilitiesDesignatedAsCulturalRelicProtectionUnitsPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8Planning :
    LegalModel (PlanningFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 8 "1"
       "县级以上人民政府应当将英雄烈士纪念设施建设和保护纳入国民经济和社会发展规划、城乡规划，加强对英雄烈士纪念设施的保护和管理；对具有重要纪念意义、教育意义的英雄烈士纪念设施依照《中华人民共和国文物保护法》的规定，核定公布为文物保护单位。"
     methods := [.literal]
     conclusion := "纳入国民经济和社会发展规划城乡规划 ∧ 加强保护管理 ∧ 重要纪念教育意义设施依法核定公布为文物保护单位的，第8条第1款要求成立；三项之一不成立的不成立。"
     scopeNote := "只核第8条第1款三项：规划纳入、保护管理及文物保护单位核定的认定由外部事实或有权解释核定。"
     externalFacts := ["县级以上人民政府是否将英雄烈士纪念设施建设和保护纳入国民经济和社会发展规划、城乡规划", "是否加强对英雄烈士纪念设施的保护和管理", "是否对具有重要纪念意义、教育意义的英雄烈士纪念设施依照《中华人民共和国文物保护法》的规定核定公布为文物保护单位"] },
   fun f =>
     (f.includedInNationalEconomicSocialAndUrbanRuralPlans.and
        f.strengthensProtectionAndManagementOfMemorialFacilities).and
        f.significantFacilitiesDesignatedAsCulturalRelicProtectionUnitsPerLaw⟩

theorem art8_planning_iff (f : PlanningFacts) :
    art8Planning.expected f = .established ↔
      (f.includedInNationalEconomicSocialAndUrbanRuralPlans = .established ∧
        f.strengthensProtectionAndManagementOfMemorialFacilities = .established ∧
        f.significantFacilitiesDesignatedAsCulturalRelicProtectionUnitsPerLaw = .established) := by
  unfold art8Planning
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art8_planning_negated_iff (f : PlanningFacts) :
    art8Planning.expected f = .negated ↔
      (f.includedInNationalEconomicSocialAndUrbanRuralPlans = .negated ∨
        f.strengthensProtectionAndManagementOfMemorialFacilities = .negated ∨
        f.significantFacilitiesDesignatedAsCulturalRelicProtectionUnitsPerLaw = .negated) := by
  unfold art8Planning
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art8_planning_edges :
    art8Planning.expected ⟨.established, .established, .established⟩ = .established ∧
    art8Planning.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art8Planning.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art8Planning.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art8Planning.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure SubsidyFacts where
  /-- 纪念设施位于革命老区、民族地区、边疆地区、贫困地区。 -/
  facilityInOldRevolutionaryAreaEthnicAreaBorderAreaOrPovertyArea : FactStatus
  /-- 中央财政按照有关规定对纪念设施修缮保护予以补助。 -/
  centralFinanceSubsidizesRepairAndProtectionPerRelevantRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8Subsidy :
    LegalModel (SubsidyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 8 "2"
       "中央财政对革命老区、民族地区、边疆地区、贫困地区英雄烈士纪念设施的修缮保护，应当按照国家规定予以补助。"
     methods := [.literal]
     conclusion := "纪念设施不在四类地区 ∨ 中央财政按国家规定予以补助的，第8条第2款要求成立；属于四类地区而未按国家规定补助的不成立。"
     scopeNote := "只核第8条第2款条件式：革命老区、民族地区、边疆地区、贫困地区及中央财政补助的认定由外部事实或有权解释核定。"
     externalFacts := ["纪念设施是否位于革命老区、民族地区、边疆地区、贫困地区", "中央财政是否按照有关规定对修缮保护予以补助"] },
   fun f =>
     f.facilityInOldRevolutionaryAreaEthnicAreaBorderAreaOrPovertyArea.not.or
       f.centralFinanceSubsidizesRepairAndProtectionPerRelevantRegulations⟩

theorem art8_subsidy_iff (f : SubsidyFacts) :
    art8Subsidy.expected f = .established ↔
      (f.facilityInOldRevolutionaryAreaEthnicAreaBorderAreaOrPovertyArea = .negated ∨
        f.centralFinanceSubsidizesRepairAndProtectionPerRelevantRegulations = .established) := by
  unfold art8Subsidy
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art8_subsidy_negated_iff (f : SubsidyFacts) :
    art8Subsidy.expected f = .negated ↔
      (f.facilityInOldRevolutionaryAreaEthnicAreaBorderAreaOrPovertyArea = .established ∧
        f.centralFinanceSubsidizesRepairAndProtectionPerRelevantRegulations = .negated) := by
  unfold art8Subsidy
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art8_subsidy_edges :
    art8Subsidy.expected ⟨.negated, .negated⟩ = .established ∧
    art8Subsidy.expected ⟨.established, .established⟩ = .established ∧
    art8Subsidy.expected ⟨.established, .negated⟩ = .negated ∧
    art8Subsidy.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art8Planning.reading.source.provision.article.base,
        art8Planning.reading.source.provision.paragraph),
     (art8Subsidy.reading.source.provision.article.base,
        art8Subsidy.reading.source.provision.paragraph)] =
      [(8, "1"), (8, "2")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilitiesPlanningAndSubsidies
