import CnLaw.Semantics.Administrative.SciTechProgress.ProjectIP
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 科学技术进步法第8、9条 科研自由与教育机构的科学教育
2021-12-24 第二次修订，2022-01-01 施行。2026-12-30 核对第8、9、117条和主席令第一〇三号。
https://www.most.gov.cn/xxgk/xinxifenlei/fdzdgknr/fgzc/flfg/202201/t20220118_179043.html
https://enipc.court.gov.cn/zh-cn/news/view-1726.html

第8条第1款保留科学技术人员作为权利主体，国家作为保障者。第2款按所主张的权利事项分别判断。
-/

namespace CnLaw.Semantics.Administrative.SciTechProgress.ResearchAndEducation
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive ResearchEducationRule where
  | freedom
  | choice
  | formation
  | universities
  deriving Repr, DecidableEq

@[legal_model] def freedomClause : LegalModel (List ResearchEducationRule) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.SciTechProgress.family .v2021 (ArticleId.ordinary 8) "1"
       "国家保障开展科学技术研究开发的自由，鼓励科学探索和技术创新，保护科学技术人员自由探索等合法权益。"
     methods := [.literal]
     conclusion := "国家保障科研开发自由，鼓励科学探索和技术创新，保护科学技术人员自由探索等合法权益。"
     scopeNote := "科学技术人员是受保护者，措施由国家采取。" },
    [.freedom]⟩

@[legal_model] def freedomMapping : LegalModel.EnumerationMapping freedomClause :=
  freedomClause.mapSingleExplicit
    "国家保障开展科学技术研究开发的自由，鼓励科学探索和技术创新，保护科学技术人员自由探索等合法权益" [.freedom]

@[norm_projection] def freedomProjection :
    LegalModel.EnumerationProjection freedomClause :=
  freedomMapping.statement .right "科学技术人员"
    (decode := freedomMapping.decodeExact
      "保障开展科学技术研究开发的自由，鼓励科学探索和技术创新，保护科学技术人员自由探索等合法权益"
      "国家保障开展科学技术研究开发的自由，鼓励科学探索和技术创新，保护科学技术人员自由探索等合法权益")
    (wrongActors := ["科研资助项目"])

@[legal_model] def choiceClause : LegalModel (List ResearchEducationRule) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.SciTechProgress.family .v2021 (ArticleId.ordinary 8) "2"
       "科学技术研究开发机构、高等学校、企业事业单位和公民有权自主选择课题，探索未知科学领域，从事基础研究、前沿技术研究和社会公益性技术研究。"
     methods := [.literal]
     conclusion := "列举主体有权自主选题、探索未知科学领域及从事所列研究。"
     scopeNote := "核实具体权利事项，不推定资助或审批。" },
    [.choice]⟩

@[legal_model] def choiceMapping : LegalModel.EnumerationMapping choiceClause :=
  choiceClause.mapSingleExplicit
    "科学技术研究开发机构、高等学校、企业事业单位和公民有权自主选择课题，探索未知科学领域，从事基础研究、前沿技术研究和社会公益性技术研究" [.choice]

@[norm_projection] def choiceProjection :
    LegalModel.EnumerationProjection choiceClause :=
  choiceMapping.statement .right "科学技术研究开发机构、高等学校、企业事业单位和公民"
    (decode := choiceMapping.decodeExact
      "有权自主选择课题，探索未知科学领域，从事基础研究、前沿技术研究和社会公益性技术研究"
      "科学技术研究开发机构、高等学校、企业事业单位和公民有权自主选择课题，探索未知科学领域，从事基础研究、前沿技术研究和社会公益性技术研究")
    (wrongActors := ["所有组织"])

@[legal_model] def formationClause : LegalModel (List ResearchEducationRule) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.SciTechProgress.family .v2021 (ArticleId.ordinary 9) "1"
       "学校及其他教育机构应当坚持理论联系实际，注重培养受教育者的独立思考能力、实践能力、创新能力和批判性思维，以及追求真理、崇尚创新、实事求是的科学精神。"
     methods := [.literal]
     conclusion := "学校及其他教育机构应当坚持理论联系实际，注重培养独立思考、实践、创新能力和批判性思维以及科学精神。"
     scopeNote := "核实教育工作，不要求每位受教育者取得相同成果。" },
    [.formation]⟩

@[legal_model] def formationMapping : LegalModel.EnumerationMapping formationClause :=
  formationClause.mapSingleExplicit
    "学校及其他教育机构应当坚持理论联系实际，注重培养受教育者的独立思考能力、实践能力、创新能力和批判性思维，以及追求真理、崇尚创新、实事求是的科学精神" [.formation]

@[norm_projection] def formationProjection :
    LegalModel.EnumerationProjection formationClause :=
  formationMapping.statement .duty "学校及其他教育机构"
    (decode := formationMapping.decodeExact
      "坚持理论联系实际，注重培养受教育者的独立思考能力、实践能力、创新能力和批判性思维，以及追求真理、崇尚创新、实事求是的科学精神"
      "学校及其他教育机构应当坚持理论联系实际，注重培养受教育者的独立思考能力、实践能力、创新能力和批判性思维，以及追求真理、崇尚创新、实事求是的科学精神")
    (wrongActors := ["受教育者"])

@[legal_model] def universitiesClause : LegalModel (List ResearchEducationRule) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.SciTechProgress.family .v2021 (ArticleId.ordinary 9) "2"
       "国家发挥高等学校在科学技术研究中的重要作用，鼓励高等学校开展科学研究、技术开发和社会服务，培养具有社会责任感、创新精神和实践能力的高级专门人才。"
     methods := [.literal]
     conclusion := "国家发挥高校重要作用，鼓励高校科研、技术开发和社会服务，培养具有社会责任感、创新精神和实践能力的高级专门人才。"
     scopeNote := "核对国家层面的安排，不能推定某一高校已经履行全部培养工作。" },
    [.universities]⟩

@[legal_model] def universitiesMapping : LegalModel.EnumerationMapping universitiesClause :=
  universitiesClause.mapSingleExplicit
    "国家发挥高等学校在科学技术研究中的重要作用，鼓励高等学校开展科学研究、技术开发和社会服务，培养具有社会责任感、创新精神和实践能力的高级专门人才" [.universities]

@[norm_projection] def universitiesProjection :
    LegalModel.EnumerationProjection universitiesClause :=
  universitiesMapping.statement .purpose "国家"
    (decode := universitiesMapping.decodeExact
      "发挥高等学校在科学技术研究中的重要作用，鼓励高等学校开展科学研究、技术开发和社会服务，培养具有社会责任感、创新精神和实践能力的高级专门人才"
      "国家发挥高等学校在科学技术研究中的重要作用，鼓励高等学校开展科学研究、技术开发和社会服务，培养具有社会责任感、创新精神和实践能力的高级专门人才")
    (wrongActors := ["每一名学生"])

example :
    [freedomClause.expected, choiceClause.expected, formationClause.expected,
     universitiesClause.expected].flatten =
     [.freedom, .choice, .formation, .universities] := rfl

/-! ## 第8条 国家保障与具体权利事项 -/

@[legal_model] structure Protection where
  freeResearchAndDevelopment : FactStatus
  encouragesExploration : FactStatus
  encouragesInnovation : FactStatus
  protectsResearchers : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def freedomMeasures : LegalModel (FactStatus → Protection → FactStatus) :=
  ⟨{ source := freedomClause.reading.source
     methods := [.literal]
     conclusion := "国家保障科学技术研究开发自由，鼓励科学探索和技术创新，保护科学技术人员自由探索等合法权益，相关措施齐备。"
     scopeNote := "核查保障、鼓励与保护的内容，不将保障责任加给受保护的科学技术人员。"
     externalFacts := ["是否国家层面的措施，是否保障研究开发自由、鼓励科学探索和技术创新。",
       "是否保护科学技术人员自由探索等合法权益。"] },
    fun state w => state.and
      ((w.freeResearchAndDevelopment.and w.protectsResearchers).and
        (w.encouragesExploration.and w.encouragesInnovation))⟩

theorem freedom_measures_iff (s : FactStatus) (w : Protection) :
    freedomMeasures.expected s w = .established ↔
      s = .established ∧ ((w.freeResearchAndDevelopment = .established ∧
        w.protectsResearchers = .established) ∧
        (w.encouragesExploration = .established ∧ w.encouragesInnovation = .established)) := by
  simp only [freedomMeasures, FactStatus.and_eq_established_iff]

theorem freedom_measures_excluded (s : FactStatus) (w : Protection) :
    freedomMeasures.expected s w = .negated ↔
      s = .negated ∨ ((w.freeResearchAndDevelopment = .negated ∨
        w.protectsResearchers = .negated) ∨
        (w.encouragesExploration = .negated ∨ w.encouragesInnovation = .negated)) := by
  simp only [freedomMeasures, FactStatus.and_eq_negated_iff]

@[legal_model] structure Claimant where
  researchInstitution : FactStatus
  higherSchool : FactStatus
  enterprise : FactStatus
  publicInstitution : FactStatus
  citizen : FactStatus
  deriving Repr, DecidableEq

@[legal_model] structure ResearchMatter where
  selectsTopic : FactStatus
  exploresUnknown : FactStatus
  basicResearch : FactStatus
  frontierTechnology : FactStatus
  publicInterestTechnology : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def researchRight : LegalModel (Claimant → ResearchMatter → FactStatus) :=
  ⟨{ source := choiceClause.reading.source
     methods := [.literal]
     conclusion := "所核主体可就所主张的具体事项援引自主选题、探索未知科学领域或从事所列研究的权利。"
     scopeNote := "按同一主体与同一主张核实，权利事项可以分别行使。未涵盖的主张不据本款支持，不评价其他依据。"
     externalFacts := ["是否科学技术研究开发机构、高等学校、企业、事业单位或公民。",
       "主张是否为自主选择课题、探索未知科学领域、从事基础研究、前沿技术研究或社会公益性技术研究。"] },
    fun c m => ((c.researchInstitution.or c.higherSchool).or
      (c.enterprise.or (c.publicInstitution.or c.citizen))).and
      ((m.selectsTopic.or m.exploresUnknown).or
        (m.basicResearch.or (m.frontierTechnology.or m.publicInterestTechnology)))⟩

theorem research_right_iff (c : Claimant) (m : ResearchMatter) :
    researchRight.expected c m = .established ↔
      ((c.researchInstitution = .established ∨ c.higherSchool = .established) ∨
        (c.enterprise = .established ∨ c.publicInstitution = .established ∨
         c.citizen = .established)) ∧
      ((m.selectsTopic = .established ∨ m.exploresUnknown = .established) ∨
        (m.basicResearch = .established ∨ m.frontierTechnology = .established ∨
         m.publicInterestTechnology = .established)) := by
  simp only [researchRight, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem research_right_excluded (c : Claimant) (m : ResearchMatter) :
    researchRight.expected c m = .negated ↔
      ((c.researchInstitution = .negated ∧ c.higherSchool = .negated) ∧
        (c.enterprise = .negated ∧ c.publicInstitution = .negated ∧ c.citizen = .negated)) ∨
      ((m.selectsTopic = .negated ∧ m.exploresUnknown = .negated) ∧
        (m.basicResearch = .negated ∧ m.frontierTechnology = .negated ∧
         m.publicInterestTechnology = .negated)) := by
  simp only [researchRight, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem citizen_and_research_matter :
    let c : Claimant := ⟨.negated, .negated, .negated, .negated, .established⟩
    let m : ResearchMatter := ⟨.negated, .negated, .established, .negated, .negated⟩
    researchRight.expected c m = .established ∧
    researchRight.expected c { m with basicResearch := .negated } = .negated ∧
    researchRight.expected { c with citizen := .undetermined } m = .undetermined ∧
    researchRight.expected c { m with basicResearch := .undetermined } =
      .undetermined := by decide

theorem right_and_protection_are_distinct :
    researchRight.expected ⟨.negated, .negated, .established, .negated, .negated⟩
      ⟨.negated, .negated, .negated, .established, .negated⟩ = .established ∧
    freedomMeasures.expected .established ⟨.established, .established, .established, .negated⟩ =
      .negated ∧
    freedomMeasures.expected .established
      ⟨.established, .established, .established, .undetermined⟩ = .undetermined := by decide

/-! ## 第9条第1款 培养工作 -/

@[legal_model] structure ScienceEducation where
  linksTheoryAndPractice : FactStatus
  independentThinking : FactStatus
  practicalAbility : FactStatus
  innovativeAbility : FactStatus
  criticalThinking : FactStatus
  pursuesTruth : FactStatus
  valuesInnovation : FactStatus
  seeksTruthFromFacts : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def educationGap :
    LegalModel (FactStatus → FactStatus → ScienceEducation → FactStatus) :=
  ⟨{ source := formationClause.reading.source
     methods := [.literal]
     conclusion := "学校或其他教育机构在理论联系实际、注重培养各项能力和批判性思维、涵养科学精神方面存在缺口。"
     scopeNote := "按一定期间的培养工作核查，不要求单堂课程覆盖全部内容，不以学生个人测评结果替代培养事实。"
     externalFacts := ["是否学校或其他教育机构，是否坚持理论联系实际。",
       "是否注重培养独立思考能力、实践能力、创新能力和批判性思维。",
       "是否注重培养追求真理、崇尚创新、实事求是的科学精神。"] },
    fun school other w => (school.or other).and
      (((w.linksTheoryAndPractice.and w.independentThinking).and
        (w.practicalAbility.and w.innovativeAbility)).and
       ((w.criticalThinking.and w.pursuesTruth).and
        (w.valuesInnovation.and w.seeksTruthFromFacts))).not⟩

theorem education_gap_iff (s o : FactStatus) (w : ScienceEducation) :
    educationGap.expected s o w = .established ↔
      (s = .established ∨ o = .established) ∧
      (((w.linksTheoryAndPractice = .negated ∨ w.independentThinking = .negated) ∨
        (w.practicalAbility = .negated ∨ w.innovativeAbility = .negated)) ∨
       ((w.criticalThinking = .negated ∨ w.pursuesTruth = .negated) ∨
        (w.valuesInnovation = .negated ∨ w.seeksTruthFromFacts = .negated))) := by
  simp only [educationGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem education_gap_excluded (s o : FactStatus) (w : ScienceEducation) :
    educationGap.expected s o w = .negated ↔
      (s = .negated ∧ o = .negated) ∨
      (((w.linksTheoryAndPractice = .established ∧ w.independentThinking = .established) ∧
        (w.practicalAbility = .established ∧ w.innovativeAbility = .established)) ∧
       ((w.criticalThinking = .established ∧ w.pursuesTruth = .established) ∧
        (w.valuesInnovation = .established ∧ w.seeksTruthFromFacts = .established))) := by
  simp only [educationGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem spirit_and_ability_are_distinct :
    let w : ScienceEducation :=
      ⟨.established, .established, .established, .established, .established,
       .established, .established, .established⟩
    educationGap.expected .negated .established w = .negated ∧
    educationGap.expected .negated .established { w with valuesInnovation := .negated } =
      .established ∧
    educationGap.expected .negated .established { w with innovativeAbility := .negated } =
      .established ∧
    educationGap.expected .negated .established { w with pursuesTruth := .undetermined } =
      .undetermined := by decide

theorem topic_choice_and_critical_thinking :
    let c : Claimant := ⟨.negated, .established, .negated, .negated, .negated⟩
    let m : ResearchMatter := ⟨.established, .negated, .negated, .negated, .negated⟩
    let w : ScienceEducation :=
      ⟨.established, .established, .established, .established, .established,
       .established, .established, .established⟩
    researchRight.expected c m = .established ∧
    educationGap.expected c.higherSchool .negated w = .negated ∧
    educationGap.expected c.higherSchool .negated { w with criticalThinking := .negated } =
      .established ∧
    educationGap.expected c.higherSchool .negated { w with criticalThinking := .undetermined } =
      .undetermined := by decide

/-! ## 第9条第2款 国家发挥高校科研作用与高级专门人才培养 -/

@[legal_model] structure UniversityWork where
  researchRole : FactStatus
  research : FactStatus
  development : FactStatus
  socialService : FactStatus
  socialResponsibility : FactStatus
  innovativeSpirit : FactStatus
  practicalAbility : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def universityMeasures : LegalModel (FactStatus → UniversityWork → FactStatus) :=
  ⟨{ source := universitiesClause.reading.source
     methods := [.literal]
     conclusion := "国家发挥高校科研作用、鼓励高校开展相关工作并培养高级专门人才的措施涵盖本款各方面。"
     scopeNote := "针对国家层面鼓励和人才培养安排，不要求单个研究项目同时具有全部功能。"
     externalFacts := ["是否国家层面，是否发挥高校在科学技术研究中的重要作用。",
       "是否鼓励高校科学研究、技术开发和社会服务。",
       "是否着眼于培养具有社会责任感、创新精神和实践能力的高级专门人才。"] },
    fun state u => state.and
      (((u.researchRole.and u.research).and (u.development.and u.socialService)).and
        (u.socialResponsibility.and (u.innovativeSpirit.and u.practicalAbility)))⟩

theorem university_measures_iff (s : FactStatus) (u : UniversityWork) :
    universityMeasures.expected s u = .established ↔
      s = .established ∧
      (((u.researchRole = .established ∧ u.research = .established) ∧
        (u.development = .established ∧ u.socialService = .established)) ∧
       (u.socialResponsibility = .established ∧ u.innovativeSpirit = .established ∧
        u.practicalAbility = .established)) := by
  simp only [universityMeasures, FactStatus.and_eq_established_iff]

theorem university_measures_excluded (s : FactStatus) (u : UniversityWork) :
    universityMeasures.expected s u = .negated ↔
      s = .negated ∨
      (((u.researchRole = .negated ∨ u.research = .negated) ∨
        (u.development = .negated ∨ u.socialService = .negated)) ∨
       (u.socialResponsibility = .negated ∨ u.innovativeSpirit = .negated ∨
        u.practicalAbility = .negated)) := by
  simp only [universityMeasures, FactStatus.and_eq_negated_iff]

theorem service_and_responsibility_are_distinct :
    let u : UniversityWork :=
      ⟨.established, .established, .established, .established,
       .established, .established, .established⟩
    universityMeasures.expected .established u = .established ∧
    universityMeasures.expected .established { u with socialService := .negated } =
      .negated ∧
    universityMeasures.expected .established { u with socialResponsibility := .negated } =
      .negated := by decide

theorem science_education_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_019", "2021-12-24", ArticleId.ordinary n, p⟩
    [freedomClause.reading, choiceClause.reading, formationClause.reading,
     universitiesClause.reading].map (·.source.provision) =
      [ref 8 "1", ref 8 "2", ref 9 "1", ref 9 "2"] := rfl

end CnLaw.Semantics.Administrative.SciTechProgress.ResearchAndEducation
