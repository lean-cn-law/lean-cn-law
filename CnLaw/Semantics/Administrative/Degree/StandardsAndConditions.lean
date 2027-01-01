import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国学位法》第十一条、第十七条、第十八条、第二十二条：学位授予标准、条件与评价

现行《中华人民共和国学位法》（`cn_04_079`，2024-04-26 通过，2025-01-01 施行）本批次覆盖：
- 第十一条：学位评定委员会及分委员会组成人员、任期、职责分工、工作程序等由学位授予单位确定并公布；
- 第十七条：国家优化基础/新兴/交叉学科及学位授予点布局；国务院学位委员会可基于国家重大需要另行规定条件和程序（两款）；
- 第十八条：学位申请人拥护党的领导、拥护社会主义制度、遵守宪法法律和学术道德规范；在高校科研机构学习或国家规定方式接受教育并达到学业学术专业水平的，由学位授予单位依第19–21条授予学位（两款）；
- 第二十二条：学位授予单位依第18–21条条件结合本单位学术评价标准、科学评价导向、听取意见制定并公布各学科专业学位授予具体标准。

本模块不认定立法缺陷；学位评价标准、学科布局、申请人资格及授予条件的具体认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Degree.StandardsAndConditions

open CnLaw CnLaw.Organization

@[legal_model] structure Art11Facts where
  compositionOfEvaluationCommitteeAndSubcommitteesDeterminedAndPublishedByUnit : FactStatus
  termOfEvaluationCommitteeAndSubcommitteesDeterminedAndPublishedByUnit : FactStatus
  divisionOfResponsibilitiesDeterminedAndPublishedByUnit : FactStatus
  workingProceduresDeterminedAndPublishedByUnit : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11 :
    LegalModel (Art11Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 11 "1"
       "学位评定委员会及分委员会的组成人员、任期、职责分工、工作程序等由学位授予单位确定并公布。"
     methods := [.literal]
     conclusion := "第11条四项内容均由学位授予单位确定并公布时，第11条要求成立；任一项未确定公布的不成立。"
     scopeNote := "只核第11条学位评定委员会及分委员会组成、任期、职责分工、工作程序的确定与公布：具体认定由外部事实或有权解释核定；“等”为不穷尽列举。"
     externalFacts := ["组成人员是否由学位授予单位确定并公布", "任期是否由学位授予单位确定并公布", "职责分工是否由学位授予单位确定并公布", "工作程序是否由学位授予单位确定并公布"] },
   fun f =>
     (f.compositionOfEvaluationCommitteeAndSubcommitteesDeterminedAndPublishedByUnit.and
        f.termOfEvaluationCommitteeAndSubcommitteesDeterminedAndPublishedByUnit).and
        (f.divisionOfResponsibilitiesDeterminedAndPublishedByUnit.and
          f.workingProceduresDeterminedAndPublishedByUnit)⟩

theorem art11_iff (f : Art11Facts) :
    art11.expected f = .established ↔
      (f.compositionOfEvaluationCommitteeAndSubcommitteesDeterminedAndPublishedByUnit = .established ∧
        f.termOfEvaluationCommitteeAndSubcommitteesDeterminedAndPublishedByUnit = .established ∧
        f.divisionOfResponsibilitiesDeterminedAndPublishedByUnit = .established ∧
        f.workingProceduresDeterminedAndPublishedByUnit = .established) := by
  unfold art11
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art11_negated_iff (f : Art11Facts) :
    art11.expected f = .negated ↔
      (f.compositionOfEvaluationCommitteeAndSubcommitteesDeterminedAndPublishedByUnit = .negated ∨
        f.termOfEvaluationCommitteeAndSubcommitteesDeterminedAndPublishedByUnit = .negated ∨
        f.divisionOfResponsibilitiesDeterminedAndPublishedByUnit = .negated ∨
        f.workingProceduresDeterminedAndPublishedByUnit = .negated) := by
  unfold art11
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art11_edges :
    art11.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art11.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art11.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art11.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art11.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art11.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art17Paragraph1Facts where
  optimizesDisciplineStructureAndDegreeGrantingPointsLayout : FactStatus
  strengthensConstructionOfBasicEmergingAndInterdisciplinaryDisciplines : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17Paragraph1 :
    LegalModel (Art17Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 17 "1"
       "国家立足经济社会发展对各类人才的需求，优化学科结构和学位授予点布局，加强基础学科、新兴学科、交叉学科建设。"
     methods := [.literal]
     conclusion := "优化布局 ∧ 加强基础/新兴/交叉学科建设 两项均成立 → 第17条第1款要求成立。"
     scopeNote := "只核第17条第1款优化学科布局与三类学科建设：经济社会发展人才需求及优化加强的认定由外部事实或有权解释核定。"
     externalFacts := ["是否优化学科结构和学位授予点布局", "是否加强基础学科、新兴学科、交叉学科建设"] },
   fun f =>
     f.optimizesDisciplineStructureAndDegreeGrantingPointsLayout.and
       f.strengthensConstructionOfBasicEmergingAndInterdisciplinaryDisciplines⟩

theorem art17_paragraph1_iff (f : Art17Paragraph1Facts) :
    art17Paragraph1.expected f = .established ↔
      (f.optimizesDisciplineStructureAndDegreeGrantingPointsLayout = .established ∧
        f.strengthensConstructionOfBasicEmergingAndInterdisciplinaryDisciplines = .established) := by
  unfold art17Paragraph1
  simp only [FactStatus.and_eq_established_iff]

theorem art17_paragraph1_negated_iff (f : Art17Paragraph1Facts) :
    art17Paragraph1.expected f = .negated ↔
      (f.optimizesDisciplineStructureAndDegreeGrantingPointsLayout = .negated ∨
        f.strengthensConstructionOfBasicEmergingAndInterdisciplinaryDisciplines = .negated) := by
  unfold art17Paragraph1
  simp only [FactStatus.and_eq_negated_iff]

theorem art17_paragraph1_edges :
    art17Paragraph1.expected ⟨.established, .established⟩ = .established ∧
    art17Paragraph1.expected ⟨.negated, .established⟩ = .negated ∧
    art17Paragraph1.expected ⟨.established, .negated⟩ = .negated ∧
    art17Paragraph1.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art17Paragraph2Facts where
  basedOnMajorNationalNeedsAndEconomicTechnologicalCulturalHealthNeeds : FactStatus
  mayPrescribeSpecialConditionsAndProceduresForSettingLayoutAndConferral : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17Paragraph2 :
    LegalModel (Art17Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 17 "2"
       "国务院学位委员会可以根据国家重大需求和经济发展、科技创新、文化传承、维护人民群众生命健康的需要，对相关学位授予点的设置、布局和学位授予另行规定条件和程序。"
     methods := [.literal]
     conclusion := "基于国家重大及经济社会科技文化健康需要 ∧ 可另行规定相关学位授予点设置布局和授予条件程序 → 第17条第2款要求成立。"
     scopeNote := "只核第17条第2款国务院学位委员会特别规定权：重大需求和经济发展、科技创新、文化传承、人民生命健康需要的认定由外部事实或有权解释核定；“可以”为授权性规范。"
     externalFacts := ["是否基于国家重大需求和经济发展、科技创新、文化传承、维护人民群众生命健康的需要", "是否对相关学位授予点设置、布局和学位授予另行规定条件和程序"] },
   fun f =>
     f.basedOnMajorNationalNeedsAndEconomicTechnologicalCulturalHealthNeeds.and
       f.mayPrescribeSpecialConditionsAndProceduresForSettingLayoutAndConferral⟩

theorem art17_paragraph2_iff (f : Art17Paragraph2Facts) :
    art17Paragraph2.expected f = .established ↔
      (f.basedOnMajorNationalNeedsAndEconomicTechnologicalCulturalHealthNeeds = .established ∧
        f.mayPrescribeSpecialConditionsAndProceduresForSettingLayoutAndConferral = .established) := by
  unfold art17Paragraph2
  simp only [FactStatus.and_eq_established_iff]

theorem art17_paragraph2_negated_iff (f : Art17Paragraph2Facts) :
    art17Paragraph2.expected f = .negated ↔
      (f.basedOnMajorNationalNeedsAndEconomicTechnologicalCulturalHealthNeeds = .negated ∨
        f.mayPrescribeSpecialConditionsAndProceduresForSettingLayoutAndConferral = .negated) := by
  unfold art17Paragraph2
  simp only [FactStatus.and_eq_negated_iff]

theorem art17_paragraph2_edges :
    art17Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art17Paragraph2.expected ⟨.negated, .established⟩ = .negated ∧
    art17Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art17Paragraph2.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art18Paragraph1Facts where
  supportsCPCLeadership : FactStatus
  supportsSocialistSystem : FactStatus
  abidesByConstitutionLawsAcademicEthicsAndAcademicNorms : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18Paragraph1 :
    LegalModel (Art18Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 18 "1"
       "学位申请人应当拥护中国共产党的领导，拥护社会主义制度，遵守宪法和法律，遵守学术道德和学术规范。"
     methods := [.literal]
     conclusion := "拥护党的领导 ∧ 拥护社会主义制度 ∧ 遵守宪法法律和学术道德规范 → 第18条第1款要求成立。"
     scopeNote := "只核第18条第1款学位申请人基本要求：拥护党的领导、社会主义制度及遵守宪法法律学术道德规范的认定由外部事实或有权解释核定。"
     externalFacts := ["是否拥护中国共产党的领导", "是否拥护社会主义制度", "是否遵守宪法和法律、学术道德和学术规范"] },
   fun f =>
     (f.supportsCPCLeadership.and f.supportsSocialistSystem).and
        f.abidesByConstitutionLawsAcademicEthicsAndAcademicNorms⟩

theorem art18_paragraph1_iff (f : Art18Paragraph1Facts) :
    art18Paragraph1.expected f = .established ↔
      (f.supportsCPCLeadership = .established ∧ f.supportsSocialistSystem = .established ∧
        f.abidesByConstitutionLawsAcademicEthicsAndAcademicNorms = .established) := by
  unfold art18Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art18_paragraph1_negated_iff (f : Art18Paragraph1Facts) :
    art18Paragraph1.expected f = .negated ↔
      (f.supportsCPCLeadership = .negated ∨ f.supportsSocialistSystem = .negated ∨
        f.abidesByConstitutionLawsAcademicEthicsAndAcademicNorms = .negated) := by
  unfold art18Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art18_paragraph1_edges :
    art18Paragraph1.expected ⟨.established, .established, .established⟩ = .established ∧
    art18Paragraph1.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art18Paragraph1.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art18Paragraph1.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art18Paragraph1.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art18Paragraph2Facts where
  studiesAtHigherEducationOrResearchInstitutionOrReceivesEducationThroughOtherStatePrescribedWays : FactStatus
  meetsCorrespondingAcademicRequirementsAcademicLevelOrProfessionalLevel : FactStatus
  degreeGrantingUnitGrantsDegreeAccordingToConditionsInArticles19To21 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18Paragraph2 :
    LegalModel (Art18Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 18 "2"
       "学位申请人在高等学校、科学研究机构学习或者通过国家规定的其他方式接受教育，达到相应学业要求、学术水平或者专业水平的，由学位授予单位分别依照本法第十九条至第二十一条规定的条件授予相应学位。"
     methods := [.literal]
     conclusion := "在高校科研机构学习或国家规定方式教育且达到学业/学术/专业水平的，学位授予单位须依第19–21条条件授予相应学位；条件不成立视为未触发。"
     scopeNote := "只核第18条第2款授予条件与单位授予：高校科研机构学习、国家规定其他方式教育及学业学术专业水平认定由外部事实或有权解释核定；第19–21条条件另由对应模块核验。"
     externalFacts := ["是否在高等学校、科学研究机构学习或者通过国家规定的其他方式接受教育", "是否达到相应学业要求、学术水平或者专业水平", "学位授予单位是否依照第十九条至第二十一条规定的条件授予相应学位"] },
   fun f =>
     (f.studiesAtHigherEducationOrResearchInstitutionOrReceivesEducationThroughOtherStatePrescribedWays.and
        f.meetsCorrespondingAcademicRequirementsAcademicLevelOrProfessionalLevel).not.or
        f.degreeGrantingUnitGrantsDegreeAccordingToConditionsInArticles19To21⟩

theorem art18_paragraph2_iff (f : Art18Paragraph2Facts) :
    art18Paragraph2.expected f = .established ↔
      (f.studiesAtHigherEducationOrResearchInstitutionOrReceivesEducationThroughOtherStatePrescribedWays = .negated ∨
        f.meetsCorrespondingAcademicRequirementsAcademicLevelOrProfessionalLevel = .negated ∨
        f.degreeGrantingUnitGrantsDegreeAccordingToConditionsInArticles19To21 = .established) := by
  unfold art18Paragraph2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art18_paragraph2_negated_iff (f : Art18Paragraph2Facts) :
    art18Paragraph2.expected f = .negated ↔
      (f.studiesAtHigherEducationOrResearchInstitutionOrReceivesEducationThroughOtherStatePrescribedWays = .established ∧
        f.meetsCorrespondingAcademicRequirementsAcademicLevelOrProfessionalLevel = .established ∧
        f.degreeGrantingUnitGrantsDegreeAccordingToConditionsInArticles19To21 = .negated) := by
  unfold art18Paragraph2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art18_paragraph2_edges :
    art18Paragraph2.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art18Paragraph2.expected ⟨.established, .established, .established⟩ = .established ∧
    art18Paragraph2.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art18Paragraph2.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art18Paragraph2.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art18Paragraph2.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art22Facts where
  formulatesSpecificStandardsForDegreeConferralForEachDisciplineAndMajor : FactStatus
  basedOnConditionsInArticles18To21AndOwnAcademicEvaluationStandards : FactStatus
  adheresToScientificEvaluationOrientationAndFullyListensToOpinions : FactStatus
  publishesSpecificStandards : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22 :
    LegalModel (Art22Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 22 "1"
       "学位授予单位应当根据本法第十八条至第二十一条规定的条件，结合本单位学术评价标准，坚持科学的评价导向，在充分听取相关方面意见的基础上，制定各学科、专业的学位授予具体标准并予以公布。"
     methods := [.literal]
     conclusion := "第22条四项要求全部成立的，第22条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第22条学位授予具体标准制定公布：依第18–21条条件、结合本单位标准、科学导向听取意见及公布等认定由外部事实或有权解释核定。"
     externalFacts := ["是否制定各学科、专业的学位授予具体标准", "是否根据第十八条至第二十一条条件并结合本单位学术评价标准", "是否坚持科学评价导向并在充分听取相关方面意见的基础上", "是否予以公布"] },
   fun f =>
     ((f.formulatesSpecificStandardsForDegreeConferralForEachDisciplineAndMajor.and
        f.basedOnConditionsInArticles18To21AndOwnAcademicEvaluationStandards).and
        (f.adheresToScientificEvaluationOrientationAndFullyListensToOpinions.and
          f.publishesSpecificStandards))⟩

theorem art22_iff (f : Art22Facts) :
    art22.expected f = .established ↔
      (f.formulatesSpecificStandardsForDegreeConferralForEachDisciplineAndMajor = .established ∧
        f.basedOnConditionsInArticles18To21AndOwnAcademicEvaluationStandards = .established ∧
        f.adheresToScientificEvaluationOrientationAndFullyListensToOpinions = .established ∧
        f.publishesSpecificStandards = .established) := by
  unfold art22
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art22_negated_iff (f : Art22Facts) :
    art22.expected f = .negated ↔
      (f.formulatesSpecificStandardsForDegreeConferralForEachDisciplineAndMajor = .negated ∨
        f.basedOnConditionsInArticles18To21AndOwnAcademicEvaluationStandards = .negated ∨
        f.adheresToScientificEvaluationOrientationAndFullyListensToOpinions = .negated ∨
        f.publishesSpecificStandards = .negated) := by
  unfold art22
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art22_edges :
    art22.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art22.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art22.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art22.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art22.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art22.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art11.reading.source.provision.article.base, art11.reading.source.provision.paragraph),
     (art17Paragraph1.reading.source.provision.article.base, art17Paragraph1.reading.source.provision.paragraph),
     (art17Paragraph2.reading.source.provision.article.base, art17Paragraph2.reading.source.provision.paragraph),
     (art18Paragraph1.reading.source.provision.article.base, art18Paragraph1.reading.source.provision.paragraph),
     (art18Paragraph2.reading.source.provision.article.base, art18Paragraph2.reading.source.provision.paragraph),
     (art22.reading.source.provision.article.base, art22.reading.source.provision.paragraph)] =
      [(11, "1"), (17, "1"), (17, "2"), (18, "1"), (18, "2"), (22, "1")] := rfl

end CnLaw.Semantics.Administrative.Degree.StandardsAndConditions
