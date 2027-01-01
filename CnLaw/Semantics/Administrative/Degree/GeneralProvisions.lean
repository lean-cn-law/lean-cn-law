import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国学位法》第一条至第九条：总则与学位工作体制

现行《中华人民共和国学位法》（`cn_04_079`，2024-04-26 通过，2025-01-01 施行）第一条至第九条：立法目的与依据、学位制度与类型、学位工作指导思想、申请学位条件、学位授予单位与学位授予点、国务院学位委员会、国务院教育行政部门、省级学位委员会与省级教育行政部门、学位评定委员会职责。

本模块按条分款/段建模：第1条立法目的；第2条学位制度；第3条指导思想；第4条申请资格条件规范；第5条学位授予单位与授予点；第6–8条国务院及省级学位工作体制；第9条学位评定委员会职责与分委员会授权。
本模块不认定立法缺陷；学位申请、授予资格、委员会职责及审批等具体认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Degree.GeneralProvisions

open CnLaw CnLaw.Organization

@[legal_model] structure Art1Facts where
  regulatesDegreeConferralWork : FactStatus
  protectsLegitimateRightsOfDegreeApplicants : FactStatus
  ensuresDegreeQuality : FactStatus
  cultivatesNewGenerationUndertakingNationalRejuvenation : FactStatus
  buildsEducationScienceTechnologyAndTalentPowers : FactStatus
  servesComprehensiveConstructionOfSocialistModernization : FactStatus
  enactedAccordingToConstitution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1 :
    LegalModel (Art1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 1 "1"
       "为了规范学位授予工作，保护学位申请人的合法权益，保障学位质量，培养担当民族复兴大任的时代新人，建设教育强国、科技强国、人才强国，服务全面建设社会主义现代化国家，根据宪法，制定本法。"
     methods := [.literal]
     conclusion := "第1条七项立法目的与依据全部成立的，第1条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第1条立法目的与根据宪法制定：具体认定由外部事实或有权解释核定；本条规定立法目的，不直接设定具体权利义务。"
     externalFacts := ["是否规范学位授予工作", "是否保护学位申请人合法权益", "是否保障学位质量", "是否培养时代新人", "是否建设教育科技人才强国", "是否服务全面建设社会主义现代化国家", "是否根据宪法制定本法"] },
   fun f =>
     ((f.regulatesDegreeConferralWork.and f.protectsLegitimateRightsOfDegreeApplicants).and
        (f.ensuresDegreeQuality.and f.cultivatesNewGenerationUndertakingNationalRejuvenation)).and
        ((f.buildsEducationScienceTechnologyAndTalentPowers.and
          f.servesComprehensiveConstructionOfSocialistModernization).and
          f.enactedAccordingToConstitution)⟩

theorem art1_iff (f : Art1Facts) :
    art1.expected f = .established ↔
      (f.regulatesDegreeConferralWork = .established ∧ f.protectsLegitimateRightsOfDegreeApplicants = .established ∧
        f.ensuresDegreeQuality = .established ∧ f.cultivatesNewGenerationUndertakingNationalRejuvenation = .established ∧
        f.buildsEducationScienceTechnologyAndTalentPowers = .established ∧
        f.servesComprehensiveConstructionOfSocialistModernization = .established ∧
        f.enactedAccordingToConstitution = .established) := by
  unfold art1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_negated_iff (f : Art1Facts) :
    art1.expected f = .negated ↔
      (f.regulatesDegreeConferralWork = .negated ∨ f.protectsLegitimateRightsOfDegreeApplicants = .negated ∨
        f.ensuresDegreeQuality = .negated ∨ f.cultivatesNewGenerationUndertakingNationalRejuvenation = .negated ∨
        f.buildsEducationScienceTechnologyAndTalentPowers = .negated ∨
        f.servesComprehensiveConstructionOfSocialistModernization = .negated ∨
        f.enactedAccordingToConstitution = .negated) := by
  unfold art1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_edges :
    art1.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art1.expected ⟨.negated, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art1.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art2Facts where
  stateImplementsDegreeSystem : FactStatus
  degreesDividedIntoBachelorMasterAndDoctor : FactStatus
  includesAcademicAndProfessionalDegreeTypesEtc : FactStatus
  awardedAccordingToDisciplineCategoriesAndProfessionalDegreeCategoriesEtc : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2 :
    LegalModel (Art2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 2 "1"
       "国家实行学位制度。学位分为学士、硕士、博士,包括学术学位、专业学位等类型，按照学科门类、专业学位类别等授予。"
     methods := [.literal]
     conclusion := "第2条四项要求全部成立的，第2条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第2条学位制度、学位层级、类型及授予类别：学科门类、专业学位类别及“等”的范围由外部事实或有权解释核定。"
     externalFacts := ["国家是否实行学位制度", "学位是否分为学士、硕士、博士", "是否包括学术学位、专业学位等类型", "是否按照学科门类、专业学位类别等授予"] },
   fun f =>
     (f.stateImplementsDegreeSystem.and
        f.degreesDividedIntoBachelorMasterAndDoctor).and
        (f.includesAcademicAndProfessionalDegreeTypesEtc.and
          f.awardedAccordingToDisciplineCategoriesAndProfessionalDegreeCategoriesEtc)⟩

theorem art2_iff (f : Art2Facts) :
    art2.expected f = .established ↔
      (f.stateImplementsDegreeSystem = .established ∧ f.degreesDividedIntoBachelorMasterAndDoctor = .established ∧
        f.includesAcademicAndProfessionalDegreeTypesEtc = .established ∧
        f.awardedAccordingToDisciplineCategoriesAndProfessionalDegreeCategoriesEtc = .established) := by
  unfold art2
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art2_negated_iff (f : Art2Facts) :
    art2.expected f = .negated ↔
      (f.stateImplementsDegreeSystem = .negated ∨ f.degreesDividedIntoBachelorMasterAndDoctor = .negated ∨
        f.includesAcademicAndProfessionalDegreeTypesEtc = .negated ∨
        f.awardedAccordingToDisciplineCategoriesAndProfessionalDegreeCategoriesEtc = .negated) := by
  unfold art2
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art2_edges :
    art2.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art2.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art2.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art2.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art2.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art2.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art3Facts where
  upholdsCPCLeadershipInDegreeWork : FactStatus
  fullyImplementsNationalEducationPolicyAndPracticesCoreValuesAndFostersVirtue : FactStatus
  followsEducationalLawsAndAdheresToFairnessJusticeOpenness : FactStatus
  unifiesAcademicFreedomAndAcademicNorms : FactStatus
  promotesInnovativeDevelopment : FactStatus
  improvesQualityOfIndependentTalentCultivation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3 :
    LegalModel (Art3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 3 "1"
       "学位工作坚持中国共产党的领导，全面贯彻国家的教育方针，践行社会主义核心价值观，落实立德树人根本任务，遵循教育规律，坚持公平、公正、公开，坚持学术自由与学术规范相统一，促进创新发展，提高人才自主培养质量。"
     methods := [.literal]
     conclusion := "第3条六项指导思想要求全部成立的，第3条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第3条学位工作指导思想：党的领导、教育方针、核心价值观、立德树人、公平公正公开、学术自由与规范统一、创新发展及自主培养质量的认定由外部事实或有权解释核定。"
     externalFacts := ["是否坚持中国共产党的领导", "是否全面贯彻国家的教育方针、践行社会主义核心价值观并落实立德树人根本任务", "是否遵循教育规律并坚持公平、公正、公开", "是否坚持学术自由与学术规范相统一", "是否促进创新发展", "是否提高人才自主培养质量"] },
   fun f =>
     ((f.upholdsCPCLeadershipInDegreeWork.and
        f.fullyImplementsNationalEducationPolicyAndPracticesCoreValuesAndFostersVirtue).and
        (f.followsEducationalLawsAndAdheresToFairnessJusticeOpenness.and
          f.unifiesAcademicFreedomAndAcademicNorms)).and
        (f.promotesInnovativeDevelopment.and
          f.improvesQualityOfIndependentTalentCultivation)⟩

theorem art3_iff (f : Art3Facts) :
    art3.expected f = .established ↔
      (f.upholdsCPCLeadershipInDegreeWork = .established ∧
        f.fullyImplementsNationalEducationPolicyAndPracticesCoreValuesAndFostersVirtue = .established ∧
        f.followsEducationalLawsAndAdheresToFairnessJusticeOpenness = .established ∧
        f.unifiesAcademicFreedomAndAcademicNorms = .established ∧
        f.promotesInnovativeDevelopment = .established ∧
        f.improvesQualityOfIndependentTalentCultivation = .established) := by
  unfold art3
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art3_negated_iff (f : Art3Facts) :
    art3.expected f = .negated ↔
      (f.upholdsCPCLeadershipInDegreeWork = .negated ∨
        f.fullyImplementsNationalEducationPolicyAndPracticesCoreValuesAndFostersVirtue = .negated ∨
        f.followsEducationalLawsAndAdheresToFairnessJusticeOpenness = .negated ∨
        f.unifiesAcademicFreedomAndAcademicNorms = .negated ∨
        f.promotesInnovativeDevelopment = .negated ∨
        f.improvesQualityOfIndependentTalentCultivation = .negated) := by
  unfold art3
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art3_edges :
    art3.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art3.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art3.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art3.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art3.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art3.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art3.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art3.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art4Facts where
  supportsCPCLeadership : FactStatus
  supportsSocialistSystem : FactStatus
  isChineseCitizen : FactStatus
  studiesAtHigherEducationOrResearchInstitutionOrReceivesEducationThroughOtherStatePrescribedWays : FactStatus
  meetsAcademicLevelOrProfessionalLevelRequirements : FactStatus
  mayApplyForCorrespondingDegreeAccordingToThisLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4 :
    LegalModel (Art4Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 4 "1"
       "拥护中国共产党的领导、拥护社会主义制度的中国公民，在高等学校、科学研究机构学习或者通过国家规定的其他方式接受教育，达到相应学业要求、学术水平或者专业水平的，可以依照本法规定申请相应学位。"
     methods := [.literal]
     conclusion := "拥护党的领导和社会主义制度的中国公民，在高校科研机构学习或经国家规定其他方式接受教育，达到相应学业/学术/专业水平的，可以依照本法申请相应学位；任一前提不成立视为未触发。"
     scopeNote := "只核第4条申请学位资格：拥护党的领导与社会主义制度、中国公民、学习或接受教育方式、学业学术专业水平及申请权认定由外部事实或有权解释核定；“可以”为授权性规范。"
     externalFacts := ["是否拥护中国共产党的领导", "是否拥护社会主义制度", "是否为中国公民", "是否在高等学校、科学研究机构学习或者通过国家规定的其他方式接受教育", "是否达到相应学业要求、学术水平或者专业水平", "是否可以依照本法规定申请相应学位"] },
   fun f =>
     (((f.supportsCPCLeadership.and f.supportsSocialistSystem).and
        f.isChineseCitizen).and
        (f.studiesAtHigherEducationOrResearchInstitutionOrReceivesEducationThroughOtherStatePrescribedWays.and
          f.meetsAcademicLevelOrProfessionalLevelRequirements)).not.or
        f.mayApplyForCorrespondingDegreeAccordingToThisLaw⟩

theorem art4_iff (f : Art4Facts) :
    art4.expected f = .established ↔
      (f.supportsCPCLeadership = .negated ∨ f.supportsSocialistSystem = .negated ∨
        f.isChineseCitizen = .negated ∨
        f.studiesAtHigherEducationOrResearchInstitutionOrReceivesEducationThroughOtherStatePrescribedWays = .negated ∨
        f.meetsAcademicLevelOrProfessionalLevelRequirements = .negated ∨
        f.mayApplyForCorrespondingDegreeAccordingToThisLaw = .established) := by
  unfold art4
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art4_negated_iff (f : Art4Facts) :
    art4.expected f = .negated ↔
      (f.supportsCPCLeadership = .established ∧ f.supportsSocialistSystem = .established ∧
        f.isChineseCitizen = .established ∧
        f.studiesAtHigherEducationOrResearchInstitutionOrReceivesEducationThroughOtherStatePrescribedWays = .established ∧
        f.meetsAcademicLevelOrProfessionalLevelRequirements = .established ∧
        f.mayApplyForCorrespondingDegreeAccordingToThisLaw = .negated) := by
  unfold art4
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art4_edges :
    art4.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art4.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art4.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art4.expected ⟨.negated, .established, .established, .established, .established, .negated⟩ = .established ∧
    art4.expected ⟨.established, .negated, .established, .established, .established, .negated⟩ = .established ∧
    art4.expected ⟨.established, .established, .negated, .established, .established, .negated⟩ = .established ∧
    art4.expected ⟨.established, .established, .established, .negated, .established, .negated⟩ = .established ∧
    art4.expected ⟨.established, .established, .established, .established, .negated, .negated⟩ = .established ∧
    art4.expected ⟨.undetermined, .established, .established, .established, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art5Facts where
  approvedInstitutionsWithDegreeConferralQualificationAreDegreeGrantingUnits : FactStatus
  disciplinesAndMajorsWithConferralQualificationAreDegreeGrantingPoints : FactStatus
  degreeGrantingUnitsMayConferCorrespondingDegreesAccordingToThisLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5 :
    LegalModel (Art5Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 5 "1"
       "经审批取得相应学科、专业学位授予资格的高等学校、科学研究机构为学位授予单位，其授予学位的学科、专业为学位授予点。学位授予单位可以依照本法规定授予相应学位。"
     methods := [.literal]
     conclusion := "第5条三项要求全部成立的，第5条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第5条学位授予单位与学位授予点：经审批取得资格的高校科研机构、学位授予点及依法授予学位的认定由外部事实或有权解释核定；“可以”为授权性规范。"
     externalFacts := ["经审批取得相应学科、专业学位授予资格的高等学校、科学研究机构是否为学位授予单位", "其授予学位的学科、专业是否为学位授予点", "学位授予单位是否可以依照本法规定授予相应学位"] },
   fun f =>
     (f.approvedInstitutionsWithDegreeConferralQualificationAreDegreeGrantingUnits.and
        f.disciplinesAndMajorsWithConferralQualificationAreDegreeGrantingPoints).and
        f.degreeGrantingUnitsMayConferCorrespondingDegreesAccordingToThisLaw⟩

theorem art5_iff (f : Art5Facts) :
    art5.expected f = .established ↔
      (f.approvedInstitutionsWithDegreeConferralQualificationAreDegreeGrantingUnits = .established ∧
        f.disciplinesAndMajorsWithConferralQualificationAreDegreeGrantingPoints = .established ∧
        f.degreeGrantingUnitsMayConferCorrespondingDegreesAccordingToThisLaw = .established) := by
  unfold art5
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art5_negated_iff (f : Art5Facts) :
    art5.expected f = .negated ↔
      (f.approvedInstitutionsWithDegreeConferralQualificationAreDegreeGrantingUnits = .negated ∨
        f.disciplinesAndMajorsWithConferralQualificationAreDegreeGrantingPoints = .negated ∨
        f.degreeGrantingUnitsMayConferCorrespondingDegreesAccordingToThisLaw = .negated) := by
  unfold art5
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art5_edges :
    art5.expected ⟨.established, .established, .established⟩ = .established ∧
    art5.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art5.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art5.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art5.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art6Paragraph1Facts where
  stateCouncilEstablishesDegreeCommittee : FactStatus
  committeeLeadsNationalDegreeWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6Paragraph1 :
    LegalModel (Art6Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 6 "1"
       "国务院设立学位委员会，领导全国学位工作。"
     methods := [.literal]
     conclusion := "国务院设立学位委员会 ∧ 领导全国学位工作 两项均成立 → 第6条第1款要求成立。"
     scopeNote := "只核第6条第1款国务院学位委员会设立与领导职责：具体认定由外部事实或有权解释核定。"
     externalFacts := ["国务院是否设立学位委员会", "学位委员会是否领导全国学位工作"] },
   fun f =>
     f.stateCouncilEstablishesDegreeCommittee.and
       f.committeeLeadsNationalDegreeWork⟩

theorem art6_paragraph1_iff (f : Art6Paragraph1Facts) :
    art6Paragraph1.expected f = .established ↔
      (f.stateCouncilEstablishesDegreeCommittee = .established ∧
        f.committeeLeadsNationalDegreeWork = .established) := by
  unfold art6Paragraph1
  simp only [FactStatus.and_eq_established_iff]

theorem art6_paragraph1_negated_iff (f : Art6Paragraph1Facts) :
    art6Paragraph1.expected f = .negated ↔
      (f.stateCouncilEstablishesDegreeCommittee = .negated ∨
        f.committeeLeadsNationalDegreeWork = .negated) := by
  unfold art6Paragraph1
  simp only [FactStatus.and_eq_negated_iff]

theorem art6_paragraph1_edges :
    art6Paragraph1.expected ⟨.established, .established⟩ = .established ∧
    art6Paragraph1.expected ⟨.negated, .established⟩ = .negated ∧
    art6Paragraph1.expected ⟨.established, .negated⟩ = .negated ∧
    art6Paragraph1.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art6Paragraph2Facts where
  hasOneChairmanAndSeveralViceChairmenAndMembers : FactStatus
  appointedAndRemovedByStateCouncil : FactStatus
  termYears : Nat
  deriving DecidableEq, Repr

@[legal_model] def art6Paragraph2 :
    LegalModel (Art6Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 6 "2"
       "国务院学位委员会设主任委员一人，副主任委员和委员若干人。主任委员、副主任委员和委员由国务院任免，每届任期五年。"
     methods := [.literal]
     conclusion := "组成人员设置 ∧ 由国务院任免 ∧ 每届任期恰为5年 → 第6条第2款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第6条第2款委员会组成、任免与任期：主任委员一人、副主任和委员若干人及国务院任免的认定由外部事实或有权解释核定；精确 Nat 任期 5 年（临界值 4/5/6）。"
     externalFacts := ["是否设主任委员一人、副主任委员和委员若干人", "是否由国务院任免", "每届任期年数"] },
   fun f =>
     (f.hasOneChairmanAndSeveralViceChairmenAndMembers.and
        f.appointedAndRemovedByStateCouncil).and
        (FactStatus.ofBool (decide (f.termYears = 5)))⟩

theorem art6_paragraph2_iff (f : Art6Paragraph2Facts) :
    art6Paragraph2.expected f = .established ↔
      (f.hasOneChairmanAndSeveralViceChairmenAndMembers = .established ∧
        f.appointedAndRemovedByStateCouncil = .established ∧ f.termYears = 5) := by
  unfold art6Paragraph2
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]
  grind

theorem art6_paragraph2_negated_iff (f : Art6Paragraph2Facts) :
    art6Paragraph2.expected f = .negated ↔
      (f.hasOneChairmanAndSeveralViceChairmenAndMembers = .negated ∨
        f.appointedAndRemovedByStateCouncil = .negated ∨ f.termYears ≠ 5) := by
  unfold art6Paragraph2
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]
  grind

theorem art6_paragraph2_edges :
    art6Paragraph2.expected ⟨.established, .established, 4⟩ = .negated ∧
    art6Paragraph2.expected ⟨.established, .established, 5⟩ = .established ∧
    art6Paragraph2.expected ⟨.established, .established, 6⟩ = .negated ∧
    art6Paragraph2.expected ⟨.negated, .established, 5⟩ = .negated ∧
    art6Paragraph2.expected ⟨.undetermined, .established, 5⟩ = .undetermined := by
  decide

@[legal_model] structure Art6Paragraph3Facts where
  establishesExpertGroup : FactStatus
  expertGroupResponsibleForDegreeReviewEvaluationQualitySupervisionAndResearchConsultation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6Paragraph3 :
    LegalModel (Art6Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 6 "3"
       "国务院学位委员会设立专家组，负责学位评审评估、质量监督、研究咨询等工作。"
     methods := [.literal]
     conclusion := "设立专家组 ∧ 负责学位评审评估、质量监督、研究咨询等工作 两项均成立 → 第6条第3款要求成立。"
     scopeNote := "只核第6条第3款专家组设立及职责：具体认定由外部事实或有权解释核定；“等”为不穷尽列举。"
     externalFacts := ["国务院学位委员会是否设立专家组", "专家组是否负责学位评审评估、质量监督、研究咨询等工作"] },
   fun f =>
     f.establishesExpertGroup.and
       f.expertGroupResponsibleForDegreeReviewEvaluationQualitySupervisionAndResearchConsultation⟩

theorem art6_paragraph3_iff (f : Art6Paragraph3Facts) :
    art6Paragraph3.expected f = .established ↔
      (f.establishesExpertGroup = .established ∧
        f.expertGroupResponsibleForDegreeReviewEvaluationQualitySupervisionAndResearchConsultation = .established) := by
  unfold art6Paragraph3
  simp only [FactStatus.and_eq_established_iff]

theorem art6_paragraph3_negated_iff (f : Art6Paragraph3Facts) :
    art6Paragraph3.expected f = .negated ↔
      (f.establishesExpertGroup = .negated ∨
        f.expertGroupResponsibleForDegreeReviewEvaluationQualitySupervisionAndResearchConsultation = .negated) := by
  unfold art6Paragraph3
  simp only [FactStatus.and_eq_negated_iff]

theorem art6_paragraph3_edges :
    art6Paragraph3.expected ⟨.established, .established⟩ = .established ∧
    art6Paragraph3.expected ⟨.negated, .established⟩ = .negated ∧
    art6Paragraph3.expected ⟨.established, .negated⟩ = .negated ∧
    art6Paragraph3.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art7Paragraph1Facts where
  establishesAdministrativeOfficeInStateCouncilEducationDepartment : FactStatus
  officeUndertakesDailyWorkOfDegreeCommittee : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7Paragraph1 :
    LegalModel (Art7Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 7 "1"
       "国务院学位委员会在国务院教育行政部门设立办事机构，承担国务院学位委员会日常工作。"
     methods := [.literal]
     conclusion := "在国务院教育行政部门设立办事机构 ∧ 承担日常工作 两项均成立 → 第7条第1款要求成立。"
     scopeNote := "只核第7条第1款办事机构设立与日常工作承担：具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否在国务院教育行政部门设立办事机构", "是否承担国务院学位委员会日常工作"] },
   fun f =>
     f.establishesAdministrativeOfficeInStateCouncilEducationDepartment.and
       f.officeUndertakesDailyWorkOfDegreeCommittee⟩

theorem art7_paragraph1_iff (f : Art7Paragraph1Facts) :
    art7Paragraph1.expected f = .established ↔
      (f.establishesAdministrativeOfficeInStateCouncilEducationDepartment = .established ∧
        f.officeUndertakesDailyWorkOfDegreeCommittee = .established) := by
  unfold art7Paragraph1
  simp only [FactStatus.and_eq_established_iff]

theorem art7_paragraph1_negated_iff (f : Art7Paragraph1Facts) :
    art7Paragraph1.expected f = .negated ↔
      (f.establishesAdministrativeOfficeInStateCouncilEducationDepartment = .negated ∨
        f.officeUndertakesDailyWorkOfDegreeCommittee = .negated) := by
  unfold art7Paragraph1
  simp only [FactStatus.and_eq_negated_iff]

theorem art7_paragraph1_edges :
    art7Paragraph1.expected ⟨.established, .established⟩ = .established ∧
    art7Paragraph1.expected ⟨.negated, .established⟩ = .negated ∧
    art7Paragraph1.expected ⟨.established, .negated⟩ = .negated ∧
    art7Paragraph1.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art7Paragraph2Facts where
  stateCouncilEducationDepartmentIsCompetentAuthority : FactStatus
  responsibleForNationalDegreeManagementWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7Paragraph2 :
    LegalModel (Art7Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 7 "2"
       "国务院教育行政部门负责全国学位管理有关工作。"
     methods := [.literal]
     conclusion := "国务院教育行政部门为主管部门 ∧ 负责全国学位管理有关工作 → 第7条第2款要求成立。"
     scopeNote := "只核第7条第2款国务院教育行政部门全国学位管理职责：具体认定由外部事实或有权解释核定。"
     externalFacts := ["国务院教育行政部门是否为主管部门", "是否负责全国学位管理有关工作"] },
   fun f =>
     f.stateCouncilEducationDepartmentIsCompetentAuthority.and
       f.responsibleForNationalDegreeManagementWork⟩

theorem art7_paragraph2_iff (f : Art7Paragraph2Facts) :
    art7Paragraph2.expected f = .established ↔
      (f.stateCouncilEducationDepartmentIsCompetentAuthority = .established ∧
        f.responsibleForNationalDegreeManagementWork = .established) := by
  unfold art7Paragraph2
  simp only [FactStatus.and_eq_established_iff]

theorem art7_paragraph2_negated_iff (f : Art7Paragraph2Facts) :
    art7Paragraph2.expected f = .negated ↔
      (f.stateCouncilEducationDepartmentIsCompetentAuthority = .negated ∨
        f.responsibleForNationalDegreeManagementWork = .negated) := by
  unfold art7Paragraph2
  simp only [FactStatus.and_eq_negated_iff]

theorem art7_paragraph2_edges :
    art7Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art7Paragraph2.expected ⟨.negated, .established⟩ = .negated ∧
    art7Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art7Paragraph2.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art8Paragraph1Facts where
  provincialGovernmentsEstablishProvincialDegreeCommittees : FactStatus
  underGuidanceOfStateCouncilDegreeCommittee : FactStatus
  leadDegreeWorkInTheirAdministrativeRegions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8Paragraph1 :
    LegalModel (Art8Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 8 "1"
       "省、自治区、直辖市人民政府设立省级学位委员会，在国务院学位委员会的指导下，领导本行政区域学位工作。"
     methods := [.literal]
     conclusion := "省级政府设立省级学位委员会 ∧ 在国务院学位委员会指导下 ∧ 领导本行政区域学位工作 → 第8条第1款要求成立。"
     scopeNote := "只核第8条第1款省级学位委员会设立、指导关系与领导职责：具体认定由外部事实或有权解释核定。"
     externalFacts := ["省级人民政府是否设立省级学位委员会", "省级学位委员会是否在国务院学位委员会指导下", "是否领导本行政区域学位工作"] },
   fun f =>
     (f.provincialGovernmentsEstablishProvincialDegreeCommittees.and
        f.underGuidanceOfStateCouncilDegreeCommittee).and
        f.leadDegreeWorkInTheirAdministrativeRegions⟩

theorem art8_paragraph1_iff (f : Art8Paragraph1Facts) :
    art8Paragraph1.expected f = .established ↔
      (f.provincialGovernmentsEstablishProvincialDegreeCommittees = .established ∧
        f.underGuidanceOfStateCouncilDegreeCommittee = .established ∧
        f.leadDegreeWorkInTheirAdministrativeRegions = .established) := by
  unfold art8Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art8_paragraph1_negated_iff (f : Art8Paragraph1Facts) :
    art8Paragraph1.expected f = .negated ↔
      (f.provincialGovernmentsEstablishProvincialDegreeCommittees = .negated ∨
        f.underGuidanceOfStateCouncilDegreeCommittee = .negated ∨
        f.leadDegreeWorkInTheirAdministrativeRegions = .negated) := by
  unfold art8Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art8_paragraph1_edges :
    art8Paragraph1.expected ⟨.established, .established, .established⟩ = .established ∧
    art8Paragraph1.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art8Paragraph1.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art8Paragraph1.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art8Paragraph1.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art8Paragraph2Facts where
  provincialEducationDepartmentsAreCompetentAuthorities : FactStatus
  responsibleForDegreeManagementWorkInTheirAdministrativeRegions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8Paragraph2 :
    LegalModel (Art8Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 8 "2"
       "省、自治区、直辖市人民政府教育行政部门负责本行政区域学位管理有关工作。"
     methods := [.literal]
     conclusion := "省级教育行政部门为主管部门 ∧ 负责本行政区域学位管理有关工作 → 第8条第2款要求成立。"
     scopeNote := "只核第8条第2款省级教育行政部门学位管理职责：具体认定由外部事实或有权解释核定。"
     externalFacts := ["省级人民政府教育行政部门是否为主管部门", "是否负责本行政区域学位管理有关工作"] },
   fun f =>
     f.provincialEducationDepartmentsAreCompetentAuthorities.and
       f.responsibleForDegreeManagementWorkInTheirAdministrativeRegions⟩

theorem art8_paragraph2_iff (f : Art8Paragraph2Facts) :
    art8Paragraph2.expected f = .established ↔
      (f.provincialEducationDepartmentsAreCompetentAuthorities = .established ∧
        f.responsibleForDegreeManagementWorkInTheirAdministrativeRegions = .established) := by
  unfold art8Paragraph2
  simp only [FactStatus.and_eq_established_iff]

theorem art8_paragraph2_negated_iff (f : Art8Paragraph2Facts) :
    art8Paragraph2.expected f = .negated ↔
      (f.provincialEducationDepartmentsAreCompetentAuthorities = .negated ∨
        f.responsibleForDegreeManagementWorkInTheirAdministrativeRegions = .negated) := by
  unfold art8Paragraph2
  simp only [FactStatus.and_eq_negated_iff]

theorem art8_paragraph2_edges :
    art8Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art8Paragraph2.expected ⟨.negated, .established⟩ = .negated ∧
    art8Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art8Paragraph2.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art9Paragraph1Facts where
  degreeGrantingUnitsEstablishDegreeEvaluationCommittees : FactStatus
  deliberatesImplementationMeasuresAndSpecificStandards : FactStatus
  deliberatesAdditionAndRevocationOfDegreeGrantingPoints : FactStatus
  resolvesOnGrantingNonGrantingAndRevokingDegrees : FactStatus
  studiesAndHandlesDegreeGrantingDisputes : FactStatus
  acceptsComplaintsAndReportsRelatedToDegrees : FactStatus
  deliberatesOtherDegreeRelatedMatters : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9Paragraph1 :
    LegalModel (Art9Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 9 "1"
       "学位授予单位设立学位评定委员会，履行下列职责：\n（一）审议本单位学位授予的实施办法和具体标准；\n（二）审议学位授予点的增设、撤销等事项；\n（三）作出授予、不授予、撤销相应学位的决议；\n（四）研究处理学位授予争议；\n（五）受理与学位相关的投诉或者举报；\n（六）审议其他与学位相关的事项。"
     methods := [.literal]
     conclusion := "第9条第1款设立学位评定委员会及六项职责全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第9条第1款学位评定委员会设立与六项职责：具体认定由外部事实或有权解释核定；“其他与学位相关的事项”为兜底授权，由有权解释核定。"
     externalFacts := ["学位授予单位是否设立学位评定委员会", "是否审议本单位学位授予实施办法和具体标准", "是否审议学位授予点增设撤销等事项", "是否作出授予不授予撤销相应学位决议", "是否研究处理学位授予争议", "是否受理与学位相关投诉或举报", "是否审议其他与学位相关事项"] },
   fun f =>
     (((f.degreeGrantingUnitsEstablishDegreeEvaluationCommittees.and
        f.deliberatesImplementationMeasuresAndSpecificStandards).and
        (f.deliberatesAdditionAndRevocationOfDegreeGrantingPoints.and
          f.resolvesOnGrantingNonGrantingAndRevokingDegrees)).and
        ((f.studiesAndHandlesDegreeGrantingDisputes.and
          f.acceptsComplaintsAndReportsRelatedToDegrees).and
          f.deliberatesOtherDegreeRelatedMatters))⟩

theorem art9_paragraph1_iff (f : Art9Paragraph1Facts) :
    art9Paragraph1.expected f = .established ↔
      (f.degreeGrantingUnitsEstablishDegreeEvaluationCommittees = .established ∧
        f.deliberatesImplementationMeasuresAndSpecificStandards = .established ∧
        f.deliberatesAdditionAndRevocationOfDegreeGrantingPoints = .established ∧
        f.resolvesOnGrantingNonGrantingAndRevokingDegrees = .established ∧
        f.studiesAndHandlesDegreeGrantingDisputes = .established ∧
        f.acceptsComplaintsAndReportsRelatedToDegrees = .established ∧
        f.deliberatesOtherDegreeRelatedMatters = .established) := by
  unfold art9Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art9_paragraph1_negated_iff (f : Art9Paragraph1Facts) :
    art9Paragraph1.expected f = .negated ↔
      (f.degreeGrantingUnitsEstablishDegreeEvaluationCommittees = .negated ∨
        f.deliberatesImplementationMeasuresAndSpecificStandards = .negated ∨
        f.deliberatesAdditionAndRevocationOfDegreeGrantingPoints = .negated ∨
        f.resolvesOnGrantingNonGrantingAndRevokingDegrees = .negated ∨
        f.studiesAndHandlesDegreeGrantingDisputes = .negated ∨
        f.acceptsComplaintsAndReportsRelatedToDegrees = .negated ∨
        f.deliberatesOtherDegreeRelatedMatters = .negated) := by
  unfold art9Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art9_paragraph1_edges :
    art9Paragraph1.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art9Paragraph1.expected ⟨.negated, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art9Paragraph1.expected ⟨.established, .negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art9Paragraph1.expected ⟨.established, .established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art9Paragraph1.expected ⟨.established, .established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art9Paragraph1.expected ⟨.established, .established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art9Paragraph1.expected ⟨.established, .established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art9Paragraph1.expected ⟨.established, .established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art9Paragraph1.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art9Paragraph2Facts where
  mayEstablishSeveralSubcommitteesToAssistWork : FactStatus
  mayEntrustSubcommitteesToPerformCorrespondingDuties : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9Paragraph2 :
    LegalModel (Art9Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 9 "2"
       "学位评定委员会可以设立若干分委员会协助开展工作，并可以委托分委员会履行相应职责。"
     methods := [.literal]
     conclusion := "可设立分委员会协助工作 ∧ 可委托分委员会履行相应职责 两项均成立 → 第9条第2款要求成立。"
     scopeNote := "只核第9条第2款分委员会设立与职责委托：两项“可以”为授权性规范；具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否可以设立若干分委员会协助开展工作", "是否可以委托分委员会履行相应职责"] },
   fun f =>
     f.mayEstablishSeveralSubcommitteesToAssistWork.and
       f.mayEntrustSubcommitteesToPerformCorrespondingDuties⟩

theorem art9_paragraph2_iff (f : Art9Paragraph2Facts) :
    art9Paragraph2.expected f = .established ↔
      (f.mayEstablishSeveralSubcommitteesToAssistWork = .established ∧
        f.mayEntrustSubcommitteesToPerformCorrespondingDuties = .established) := by
  unfold art9Paragraph2
  simp only [FactStatus.and_eq_established_iff]

theorem art9_paragraph2_negated_iff (f : Art9Paragraph2Facts) :
    art9Paragraph2.expected f = .negated ↔
      (f.mayEstablishSeveralSubcommitteesToAssistWork = .negated ∨
        f.mayEntrustSubcommitteesToPerformCorrespondingDuties = .negated) := by
  unfold art9Paragraph2
  simp only [FactStatus.and_eq_negated_iff]

theorem art9_paragraph2_edges :
    art9Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art9Paragraph2.expected ⟨.negated, .established⟩ = .negated ∧
    art9Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art9Paragraph2.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1.reading.source.provision.article.base, art1.reading.source.provision.paragraph),
     (art2.reading.source.provision.article.base, art2.reading.source.provision.paragraph),
     (art3.reading.source.provision.article.base, art3.reading.source.provision.paragraph),
     (art4.reading.source.provision.article.base, art4.reading.source.provision.paragraph),
     (art5.reading.source.provision.article.base, art5.reading.source.provision.paragraph),
     (art6Paragraph1.reading.source.provision.article.base, art6Paragraph1.reading.source.provision.paragraph),
     (art6Paragraph2.reading.source.provision.article.base, art6Paragraph2.reading.source.provision.paragraph),
     (art6Paragraph3.reading.source.provision.article.base, art6Paragraph3.reading.source.provision.paragraph),
     (art7Paragraph1.reading.source.provision.article.base, art7Paragraph1.reading.source.provision.paragraph),
     (art7Paragraph2.reading.source.provision.article.base, art7Paragraph2.reading.source.provision.paragraph),
     (art8Paragraph1.reading.source.provision.article.base, art8Paragraph1.reading.source.provision.paragraph),
     (art8Paragraph2.reading.source.provision.article.base, art8Paragraph2.reading.source.provision.paragraph),
     (art9Paragraph1.reading.source.provision.article.base, art9Paragraph1.reading.source.provision.paragraph),
     (art9Paragraph2.reading.source.provision.article.base, art9Paragraph2.reading.source.provision.paragraph)] =
      [(1, "1"), (2, "1"), (3, "1"), (4, "1"), (5, "1"), (6, "1"), (6, "2"), (6, "3"),
       (7, "1"), (7, "2"), (8, "1"), (8, "2"), (9, "1"), (9, "2")] := rfl

end CnLaw.Semantics.Administrative.Degree.GeneralProvisions
