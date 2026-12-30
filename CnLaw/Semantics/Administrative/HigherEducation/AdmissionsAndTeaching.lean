import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 高等教育法第31至34条 人才培养任务、招生和教学自主权
2018-12-29 第二次修正施行。2026-12-30 核对教育部公布文本和主席令第二十三号。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202204/t20220421_620257.html
https://www.12371.cn/2018/12/30/ARTI1546152207663339.shtml

按同一高校核实各自的工作和决定。各项自主范围独立判断，不将局部依据当作整个项目合法性的结论。
-/

namespace CnLaw.Semantics.Administrative.HigherEducation.AdmissionsAndTeaching
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive AcademicRule where
  | mission
  | admissions
  | programs
  | teaching
  deriving Repr, DecidableEq

@[legal_model] def missionClause : LegalModel (List AcademicRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_035", "2018-12-29"⟩ (ArticleId.ordinary 31) "1"
       "高等学校应当以培养人才为中心，开展教学、科学研究和社会服务，保证教育教学质量达到国家规定的标准。"
     methods := [.literal]
     conclusion := "高校应以人才培养为中心，开展教学、科学研究、社会服务并保证教育教学质量达到国家规定标准。"
     scopeNote := "评价学校法定任务，不把一项成绩当作其他任务已落实。" },
    [.mission]⟩

@[legal_model] def missionMapping : LegalModel.EnumerationMapping missionClause :=
  missionClause.mapSingleExplicit
    "高等学校应当以培养人才为中心，开展教学、科学研究和社会服务，保证教育教学质量达到国家规定的标准" [.mission]

@[norm_projection] def missionProjection :
    LegalModel.EnumerationProjection missionClause :=
  missionMapping.statement .duty "高等学校"
    (decode := missionMapping.decodeExact
      "应当以培养人才为中心，开展教学、科学研究和社会服务，保证教育教学质量达到国家规定的标准"
      "高等学校应当以培养人才为中心，开展教学、科学研究和社会服务，保证教育教学质量达到国家规定的标准")
    (wrongActors := ["招生中介机构"])

@[legal_model] def admissionsClause : LegalModel (List AcademicRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_035", "2018-12-29"⟩ (ArticleId.ordinary 32) "1"
       "高等学校根据社会需求、办学条件和国家核定的办学规模，制定招生方案，自主调节系科招生比例。"
     methods := [.literal]
     conclusion := "制定招生方案、调节系科招生比例均须根据社会需求、办学条件和国家核定的办学规模。"
     scopeNote := "不能据系科比例调整权推导变更办学规模的权限。" },
    [.admissions]⟩

@[legal_model] def admissionsMapping : LegalModel.EnumerationMapping admissionsClause :=
  admissionsClause.mapSingleExplicit
    "高等学校根据社会需求、办学条件和国家核定的办学规模，制定招生方案，自主调节系科招生比例" [.admissions]

@[norm_projection] def admissionsProjection :
    LegalModel.EnumerationProjection admissionsClause :=
  admissionsMapping.statement .authority "高等学校"
    (decode := admissionsMapping.decodeExact
      "根据社会需求、办学条件和国家核定的办学规模，制定招生方案，自主调节系科招生比例"
      "高等学校根据社会需求、办学条件和国家核定的办学规模，制定招生方案，自主调节系科招生比例")
    (prerequisites := ["根据社会需求、办学条件和国家核定的办学规模"])
    (wrongActors := ["招生中介机构"])

@[legal_model] def programsClause : LegalModel (List AcademicRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_035", "2018-12-29"⟩ (ArticleId.ordinary 33) "1"
       "高等学校依法自主设置和调整学科、专业。"
     methods := [.literal]
     conclusion := "高校依法自主设置、调整学科和专业。"
     scopeNote := "所查设置或调整事项须单独核实适用规范和程序。" },
    [.programs]⟩

@[legal_model] def programsMapping : LegalModel.EnumerationMapping programsClause :=
  programsClause.mapSingleExplicit
    "高等学校依法自主设置和调整学科、专业" [.programs]

@[norm_projection] def programsProjection :
    LegalModel.EnumerationProjection programsClause :=
  programsMapping.statement .authority "高等学校"
    (decode := programsMapping.decodeExact
      "依法自主设置和调整学科、专业"
      "高等学校依法自主设置和调整学科、专业")
    (wrongActors := ["招生中介机构"])

@[legal_model] def teachingClause : LegalModel (List AcademicRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_035", "2018-12-29"⟩ (ArticleId.ordinary 34) "1"
       "高等学校根据教学需要，自主制定教学计划、选编教材、组织实施教学活动。"
     methods := [.literal]
     conclusion := "高校根据教学需要自主制定教学计划、选编教材、组织实施教学活动。"
     scopeNote := "只查本条自主范围，不推定教材审核等其他程序已完成。" },
    [.teaching]⟩

@[legal_model] def teachingMapping : LegalModel.EnumerationMapping teachingClause :=
  teachingClause.mapSingleExplicit
    "高等学校根据教学需要，自主制定教学计划、选编教材、组织实施教学活动" [.teaching]

@[norm_projection] def teachingProjection :
    LegalModel.EnumerationProjection teachingClause :=
  teachingMapping.statement .authority "高等学校"
    (decode := teachingMapping.decodeExact
      "根据教学需要，自主制定教学计划、选编教材、组织实施教学活动"
      "高等学校根据教学需要，自主制定教学计划、选编教材、组织实施教学活动")
    (prerequisites := ["根据教学需要"])
    (wrongActors := ["招生中介机构"])

example :
    [missionClause.expected, admissionsClause.expected, programsClause.expected,
     teachingClause.expected].flatten =
     [.mission, .admissions, .programs, .teaching] := rfl

/-! ## 第31条 学校任务与教育教学质量 -/

@[legal_model] structure Mission where
  talentAtCenter : FactStatus
  teaching : FactStatus
  research : FactStatus
  socialService : FactStatus
  nationalQuality : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def missionGap : LegalModel (FactStatus → Mission → FactStatus) :=
  ⟨{ source := missionClause.reading.source
     methods := [.literal]
     conclusion := "高校未以人才培养为中心，未开展教学、科学研究或社会服务，或教育教学质量未达国家规定标准，均有相应缺口。"
     scopeNote := "按所查期间整体核查，不从一门课程或一个项目推定学校整体工作。"
     externalFacts := ["高校身份、人才培养中心地位、教学科研和社会服务的开展情况、教育教学质量是否达到国家规定标准。"] },
    fun university m => university.and
      (m.talentAtCenter.and (m.teaching.and (m.research.and
        (m.socialService.and m.nationalQuality)))).not⟩

theorem mission_gap_iff (u : FactStatus) (m : Mission) :
    missionGap.expected u m = .established ↔ u = .established ∧
      (m.talentAtCenter = .negated ∨ m.teaching = .negated ∨ m.research = .negated ∨
       m.socialService = .negated ∨ m.nationalQuality = .negated) := by
  simp only [missionGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem mission_gap_excluded (u : FactStatus) (m : Mission) :
    missionGap.expected u m = .negated ↔ u = .negated ∨
      (m.talentAtCenter = .established ∧ m.teaching = .established ∧
       m.research = .established ∧ m.socialService = .established ∧
       m.nationalQuality = .established) := by
  simp only [missionGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem quality_and_service :
    let m : Mission := ⟨.established, .established, .established, .established, .undetermined⟩
    missionGap.expected .established m = .undetermined ∧
    missionGap.expected .established { m with socialService := .negated } = .established ∧
    missionGap.expected .established { m with nationalQuality := .negated } = .established :=
  by decide

/-! ## 第32条 对每项招生决定分别查明依据 -/

@[legal_model] structure AdmissionBasis where
  socialDemand : FactStatus
  institutionalConditions : FactStatus
  approvedScale : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def admissionsBasis : LegalModel (AdmissionBasis → FactStatus) :=
  ⟨{ source := admissionsClause.reading.source
     methods := [.literal]
     conclusion := "招生决定须根据社会需求、办学条件和国家核定的办学规模。"
     scopeNote := "核对的是该决定是否以上述各项为依据，不将需求大小、条件优劣直接化作结论。"
     externalFacts := ["同一决定是否根据社会需求、学校办学条件及国家核定的办学规模作出。"] },
    fun b => b.socialDemand.and (b.institutionalConditions.and b.approvedScale)⟩

theorem basis_iff (b : AdmissionBasis) :
    (admissionsBasis.expected b = .established ↔ b.socialDemand = .established ∧
      b.institutionalConditions = .established ∧ b.approvedScale = .established) ∧
    (admissionsBasis.expected b = .negated ↔ b.socialDemand = .negated ∨
      b.institutionalConditions = .negated ∨ b.approvedScale = .negated) := by
  simp only [admissionsBasis, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def admissionDecision :
    LegalModel (FactStatus → FactStatus → FactStatus → AdmissionBasis → FactStatus) :=
  ⟨{ source := admissionsClause.reading.source
     methods := [.literal]
     conclusion := "高校具备本条所列依据的招生方案制定或系科招生比例调节，属于本条规定的决定范围。"
     scopeNote := "只问本条依据，不将调整系科招生比例解释成可以自行变更国家核定的办学规模。"
     externalFacts := ["高校身份、是否制定招生方案、是否调节系科招生比例、该项决定所据事实。"] },
    fun u plan ratio b => u.and ((plan.or ratio).and (admissionsBasis.expected b))⟩

theorem admission_decision_iff (u p r : FactStatus) (b : AdmissionBasis) :
    (admissionDecision.expected u p r b = .established ↔ u = .established ∧
      (p = .established ∨ r = .established) ∧ admissionsBasis.expected b = .established) ∧
    (admissionDecision.expected u p r b = .negated ↔ u = .negated ∨
      (p = .negated ∧ r = .negated) ∨ admissionsBasis.expected b = .negated) := by
  simp only [admissionDecision, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem ratio_is_not_expansion :
    let b : AdmissionBasis := ⟨.established, .established, .established⟩
    admissionDecision.expected .established .negated .established b = .established ∧
    admissionDecision.expected .established .negated .negated b = .negated ∧
    admissionDecision.expected .established .negated .established
      { b with approvedScale := .undetermined } = .undetermined ∧
    admissionDecision.expected .established .established .negated
      { b with approvedScale := .negated } = .negated := by decide

/-! ## 第33条 对象、行为与依法行使 -/

@[legal_model] structure ProgramAction where
  discipline : FactStatus
  major : FactStatus
  settingUp : FactStatus
  adjustment : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def programSubject : LegalModel (ProgramAction → FactStatus) :=
  ⟨{ source := programsClause.reading.source
     methods := [.literal]
     conclusion := "学科或专业的设置或调整属于本条列明的事项。"
     scopeNote := "按单一事项核对对象及行为。事项归类不等于相关法定条件已满足。"
     externalFacts := ["所查对象是否为学科、专业，所查行为是否为设置、调整。"] },
    fun a => (a.discipline.or a.major).and (a.settingUp.or a.adjustment)⟩

theorem program_subject_iff (a : ProgramAction) :
    (programSubject.expected a = .established ↔
      (a.discipline = .established ∨ a.major = .established) ∧
      (a.settingUp = .established ∨ a.adjustment = .established)) ∧
    (programSubject.expected a = .negated ↔
      (a.discipline = .negated ∧ a.major = .negated) ∨
      (a.settingUp = .negated ∧ a.adjustment = .negated)) := by
  simp only [programSubject, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def programDecision :
    LegalModel (FactStatus → ProgramAction → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := programsClause.reading.source
     methods := [.literal]
     conclusion := "高校依法自主设置或调整学科、专业。"
     scopeNote := "依法要件拆为适用实体条件与程序要求，不指定每一事项须经同一审批。无相应要求须有依据。"
     externalFacts := ["高校身份、事项、实体条件及适用的法定程序是否满足，依法无该项要求时视为该项满足。"] },
    fun u a substantive procedural =>
      (u.and (programSubject.expected a)).and (substantive.and procedural)⟩

theorem program_decision_iff (u : FactStatus) (a : ProgramAction) (s p : FactStatus) :
    (programDecision.expected u a s p = .established ↔
      (u = .established ∧ programSubject.expected a = .established) ∧
      s = .established ∧ p = .established) ∧
    (programDecision.expected u a s p = .negated ↔
      (u = .negated ∨ programSubject.expected a = .negated) ∨
      s = .negated ∨ p = .negated) := by
  simp only [programDecision, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

theorem admission_not_authorization :
    let a : ProgramAction := ⟨.negated, .established, .established, .negated⟩
    admissionDecision.expected .established .established .negated
      ⟨.established, .established, .established⟩ = .established ∧
    programSubject.expected a = .established ∧
    programDecision.expected .established a .established .undetermined = .undetermined ∧
    programDecision.expected .established a .established .negated = .negated := by decide

theorem adjusted_discipline :
    let a : ProgramAction := ⟨.established, .negated, .negated, .established⟩
    programDecision.expected .established a .established .established = .established ∧
    programDecision.expected .established a .undetermined .established = .undetermined ∧
    programSubject.expected { a with adjustment := .negated } = .negated := by decide

/-! ## 第34条 教学需要与自主事项 -/

@[legal_model] structure TeachingAction where
  curriculum : FactStatus
  materials : FactStatus
  instruction : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def teachingDecision :
    LegalModel (FactStatus → FactStatus → TeachingAction → FactStatus) :=
  ⟨{ source := teachingClause.reading.source
     methods := [.literal]
     conclusion := "高校根据教学需要可自主制定教学计划、选编教材或组织实施教学活动。"
     scopeNote := "只判断本条所列自主事项及依据，不据此推定具体教材已经通过审核。"
     externalFacts := ["高校身份、是否根据教学需要作出决定、该决定是否属制定教学计划、选编教材、组织实施教学活动。"] },
    fun u need a => (u.and need).and (a.curriculum.or (a.materials.or a.instruction))⟩

theorem teaching_decision_iff (u n : FactStatus) (a : TeachingAction) :
    (teachingDecision.expected u n a = .established ↔
      (u = .established ∧ n = .established) ∧
      (a.curriculum = .established ∨ a.materials = .established ∨ a.instruction = .established)) ∧
    (teachingDecision.expected u n a = .negated ↔
      (u = .negated ∨ n = .negated) ∨
      (a.curriculum = .negated ∧ a.materials = .negated ∧ a.instruction = .negated)) := by
  simp only [teachingDecision, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem material_selection :
    let a : TeachingAction := ⟨.negated, .established, .negated⟩
    teachingDecision.expected .established .established a = .established ∧
    teachingDecision.expected .established .undetermined a = .undetermined ∧
    teachingDecision.expected .established .negated a = .negated ∧
    teachingDecision.expected .negated .established a = .negated := by decide

theorem teaching_needs_not_admission :
    teachingDecision.expected .established .established
      ⟨.established, .negated, .negated⟩ = .established ∧
    admissionDecision.expected .established .negated .established
      ⟨.established, .undetermined, .established⟩ = .undetermined ∧
    missionGap.expected .established
      ⟨.established, .established, .established, .established, .negated⟩ = .established := by decide

theorem decisions_sources :
    let ref (n : Nat) : LawSource.Provision :=
      ⟨.registered "cn_04_035", "2018-12-29", ArticleId.ordinary n, "1"⟩
    [missionClause.reading, admissionsClause.reading, programsClause.reading,
      teachingClause.reading].map (·.source.provision) = [ref 31, ref 32, ref 33, ref 34] := rfl

end CnLaw.Semantics.Administrative.HigherEducation.AdmissionsAndTeaching
