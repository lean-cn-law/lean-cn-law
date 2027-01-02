import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第二十九条：依法履职、队伍建设、培训考核与职业道德

现行《中华人民共和国进出口商品检验法》（`cn_05_008`，2021-04-29 修正并施行）第二十九条：

国家商检部门和商检机构履行职责，必须遵守法律，维护国家利益，依照法定职权和法定程序严格执法，接受监督。

国家商检部门和商检机构应当根据依法履行职责的需要，加强队伍建设，使商检工作人员具有良好的政治、业务素质。商检工作人员应当定期接受业务培训和考核，经考核合格，方可上岗执行职务。

商检工作人员必须忠于职守，文明服务，遵守职业道德，不得滥用职权，谋取私利。

本模块分款及分句核验第29条：
- 第1款：遵守法律 ∧ 维护国家利益 ∧ 依照法定职权程序严格执法 ∧ 接受监督 → 第1款要求成立。
- 第2款第一句：加强队伍建设 ∧ 工作人员具有良好政治业务素质 → 要求成立。
- 第2款第二句：定期接受业务培训考核 ∧ 经考核合格方可上岗执行职务 → 要求成立。
- 第3款：忠于职守 ∧ 文明服务 ∧ 遵守职业道德 ∧ 不得滥用职权谋取私利 → 第3款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.DutyConductAndTeamBuilding

open CnLaw CnLaw.Organization

@[legal_model] structure LawfulPerformanceFacts where
  /-- 遵守法律。 -/
  compliesWithLaw : FactStatus
  /-- 维护国家利益。 -/
  safeguardsNationalInterest : FactStatus
  /-- 依照法定职权和法定程序严格执法。 -/
  strictlyEnforcesPerStatutoryAuthorityAndProcedure : FactStatus
  /-- 接受监督。 -/
  acceptsSupervision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29LawfulPerformance :
    LegalModel (LawfulPerformanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 29 "1"
       "国家商检部门和商检机构履行职责，必须遵守法律，维护国家利益，依照法定职权和法定程序严格执法，接受监督。"
     methods := [.literal]
     conclusion := "遵守法律 ∧ 维护国家利益 ∧ 依照法定职权和程序严格执法 ∧ 接受监督的，第29条第1款要求成立；四项之一不成立的不成立。"
     scopeNote := "只核第29条第1款四项：遵守法律、维护国家利益、依法定职权程序执法及接受监督的认定由外部事实或有权解释核定。"
     externalFacts := ["是否遵守法律，是否维护国家利益，是否依照法定职权和法定程序严格执法，是否接受监督。"] },
   fun f =>
     (f.compliesWithLaw.and f.safeguardsNationalInterest).and
       (f.strictlyEnforcesPerStatutoryAuthorityAndProcedure.and f.acceptsSupervision)⟩

theorem art29_lawful_performance_iff (f : LawfulPerformanceFacts) :
    art29LawfulPerformance.expected f = .established ↔
      (f.compliesWithLaw = .established ∧
        f.safeguardsNationalInterest = .established ∧
        f.strictlyEnforcesPerStatutoryAuthorityAndProcedure = .established ∧
        f.acceptsSupervision = .established) := by
  unfold art29LawfulPerformance
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art29_lawful_performance_negated_iff (f : LawfulPerformanceFacts) :
    art29LawfulPerformance.expected f = .negated ↔
      (f.compliesWithLaw = .negated ∨
        f.safeguardsNationalInterest = .negated ∨
        f.strictlyEnforcesPerStatutoryAuthorityAndProcedure = .negated ∨
        f.acceptsSupervision = .negated) := by
  unfold art29LawfulPerformance
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art29_lawful_performance_edges :
    art29LawfulPerformance.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art29LawfulPerformance.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art29LawfulPerformance.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art29LawfulPerformance.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art29LawfulPerformance.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art29LawfulPerformance.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure TeamBuildingFacts where
  /-- 加强队伍建设。 -/
  strengthensTeamBuilding : FactStatus
  /-- 商检工作人员具有良好的政治、业务素质。 -/
  staffHaveGoodPoliticalAndProfessionalQualities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29TeamBuilding :
    LegalModel (TeamBuildingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 29 "2"
       "国家商检部门和商检机构应当根据依法履行职责的需要，加强队伍建设，使商检工作人员具有良好的政治、业务素质。商检工作人员应当定期接受业务培训和考核，经考核合格，方可上岗执行职务。"
     methods := [.literal]
     conclusion := "加强队伍建设 ∧ 工作人员具有良好政治业务素质的，第29条第2款第一句要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第29条第2款第一句：队伍建设及工作人员政治业务素质的认定由外部事实或有权解释核定。"
     externalFacts := ["是否根据依法履行职责的需要加强队伍建设，商检工作人员是否具有良好的政治、业务素质。"] },
   fun f =>
     f.strengthensTeamBuilding.and f.staffHaveGoodPoliticalAndProfessionalQualities⟩

theorem art29_team_building_iff (f : TeamBuildingFacts) :
    art29TeamBuilding.expected f = .established ↔
      (f.strengthensTeamBuilding = .established ∧
        f.staffHaveGoodPoliticalAndProfessionalQualities = .established) := by
  unfold art29TeamBuilding
  simp only [FactStatus.and_eq_established_iff]

theorem art29_team_building_negated_iff (f : TeamBuildingFacts) :
    art29TeamBuilding.expected f = .negated ↔
      (f.strengthensTeamBuilding = .negated ∨
        f.staffHaveGoodPoliticalAndProfessionalQualities = .negated) := by
  unfold art29TeamBuilding
  simp only [FactStatus.and_eq_negated_iff]

theorem art29_team_building_edges :
    art29TeamBuilding.expected ⟨.established, .established⟩ = .established ∧
    art29TeamBuilding.expected ⟨.negated, .established⟩ = .negated ∧
    art29TeamBuilding.expected ⟨.established, .negated⟩ = .negated ∧
    art29TeamBuilding.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure TrainingAssessmentFacts where
  /-- 商检工作人员定期接受业务培训和考核。 -/
  staffReceiveRegularProfessionalTrainingAndAssessment : FactStatus
  /-- 经考核合格，方可上岗执行职务。 -/
  passAssessmentBeforeTakingPost : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29TrainingAssessment :
    LegalModel (TrainingAssessmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 29 "2"
       "国家商检部门和商检机构应当根据依法履行职责的需要，加强队伍建设，使商检工作人员具有良好的政治、业务素质。商检工作人员应当定期接受业务培训和考核，经考核合格，方可上岗执行职务。"
     methods := [.literal]
     conclusion := "定期接受业务培训和考核 ∧ 经考核合格方可上岗执行职务的，第29条第2款第二句要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第29条第2款第二句：定期培训考核及考核合格上岗的认定由外部事实或有权解释核定。"
     externalFacts := ["商检工作人员是否定期接受业务培训和考核，是否经考核合格方可上岗执行职务。"] },
   fun f =>
     f.staffReceiveRegularProfessionalTrainingAndAssessment.and
       f.passAssessmentBeforeTakingPost⟩

theorem art29_training_assessment_iff (f : TrainingAssessmentFacts) :
    art29TrainingAssessment.expected f = .established ↔
      (f.staffReceiveRegularProfessionalTrainingAndAssessment = .established ∧
        f.passAssessmentBeforeTakingPost = .established) := by
  unfold art29TrainingAssessment
  simp only [FactStatus.and_eq_established_iff]

theorem art29_training_assessment_negated_iff (f : TrainingAssessmentFacts) :
    art29TrainingAssessment.expected f = .negated ↔
      (f.staffReceiveRegularProfessionalTrainingAndAssessment = .negated ∨
        f.passAssessmentBeforeTakingPost = .negated) := by
  unfold art29TrainingAssessment
  simp only [FactStatus.and_eq_negated_iff]

theorem art29_training_assessment_edges :
    art29TrainingAssessment.expected ⟨.established, .established⟩ = .established ∧
    art29TrainingAssessment.expected ⟨.negated, .established⟩ = .negated ∧
    art29TrainingAssessment.expected ⟨.established, .negated⟩ = .negated ∧
    art29TrainingAssessment.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure ConductFacts where
  /-- 忠于职守。 -/
  loyalToDuty : FactStatus
  /-- 文明服务。 -/
  civilService : FactStatus
  /-- 遵守职业道德。 -/
  observesProfessionalEthics : FactStatus
  /-- 不得滥用职权，谋取私利。 -/
  noAbuseOfPowerOrPrivateGain : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29Conduct :
    LegalModel (ConductFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 29 "3"
       "商检工作人员必须忠于职守，文明服务，遵守职业道德，不得滥用职权，谋取私利。"
     methods := [.literal]
     conclusion := "忠于职守 ∧ 文明服务 ∧ 遵守职业道德 ∧ 不滥用职权谋取私利的，第29条第3款要求成立；四项之一不成立的不成立。"
     scopeNote := "只核第29条第3款四项：忠于职守、文明服务、职业道德及不滥用职权谋私的认定由外部事实或有权解释核定。"
     externalFacts := ["商检工作人员是否忠于职守，是否文明服务，是否遵守职业道德，是否滥用职权谋取私利。"] },
   fun f =>
     (f.loyalToDuty.and f.civilService).and
       (f.observesProfessionalEthics.and f.noAbuseOfPowerOrPrivateGain)⟩

theorem art29_conduct_iff (f : ConductFacts) :
    art29Conduct.expected f = .established ↔
      (f.loyalToDuty = .established ∧
        f.civilService = .established ∧
        f.observesProfessionalEthics = .established ∧
        f.noAbuseOfPowerOrPrivateGain = .established) := by
  unfold art29Conduct
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art29_conduct_negated_iff (f : ConductFacts) :
    art29Conduct.expected f = .negated ↔
      (f.loyalToDuty = .negated ∨
        f.civilService = .negated ∨
        f.observesProfessionalEthics = .negated ∨
        f.noAbuseOfPowerOrPrivateGain = .negated) := by
  unfold art29Conduct
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art29_conduct_edges :
    art29Conduct.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art29Conduct.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art29Conduct.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art29Conduct.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art29Conduct.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art29Conduct.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art29LawfulPerformance.reading.source.provision.article.base,
        art29LawfulPerformance.reading.source.provision.paragraph),
     (art29TeamBuilding.reading.source.provision.article.base,
        art29TeamBuilding.reading.source.provision.paragraph),
     (art29TrainingAssessment.reading.source.provision.article.base,
        art29TrainingAssessment.reading.source.provision.paragraph),
     (art29Conduct.reading.source.provision.article.base,
        art29Conduct.reading.source.provision.paragraph)] =
      [(29, "1"), (29, "2"), (29, "2"), (29, "3")] := rfl

end CnLaw.Semantics.Economic.ImportExportInspection.DutyConductAndTeamBuilding
