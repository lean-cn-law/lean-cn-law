import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 残疾人就业服务和岗位技术培训
残疾人保障法第37、39条。2018-10-26 修正并施行。2026-12-30 核对法律和主席令第十六号。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_e9c44b3164b84489b5c315e27753dc24.html
https://www.12371.cn/2018/10/26/ARTI1540564763120540.shtml

第37条分别检查对个人提供的服务与机构组织开展的工作。第39条检查所在单位对职工的培训。
另参残疾人就业条例第14、22条。 https://mzj.gz.gov.cn/gk/mzXingZhengFaGuiKu/content/post_10818850.html
同一机构可能兼有不同身份，同一培训也可能同时服务于不同职责。各项按事实分别评价。
-/

namespace CnLaw.Semantics.Social.DisabilityRehabSecurity.ServicesAndTraining
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive TrainingRule where
  | publicService
  | program
  | workplace
  deriving Repr, DecidableEq

@[legal_model] def publicServiceClause : LegalModel (List TrainingRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ (ArticleId.ordinary 37) "1"
       "政府有关部门设立的公共就业服务机构，应当为残疾人免费提供就业服务。"
     methods := [.literal]
     conclusion := "政府有关部门设立的公共就业服务机构应免费为残疾人提供就业服务。"
     scopeNote := "逐项核对经办机构、服务对象和就业服务内容。" },
    [.publicService]⟩

@[legal_model] def publicServiceMapping : LegalModel.EnumerationMapping publicServiceClause :=
  publicServiceClause.mapSingleExplicit
    "政府有关部门设立的公共就业服务机构，应当为残疾人免费提供就业服务" [.publicService]

@[norm_projection] def publicServiceProjection :
    LegalModel.EnumerationProjection publicServiceClause :=
  publicServiceMapping.statement .duty "政府有关部门设立的公共就业服务机构"
    (decode := publicServiceMapping.decodeExact
      "为残疾人免费提供就业服务"
      "政府有关部门设立的公共就业服务机构，应当为残疾人免费提供就业服务")
    (wrongActors := ["一般培训机构"])

@[legal_model] def programClause : LegalModel (List TrainingRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ (ArticleId.ordinary 37) "2"
       "残疾人联合会举办的残疾人就业服务机构，应当组织开展免费的职业指导、职业介绍和职业培训，为残疾人就业和用人单位招用残疾人提供服务和帮助。"
     methods := [.literal]
     conclusion := "残联举办的残疾人就业服务机构应组织三项免费服务，面向就业和招用双方提供服务和帮助。"
     scopeNote := "三项免费要求分别检查。两方面的服务与帮助可以通过同一措施提供。" },
    [.program]⟩

@[legal_model] def programMapping : LegalModel.EnumerationMapping programClause :=
  programClause.mapSingleExplicit
    "残疾人联合会举办的残疾人就业服务机构，应当组织开展免费的职业指导、职业介绍和职业培训，为残疾人就业和用人单位招用残疾人提供服务和帮助" [.program]

@[norm_projection] def programProjection :
    LegalModel.EnumerationProjection programClause :=
  programMapping.statement .duty "残疾人联合会举办的残疾人就业服务机构"
    (decode := programMapping.decodeExact
      "组织开展免费的职业指导、职业介绍和职业培训，为残疾人就业和用人单位招用残疾人提供服务和帮助"
      "残疾人联合会举办的残疾人就业服务机构，应当组织开展免费的职业指导、职业介绍和职业培训，为残疾人就业和用人单位招用残疾人提供服务和帮助")
    (wrongActors := ["一般用人单位"])

@[legal_model] def workplaceClause : LegalModel (List TrainingRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ (ArticleId.ordinary 39) "1"
       "残疾职工所在单位应当对残疾职工进行岗位技术培训，提高其劳动技能和技术水平。"
     methods := [.literal]
     conclusion := "残疾职工所在单位应对其进行岗位技术培训，提高其劳动技能和技术水平。"
     scopeNote := "以提供培训为履行事项，分别核查培训指向，不从是否已见成效倒推是否接受培训。" },
    [.workplace]⟩

@[legal_model] def workplaceMapping : LegalModel.EnumerationMapping workplaceClause :=
  workplaceClause.mapSingleExplicit
    "残疾职工所在单位应当对残疾职工进行岗位技术培训，提高其劳动技能和技术水平" [.workplace]

@[norm_projection] def workplaceProjection :
    LegalModel.EnumerationProjection workplaceClause :=
  workplaceMapping.statement .duty "残疾职工所在单位"
    (decode := workplaceMapping.decodeExact
      "对残疾职工进行岗位技术培训，提高其劳动技能和技术水平"
      "残疾职工所在单位应当对残疾职工进行岗位技术培训，提高其劳动技能和技术水平")
    (wrongActors := ["无用工关系的职业介绍机构"])

example :
    [publicServiceClause.expected, programClause.expected, workplaceClause.expected].flatten =
     [.publicService, .program, .workplace] := rfl

/-! ## 第37条第1款 面向个人的免费就业服务 -/

@[legal_model] structure PublicCase where
  publicEmploymentAgency : FactStatus
  establishedByAuthority : FactStatus
  personWithDisability : FactStatus
  employmentServiceInScope : FactStatus
  provided : FactStatus
  free : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def publicGap : LegalModel (PublicCase → FactStatus) :=
  ⟨{ source := publicServiceClause.reading.source
     methods := [.literal]
     conclusion := "所核公共就业服务机构对残疾人有未提供就业服务或未免费的缺口。"
     scopeNote := "针对所核一项就业服务。免费承诺不能替代提供服务，减收费用仍与免费有别。"
     externalFacts := ["是否公共就业服务机构，是否由政府有关部门设立。",
       "受服务者是否残疾人，是否属于应提供的就业服务，是否已提供，是否免费。"] },
    fun c => ((c.publicEmploymentAgency.and c.establishedByAuthority).and
      (c.personWithDisability.and c.employmentServiceInScope)).and (c.provided.and c.free).not⟩

theorem public_gap_iff (c : PublicCase) :
    publicGap.expected c = .established ↔
      ((c.publicEmploymentAgency = .established ∧ c.establishedByAuthority = .established) ∧
       (c.personWithDisability = .established ∧ c.employmentServiceInScope = .established)) ∧
      (c.provided = .negated ∨ c.free = .negated) := by
  simp only [publicGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem public_gap_excluded (c : PublicCase) :
    publicGap.expected c = .negated ↔
      ((c.publicEmploymentAgency = .negated ∨ c.establishedByAuthority = .negated) ∨
       (c.personWithDisability = .negated ∨ c.employmentServiceInScope = .negated)) ∨
      (c.provided = .established ∧ c.free = .established) := by
  simp only [publicGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem public_fee_and_missing_service :
    let c : PublicCase :=
      ⟨.established, .established, .established, .established, .established, .negated⟩
    publicGap.expected c = .established ∧
    publicGap.expected { c with free := .undetermined } = .undetermined ∧
    publicGap.expected { c with provided := .negated, free := .established } = .established ∧
    publicGap.expected { c with establishedByAuthority := .negated } = .negated := by decide

/-! ## 第37条第2款 机构的三项免费工作和服务对象 -/

@[legal_model] structure Programs where
  guidance : FactStatus
  guidanceFree : FactStatus
  referral : FactStatus
  referralFree : FactStatus
  vocationalTraining : FactStatus
  trainingFree : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def programGap :
    LegalModel (FactStatus → FactStatus → Programs → FactStatus) :=
  ⟨{ source := programClause.reading.source
     methods := [.literal]
     conclusion := "残联举办的残疾人就业服务机构未依本款组织开展全部三项免费工作。"
     scopeNote := "按机构核对职业指导、职业介绍、职业培训，不要求同一人接受全部三项。"
     externalFacts := ["是否残疾人就业服务机构，是否由残疾人联合会举办。",
       "所核机构是否分别组织开展职业指导、职业介绍、职业培训，各项是否免费。"] },
    fun agency federation x => (agency.and federation).and
      (((x.guidance.and x.guidanceFree).and (x.referral.and x.referralFree)).and
        (x.vocationalTraining.and x.trainingFree)).not⟩

theorem program_gap_iff (a f : FactStatus) (x : Programs) :
    programGap.expected a f x = .established ↔
      (a = .established ∧ f = .established) ∧
      (((x.guidance = .negated ∨ x.guidanceFree = .negated) ∨
        (x.referral = .negated ∨ x.referralFree = .negated)) ∨
       (x.vocationalTraining = .negated ∨ x.trainingFree = .negated)) := by
  simp only [programGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem program_gap_excluded (a f : FactStatus) (x : Programs) :
    programGap.expected a f x = .negated ↔
      (a = .negated ∨ f = .negated) ∨
      (((x.guidance = .established ∧ x.guidanceFree = .established) ∧
        (x.referral = .established ∧ x.referralFree = .established)) ∧
       (x.vocationalTraining = .established ∧ x.trainingFree = .established)) := by
  simp only [programGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

@[legal_model] structure SupportFacts where
  workerService : FactStatus
  workerAssistance : FactStatus
  hiringService : FactStatus
  hiringAssistance : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def supportGap :
    LegalModel (FactStatus → FactStatus → SupportFacts → FactStatus) :=
  ⟨{ source := programClause.reading.source
     methods := [.literal]
     conclusion := "残联举办的残疾人就业服务机构在残疾人就业或用人单位招用残疾人的服务、帮助方面有缺口。"
     scopeNote := "只要一方面缺失就有对应缺口。服务与帮助无需分属不同行为，不推导录用结果。"
     externalFacts := ["是否残疾人就业服务机构，是否由残疾人联合会举办。",
       "对残疾人就业是否提供服务、帮助，对用人单位招用残疾人是否提供服务、帮助。"] },
    fun agency federation x => (agency.and federation).and
      ((x.workerService.and x.workerAssistance).and (x.hiringService.and x.hiringAssistance)).not⟩

theorem support_gap_iff (a f : FactStatus) (x : SupportFacts) :
    supportGap.expected a f x = .established ↔
      (a = .established ∧ f = .established) ∧
      ((x.workerService = .negated ∨ x.workerAssistance = .negated) ∨
       (x.hiringService = .negated ∨ x.hiringAssistance = .negated)) := by
  simp only [supportGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem support_gap_excluded (a f : FactStatus) (x : SupportFacts) :
    supportGap.expected a f x = .negated ↔
      (a = .negated ∨ f = .negated) ∨
      ((x.workerService = .established ∧ x.workerAssistance = .established) ∧
       (x.hiringService = .established ∧ x.hiringAssistance = .established)) := by
  simp only [supportGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem recruitment_support_checked_separately :
    let x : Programs :=
      ⟨.established, .established, .established, .established, .established, .established⟩
    let y : SupportFacts := ⟨.established, .established, .established, .negated⟩
    programGap.expected .established .established x = .negated ∧
    programGap.expected .established .established
      { x with trainingFree := .negated } = .established ∧
    programGap.expected .established .established
      { x with referralFree := .undetermined } = .undetermined ∧
    supportGap.expected .established .established y = .established ∧
    supportGap.expected .established .undetermined y = .undetermined ∧
    supportGap.expected .established .established
      { y with hiringAssistance := .established } = .negated := by decide

/-! ## 第39条 所在单位的岗位技术培训 -/

@[legal_model] def workplaceGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := workplaceClause.reading.source
     methods := [.literal]
     conclusion := "所核单位未对本单位残疾职工进行岗位技术培训。"
     scopeNote := "只核培训有无。其他机构举办课程是否也是所在单位对该职工的岗位技术培训，须查实际安排和内容。"
     externalFacts := ["所核人员是否残疾人，是否为受检单位职工。",
       "在应当开展培训的所核情形下，该单位是否对该职工进行了岗位技术培训。"] },
    fun disabled employedHere trained => (disabled.and employedHere).and trained.not⟩

theorem workplace_gap_iff (d h t : FactStatus) :
    workplaceGap.expected d h t = .established ↔
      (d = .established ∧ h = .established) ∧ t = .negated := by
  simp only [workplaceGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem workplace_gap_excluded (d h t : FactStatus) :
    workplaceGap.expected d h t = .negated ↔
      (d = .negated ∨ h = .negated) ∨ t = .established := by
  simp only [workplaceGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

@[legal_model] def trainingAims :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := workplaceClause.reading.source
     methods := [.literal]
     conclusion := "该岗位技术培训同时以提高残疾职工的劳动技能和技术水平为目标。"
     scopeNote := "核对培训指向。成效、考核分数和其他责任不由此推出。"
     externalFacts := ["是否为所在单位对残疾职工的岗位技术培训。",
       "培训内容是否指向提高劳动技能，是否指向提高技术水平。"] },
    fun training skills technical => training.and (skills.and technical)⟩

theorem training_aims_iff (t s h : FactStatus) :
    trainingAims.expected t s h = .established ↔
      t = .established ∧ s = .established ∧ h = .established := by
  simp only [trainingAims, FactStatus.and_eq_established_iff]

theorem training_aims_excluded (t s h : FactStatus) :
    trainingAims.expected t s h = .negated ↔
      t = .negated ∨ s = .negated ∨ h = .negated := by
  simp only [trainingAims, FactStatus.and_eq_negated_iff]

theorem training_scope_and_aims :
    workplaceGap.expected .established .negated .negated = .negated ∧
    workplaceGap.expected .established .established .established = .negated ∧
    trainingAims.expected .established .established .negated = .negated ∧
    trainingAims.expected .established .established .undetermined = .undetermined ∧
    trainingAims.expected .established .established .established = .established := by decide

theorem free_training_does_not_settle_workplace_duty :
    let services : Programs :=
      ⟨.established, .established, .established, .established, .established, .established⟩
    programGap.expected .established .established services = .negated ∧
    workplaceGap.expected .established .established .negated = .established ∧
    workplaceGap.expected .established .established .undetermined = .undetermined ∧
    workplaceGap.expected .established .established .established = .negated := by decide

theorem training_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_004", "2018-10-26", ArticleId.ordinary n, p⟩
    [publicServiceClause.reading, programClause.reading, workplaceClause.reading].map
      (·.source.provision) =
      [ref 37 "1", ref 37 "2", ref 39 "1"] := rfl

end CnLaw.Semantics.Social.DisabilityRehabSecurity.ServicesAndTraining
