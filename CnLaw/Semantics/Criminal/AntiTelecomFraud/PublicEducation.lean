import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第八条：反电信网络诈骗宣传教育与单位、个人防范义务

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第八条：

各级人民政府和有关部门应当加强反电信网络诈骗宣传，普及相关法律和知识，提高公众对各类电信网络诈骗方式的防骗意识和识骗能力。

教育行政、市场监管、民政等有关部门和村民委员会、居民委员会，应当结合电信网络诈骗受害群体的分布等特征，加强对老年人、青少年等群体的宣传教育，增强反电信网络诈骗宣传教育的针对性、精准性，开展反电信网络诈骗宣传教育进学校、进企业、进社区、进农村、进家庭等活动。

各单位应当加强内部防范电信网络诈骗工作，对工作人员开展防范电信网络诈骗教育；个人应当加强电信网络诈骗防范意识。单位、个人应当协助、配合有关部门依照本法规定开展反电信网络诈骗工作。

本模块按款与句核验第8条五组要件：政府宣传普及、特定主体精准宣传教育、单位内部防范与教育、个人防范意识、单位个人协助配合义务。
“反电信网络诈骗宣传”“相关法律和知识”“防骗意识和识骗能力”“受害群体的分布等特征”“针对性、精准性”“内部防范”“防范意识”“协助、配合”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.PublicEducation

open CnLaw CnLaw.Organization

/-! ## 一、第8条第一款：政府宣传普及 -/

@[legal_model] structure PublicEducationFacts where
  /-- 各级人民政府和有关部门。 -/
  governmentsAndDepartments : FactStatus
  /-- 加强反电信网络诈骗宣传。 -/
  strengthensAntiFraudPublicity : FactStatus
  /-- 普及相关法律和知识。 -/
  popularizesLawAndKnowledge : FactStatus
  /-- 提高公众对各类电信网络诈骗方式的防骗意识和识骗能力。 -/
  improvesPublicAwareness : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8PublicEducation :
    LegalModel (PublicEducationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 8 "1"
       "各级人民政府和有关部门应当加强反电信网络诈骗宣传，普及相关法律和知识，提高公众对各类电信网络诈骗方式的防骗意识和识骗能力。"
     methods := [.literal]
     conclusion := "各级人民政府和有关部门 ∧ 加强宣传 ∧ 普及相关法律和知识 ∧ 提高公众防骗识骗能力的，第8条第一款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第8条第一款政府宣传普及的四要件：“相关法律和知识”“防骗意识和识骗能力”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否各级人民政府和有关部门，是否加强反电信网络诈骗宣传，是否普及相关法律和知识，是否提高公众对各类电信网络诈骗方式的防骗意识和识骗能力。"] },
   fun f =>
     ((f.governmentsAndDepartments.and f.strengthensAntiFraudPublicity).and
        f.popularizesLawAndKnowledge).and f.improvesPublicAwareness⟩

theorem art8_public_education_iff (f : PublicEducationFacts) :
    art8PublicEducation.expected f = .established ↔
      (f.governmentsAndDepartments = .established ∧
        f.strengthensAntiFraudPublicity = .established ∧
        f.popularizesLawAndKnowledge = .established ∧
        f.improvesPublicAwareness = .established) := by
  unfold art8PublicEducation
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art8_public_education_negated_iff (f : PublicEducationFacts) :
    art8PublicEducation.expected f = .negated ↔
      (f.governmentsAndDepartments = .negated ∨
        f.strengthensAntiFraudPublicity = .negated ∨
        f.popularizesLawAndKnowledge = .negated ∨
        f.improvesPublicAwareness = .negated) := by
  unfold art8PublicEducation
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art8_public_education_edges :
    art8PublicEducation.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art8PublicEducation.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art8PublicEducation.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art8PublicEducation.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art8PublicEducation.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art8PublicEducation.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第8条第二款：特定主体精准宣传教育 -/

@[legal_model] structure TargetedEducationFacts where
  /-- 教育行政、市场监管、民政等有关部门和村民委员会、居民委员会。 -/
  isSpecifiedDepartmentOrCommittee : FactStatus
  /-- 结合电信网络诈骗受害群体的分布等特征。 -/
  basedOnVictimDistributionCharacteristics : FactStatus
  /-- 加强对老年人、青少年等群体的宣传教育。 -/
  strengthensEducationForElderlyAndYouth : FactStatus
  /-- 增强反电信网络诈骗宣传教育的针对性、精准性。 -/
  enhancesTargetedAndPrecisePublicity : FactStatus
  /-- 开展进学校、进企业、进社区、进农村、进家庭等活动。 -/
  conductsFiveEntryActivities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8TargetedEducation :
    LegalModel (TargetedEducationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 8 "2"
       "教育行政、市场监管、民政等有关部门和村民委员会、居民委员会，应当结合电信网络诈骗受害群体的分布等特征，加强对老年人、青少年等群体的宣传教育，增强反电信网络诈骗宣传教育的针对性、精准性，开展反电信网络诈骗宣传教育进学校、进企业、进社区、进农村、进家庭等活动。"
     methods := [.literal]
     conclusion := "属于教育行政、市场监管、民政等有关部门或者村委会、居委会 ∧ 结合受害群体分布等特征 ∧ 加强老年人、青少年宣传教育 ∧ 增强针对性、精准性 ∧ 开展进学校等五进活动的，第8条第二款要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第8条第二款精准宣传教育的五要件：“受害群体的分布等特征”“针对性、精准性”“进学校、进企业、进社区、进农村、进家庭等活动”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否教育行政、市场监管、民政等有关部门和村民委员会、居民委员会，是否结合受害群体分布等特征，是否加强老年人、青少年等群体宣传教育，是否增强针对性、精准性，是否开展进学校、进企业、进社区、进农村、进家庭等活动。"] },
   fun f =>
     ((((f.isSpecifiedDepartmentOrCommittee.and
         f.basedOnVictimDistributionCharacteristics).and
        f.strengthensEducationForElderlyAndYouth).and
       f.enhancesTargetedAndPrecisePublicity).and
      f.conductsFiveEntryActivities)⟩

theorem art8_targeted_education_iff (f : TargetedEducationFacts) :
    art8TargetedEducation.expected f = .established ↔
      (f.isSpecifiedDepartmentOrCommittee = .established ∧
        f.basedOnVictimDistributionCharacteristics = .established ∧
        f.strengthensEducationForElderlyAndYouth = .established ∧
        f.enhancesTargetedAndPrecisePublicity = .established ∧
        f.conductsFiveEntryActivities = .established) := by
  unfold art8TargetedEducation
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art8_targeted_education_negated_iff (f : TargetedEducationFacts) :
    art8TargetedEducation.expected f = .negated ↔
      (f.isSpecifiedDepartmentOrCommittee = .negated ∨
        f.basedOnVictimDistributionCharacteristics = .negated ∨
        f.strengthensEducationForElderlyAndYouth = .negated ∨
        f.enhancesTargetedAndPrecisePublicity = .negated ∨
        f.conductsFiveEntryActivities = .negated) := by
  unfold art8TargetedEducation
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art8_targeted_education_edges :
    art8TargetedEducation.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art8TargetedEducation.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art8TargetedEducation.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art8TargetedEducation.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art8TargetedEducation.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art8TargetedEducation.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art8TargetedEducation.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 三、第8条第三款第一句：单位内部防范与教育 -/

@[legal_model] structure InternalPreventionFacts where
  /-- 各单位。 -/
  isUnit : FactStatus
  /-- 加强内部防范电信网络诈骗工作。 -/
  strengthensInternalPrevention : FactStatus
  /-- 对工作人员开展防范电信网络诈骗教育。 -/
  educatesStaffOnAntiFraud : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8InternalPrevention :
    LegalModel (InternalPreventionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 8 "3"
       "各单位应当加强内部防范电信网络诈骗工作，对工作人员开展防范电信网络诈骗教育"
     methods := [.literal]
     conclusion := "各单位 ∧ 加强内部防范工作 ∧ 对工作人员开展防范教育的，第8条第三款第一句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第8条第三款第一句单位内部防范的三要件：“内部防范”“防范教育”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否各单位，是否加强内部防范电信网络诈骗工作，是否对工作人员开展防范电信网络诈骗教育。"] },
   fun f =>
     (f.isUnit.and f.strengthensInternalPrevention).and f.educatesStaffOnAntiFraud⟩

theorem art8_internal_prevention_iff (f : InternalPreventionFacts) :
    art8InternalPrevention.expected f = .established ↔
      (f.isUnit = .established ∧
        f.strengthensInternalPrevention = .established ∧
        f.educatesStaffOnAntiFraud = .established) := by
  unfold art8InternalPrevention
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art8_internal_prevention_negated_iff (f : InternalPreventionFacts) :
    art8InternalPrevention.expected f = .negated ↔
      (f.isUnit = .negated ∨
        f.strengthensInternalPrevention = .negated ∨
        f.educatesStaffOnAntiFraud = .negated) := by
  unfold art8InternalPrevention
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art8_internal_prevention_edges :
    art8InternalPrevention.expected ⟨.established, .established, .established⟩ = .established ∧
    art8InternalPrevention.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art8InternalPrevention.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art8InternalPrevention.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art8InternalPrevention.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 四、第8条第三款第二句：个人防范意识 -/

@[legal_model] structure IndividualAwarenessFacts where
  /-- 个人。 -/
  isIndividual : FactStatus
  /-- 加强电信网络诈骗防范意识。 -/
  strengthensFraudPreventionAwareness : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8IndividualAwareness :
    LegalModel (IndividualAwarenessFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 8 "3"
       "个人应当加强电信网络诈骗防范意识。"
     methods := [.literal]
     conclusion := "个人 ∧ 加强电信网络诈骗防范意识的，第8条第三款第二句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第8条第三款第二句个人防范意识的二要件：“防范意识”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否个人，是否加强电信网络诈骗防范意识。"] },
   fun f => f.isIndividual.and f.strengthensFraudPreventionAwareness⟩

theorem art8_individual_awareness_iff (f : IndividualAwarenessFacts) :
    art8IndividualAwareness.expected f = .established ↔
      (f.isIndividual = .established ∧
        f.strengthensFraudPreventionAwareness = .established) := by
  unfold art8IndividualAwareness
  simp only [FactStatus.and_eq_established_iff]

theorem art8_individual_awareness_negated_iff (f : IndividualAwarenessFacts) :
    art8IndividualAwareness.expected f = .negated ↔
      (f.isIndividual = .negated ∨
        f.strengthensFraudPreventionAwareness = .negated) := by
  unfold art8IndividualAwareness
  simp only [FactStatus.and_eq_negated_iff]

theorem art8_individual_awareness_edges :
    art8IndividualAwareness.expected ⟨.established, .established⟩ = .established ∧
    art8IndividualAwareness.expected ⟨.negated, .established⟩ = .negated ∧
    art8IndividualAwareness.expected ⟨.established, .negated⟩ = .negated ∧
    art8IndividualAwareness.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 五、第8条第三款第三句：单位、个人协助配合有关部门 -/

@[legal_model] structure AssistanceCooperationFacts where
  /-- 单位、个人。 -/
  isUnitOrIndividual : FactStatus
  /-- 协助、配合有关部门依照本法规定开展反电信网络诈骗工作。 -/
  assistsAndCooperatesWithDepartments : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8AssistanceCooperation :
    LegalModel (AssistanceCooperationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 8 "3"
       "单位、个人应当协助、配合有关部门依照本法规定开展反电信网络诈骗工作。"
     methods := [.literal]
     conclusion := "单位、个人 ∧ 协助、配合有关部门依照本法规定开展反电信网络诈骗工作的，第8条第三款第三句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第8条第三款第三句协助配合的二要件：“协助、配合”“依照本法规定”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否单位、个人，是否协助、配合有关部门依照本法规定开展反电信网络诈骗工作。"] },
   fun f => f.isUnitOrIndividual.and f.assistsAndCooperatesWithDepartments⟩

theorem art8_assistance_cooperation_iff (f : AssistanceCooperationFacts) :
    art8AssistanceCooperation.expected f = .established ↔
      (f.isUnitOrIndividual = .established ∧
        f.assistsAndCooperatesWithDepartments = .established) := by
  unfold art8AssistanceCooperation
  simp only [FactStatus.and_eq_established_iff]

theorem art8_assistance_cooperation_negated_iff (f : AssistanceCooperationFacts) :
    art8AssistanceCooperation.expected f = .negated ↔
      (f.isUnitOrIndividual = .negated ∨
        f.assistsAndCooperatesWithDepartments = .negated) := by
  unfold art8AssistanceCooperation
  simp only [FactStatus.and_eq_negated_iff]

theorem art8_assistance_cooperation_edges :
    art8AssistanceCooperation.expected ⟨.established, .established⟩ = .established ∧
    art8AssistanceCooperation.expected ⟨.negated, .established⟩ = .negated ∧
    art8AssistanceCooperation.expected ⟨.established, .negated⟩ = .negated ∧
    art8AssistanceCooperation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art8PublicEducation.reading.source.provision.article.base,
        art8PublicEducation.reading.source.provision.paragraph),
      (art8TargetedEducation.reading.source.provision.article.base,
        art8TargetedEducation.reading.source.provision.paragraph),
      (art8InternalPrevention.reading.source.provision.article.base,
        art8InternalPrevention.reading.source.provision.paragraph),
      (art8IndividualAwareness.reading.source.provision.article.base,
        art8IndividualAwareness.reading.source.provision.paragraph),
      (art8AssistanceCooperation.reading.source.provision.article.base,
        art8AssistanceCooperation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(8, "1"), (8, "2"), (8, "3"), (8, "3"), (8, "3")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.PublicEducation
