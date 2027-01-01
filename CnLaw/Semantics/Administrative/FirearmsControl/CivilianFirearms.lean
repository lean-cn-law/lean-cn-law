import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国枪支管理法》第十六条、第十七条、第十八条、第二十一条、第二十二条、第二十四条：民用枪支制造、配售与使用管理

现行《中华人民共和国枪支管理法》（`cn_04_030`，2015-04-24 修正并施行）本批次覆盖：
- 第十六条：国家限额管理民用枪支制造配售数量；制造年度限额和配售年度限额的提出、确定、序号编制与下达（三款）；
- 第十七条：制造企业不得超限额制造、全部交由指定配售企业、不得自行销售；配售企业应在限额内配售指定企业制造的民用枪支；
- 第十八条：制造企业严格按国家技术标准制造、不得改变性能结构、铸印厂名枪种代码和统一序号、不得制造无号重号假号枪支；必须封闭式管理并采取安全措施防止丢失（两款）；
- 第二十一条：民用枪支研制和定型由国务院有关业务主管部门会同国务院公安部门组织实施；
- 第二十二条：禁止制造、销售仿真枪；
- 第二十四条：使用枪支人员掌握性能、遵守规定、保证合法安全使用；使用公务用枪人员必须专门培训。

本模块不认定立法缺陷；限额、技术标准、序号、封闭式管理及培训等具体认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.FirearmsControl.CivilianFirearms

open CnLaw CnLaw.Organization

@[legal_model] structure Art16Paragraph1Facts where
  implementsQuotaManagementForCivilianFirearmManufacture : FactStatus
  implementsQuotaManagementForCivilianFirearmDistribution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16Paragraph1 :
    LegalModel (Art16Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 16 "1"
       "国家对制造、配售民用枪支的数量，实行限额管理。"
     methods := [.literal]
     conclusion := "对制造数量实行限额管理 ∧ 对配售数量实行限额管理 两项均成立 → 第16条第1款要求成立。"
     scopeNote := "只核第16条第1款民用枪支制造配售限额管理：具体限额及管理方式由外部事实或有权解释核定。"
     externalFacts := ["国家是否对制造民用枪支数量实行限额管理", "国家是否对配售民用枪支数量实行限额管理"] },
   fun f =>
     f.implementsQuotaManagementForCivilianFirearmManufacture.and
       f.implementsQuotaManagementForCivilianFirearmDistribution⟩

theorem art16_paragraph1_iff (f : Art16Paragraph1Facts) :
    art16Paragraph1.expected f = .established ↔
      (f.implementsQuotaManagementForCivilianFirearmManufacture = .established ∧
        f.implementsQuotaManagementForCivilianFirearmDistribution = .established) := by
  unfold art16Paragraph1
  simp only [FactStatus.and_eq_established_iff]

theorem art16_paragraph1_negated_iff (f : Art16Paragraph1Facts) :
    art16Paragraph1.expected f = .negated ↔
      (f.implementsQuotaManagementForCivilianFirearmManufacture = .negated ∨
        f.implementsQuotaManagementForCivilianFirearmDistribution = .negated) := by
  unfold art16Paragraph1
  simp only [FactStatus.and_eq_negated_iff]

theorem art16_paragraph1_edges :
    art16Paragraph1.expected ⟨.established, .established⟩ = .established ∧
    art16Paragraph1.expected ⟨.negated, .established⟩ = .negated ∧
    art16Paragraph1.expected ⟨.established, .negated⟩ = .negated ∧
    art16Paragraph1.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art16Paragraph2Facts where
  annualManufactureQuotaProposedByRelevantDepartmentsAndProvincialPublicSecurityOrgans : FactStatus
  determinedByStateCouncilPublicSecurityDepartment : FactStatus
  unifiedCivilianFirearmSerialNumbersCompiled : FactStatus
  quotaIssuedToManufacturers : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16Paragraph2 :
    LegalModel (Art16Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 16 "2"
       "制造民用枪支的年度限额，由国务院林业、体育等有关主管部门、省级人民政府公安机关提出，由国务院公安部门确定并统一编制民用枪支序号，下达到民用枪支制造企业。"
     methods := [.literal]
     conclusion := "第16条第2款四项要求全部成立的，第2款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第16条第2款制造年度限额提出、确定、序号编制和下达：具体主体与程序由外部事实或有权解释核定。"
     externalFacts := ["是否由国务院林业、体育等有关主管部门和省级人民政府公安机关提出", "是否由国务院公安部门确定", "是否统一编制民用枪支序号", "是否下达到民用枪支制造企业"] },
   fun f =>
     (f.annualManufactureQuotaProposedByRelevantDepartmentsAndProvincialPublicSecurityOrgans.and
        f.determinedByStateCouncilPublicSecurityDepartment).and
        (f.unifiedCivilianFirearmSerialNumbersCompiled.and
          f.quotaIssuedToManufacturers)⟩

theorem art16_paragraph2_iff (f : Art16Paragraph2Facts) :
    art16Paragraph2.expected f = .established ↔
      (f.annualManufactureQuotaProposedByRelevantDepartmentsAndProvincialPublicSecurityOrgans = .established ∧
        f.determinedByStateCouncilPublicSecurityDepartment = .established ∧
        f.unifiedCivilianFirearmSerialNumbersCompiled = .established ∧
        f.quotaIssuedToManufacturers = .established) := by
  unfold art16Paragraph2
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art16_paragraph2_negated_iff (f : Art16Paragraph2Facts) :
    art16Paragraph2.expected f = .negated ↔
      (f.annualManufactureQuotaProposedByRelevantDepartmentsAndProvincialPublicSecurityOrgans = .negated ∨
        f.determinedByStateCouncilPublicSecurityDepartment = .negated ∨
        f.unifiedCivilianFirearmSerialNumbersCompiled = .negated ∨
        f.quotaIssuedToManufacturers = .negated) := by
  unfold art16Paragraph2
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art16_paragraph2_edges :
    art16Paragraph2.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art16Paragraph2.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art16Paragraph2.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art16Paragraph2.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art16Paragraph2.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art16Paragraph2.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art16Paragraph3Facts where
  annualDistributionQuotaProposedByRelevantDepartmentsAndProvincialPublicSecurityOrgans : FactStatus
  determinedByStateCouncilPublicSecurityDepartment : FactStatus
  quotaIssuedToDistributors : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16Paragraph3 :
    LegalModel (Art16Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 16 "3"
       "配售民用枪支的年度限额，由国务院林业、体育等有关主管部门、省级人民政府公安机关提出，由国务院公安部门确定并下达到民用枪支配售企业。"
     methods := [.literal]
     conclusion := "第16条第3款三项要求全部成立的，第3款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第16条第3款配售年度限额提出、确定和下达：具体主体与程序由外部事实或有权解释核定。"
     externalFacts := ["是否由国务院林业、体育等有关主管部门和省级人民政府公安机关提出", "是否由国务院公安部门确定", "是否下达到民用枪支配售企业"] },
   fun f =>
     (f.annualDistributionQuotaProposedByRelevantDepartmentsAndProvincialPublicSecurityOrgans.and
        f.determinedByStateCouncilPublicSecurityDepartment).and
        f.quotaIssuedToDistributors⟩

theorem art16_paragraph3_iff (f : Art16Paragraph3Facts) :
    art16Paragraph3.expected f = .established ↔
      (f.annualDistributionQuotaProposedByRelevantDepartmentsAndProvincialPublicSecurityOrgans = .established ∧
        f.determinedByStateCouncilPublicSecurityDepartment = .established ∧
        f.quotaIssuedToDistributors = .established) := by
  unfold art16Paragraph3
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art16_paragraph3_negated_iff (f : Art16Paragraph3Facts) :
    art16Paragraph3.expected f = .negated ↔
      (f.annualDistributionQuotaProposedByRelevantDepartmentsAndProvincialPublicSecurityOrgans = .negated ∨
        f.determinedByStateCouncilPublicSecurityDepartment = .negated ∨
        f.quotaIssuedToDistributors = .negated) := by
  unfold art16Paragraph3
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art16_paragraph3_edges :
    art16Paragraph3.expected ⟨.established, .established, .established⟩ = .established ∧
    art16Paragraph3.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art16Paragraph3.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art16Paragraph3.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art16Paragraph3.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art17Facts where
  manufacturersDoNotExceedQuota : FactStatus
  allManufacturedCivilianFirearmsHandedToDesignatedDistributors : FactStatus
  manufacturersDoNotSellDirectly : FactStatus
  distributorsDistributeFirearmsMadeByDesignatedEnterprisesWithinQuota : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17 :
    LegalModel (Art17Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 17 "1"
       "制造民用枪支的企业不得超过限额制造民用枪支，所制造的民用枪支必须全部交由指定的民用枪支配售企业配售，不得自行销售。配售民用枪支的企业应当在配售限额内，配售指定的企业制造的民用枪支。"
     methods := [.literal]
     conclusion := "第17条四项要求全部成立的，第17条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第17条制造与配售限额约束：不得超过限额制造、全部交由指定配售企业、不得自行销售及在限额内配售指定企业枪支，具体认定由外部事实或有权解释核定。"
     externalFacts := ["制造企业是否不超过限额制造民用枪支", "所制造民用枪支是否全部交由指定配售企业配售", "制造企业是否不得自行销售", "配售企业是否在配售限额内配售指定企业制造的民用枪支"] },
   fun f =>
     ((f.manufacturersDoNotExceedQuota.and
        f.allManufacturedCivilianFirearmsHandedToDesignatedDistributors).and
        f.manufacturersDoNotSellDirectly).and
        f.distributorsDistributeFirearmsMadeByDesignatedEnterprisesWithinQuota⟩

theorem art17_iff (f : Art17Facts) :
    art17.expected f = .established ↔
      (f.manufacturersDoNotExceedQuota = .established ∧
        f.allManufacturedCivilianFirearmsHandedToDesignatedDistributors = .established ∧
        f.manufacturersDoNotSellDirectly = .established ∧
        f.distributorsDistributeFirearmsMadeByDesignatedEnterprisesWithinQuota = .established) := by
  unfold art17
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art17_negated_iff (f : Art17Facts) :
    art17.expected f = .negated ↔
      (f.manufacturersDoNotExceedQuota = .negated ∨
        f.allManufacturedCivilianFirearmsHandedToDesignatedDistributors = .negated ∨
        f.manufacturersDoNotSellDirectly = .negated ∨
        f.distributorsDistributeFirearmsMadeByDesignatedEnterprisesWithinQuota = .negated) := by
  unfold art17
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art17_edges :
    art17.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art17.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art17.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art17.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art17.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art17.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art18Paragraph1Facts where
  strictlyManufacturesAccordingToNationalTechnicalStandards : FactStatus
  doesNotAlterPerformanceAndStructure : FactStatus
  castsFactoryNameGunTypeCodeAndUnifiedSerialNumberAtDesignatedParts : FactStatus
  doesNotManufactureUnnumberedDuplicatedOrFakeNumberedFirearms : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18Paragraph1 :
    LegalModel (Art18Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 18 "1"
       "制造民用枪支的企业，必须严格按照国家规定的技术标准制造民用枪支，不得改变民用枪支的性能和结构；必须在民用枪支指定部位铸印制造厂的厂名、枪种代码和国务院公安部门统一编制的枪支序号，不得制造无号、重号、假号的民用枪支。"
     methods := [.literal]
     conclusion := "第18条第1款四项要求全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第18条第1款制造技术标准、性能结构、铸印标识与禁止无号重号假号：具体技术标准、厂名枪种代码及统一序号由外部事实或有权解释核定。"
     externalFacts := ["是否严格按照国家规定的技术标准制造", "是否不改变民用枪支性能和结构", "是否在指定部位铸印厂名、枪种代码和统一编制的枪支序号", "是否不制造无号、重号、假号民用枪支"] },
   fun f =>
     (f.strictlyManufacturesAccordingToNationalTechnicalStandards.and
        f.doesNotAlterPerformanceAndStructure).and
        (f.castsFactoryNameGunTypeCodeAndUnifiedSerialNumberAtDesignatedParts.and
          f.doesNotManufactureUnnumberedDuplicatedOrFakeNumberedFirearms)⟩

theorem art18_paragraph1_iff (f : Art18Paragraph1Facts) :
    art18Paragraph1.expected f = .established ↔
      (f.strictlyManufacturesAccordingToNationalTechnicalStandards = .established ∧
        f.doesNotAlterPerformanceAndStructure = .established ∧
        f.castsFactoryNameGunTypeCodeAndUnifiedSerialNumberAtDesignatedParts = .established ∧
        f.doesNotManufactureUnnumberedDuplicatedOrFakeNumberedFirearms = .established) := by
  unfold art18Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art18_paragraph1_negated_iff (f : Art18Paragraph1Facts) :
    art18Paragraph1.expected f = .negated ↔
      (f.strictlyManufacturesAccordingToNationalTechnicalStandards = .negated ∨
        f.doesNotAlterPerformanceAndStructure = .negated ∨
        f.castsFactoryNameGunTypeCodeAndUnifiedSerialNumberAtDesignatedParts = .negated ∨
        f.doesNotManufactureUnnumberedDuplicatedOrFakeNumberedFirearms = .negated) := by
  unfold art18Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art18_paragraph1_edges :
    art18Paragraph1.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art18Paragraph1.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art18Paragraph1.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art18Paragraph1.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art18Paragraph1.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art18Paragraph1.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art18Paragraph2Facts where
  implementsClosedManagement : FactStatus
  takesNecessarySecurityMeasures : FactStatus
  preventsLossOfFirearmsAndParts : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18Paragraph2 :
    LegalModel (Art18Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 18 "2"
       "制造民用枪支的企业必须实行封闭式管理，采取必要的安全保卫措施，防止民用枪支以及民用枪支零部件丢失。"
     methods := [.literal]
     conclusion := "第18条第2款三项要求全部成立的，第2款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第18条第2款封闭式管理、安全保卫措施及防丢失：具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否实行封闭式管理", "是否采取必要的安全保卫措施", "是否防止民用枪支及零部件丢失"] },
   fun f =>
     (f.implementsClosedManagement.and
        f.takesNecessarySecurityMeasures).and
        f.preventsLossOfFirearmsAndParts⟩

theorem art18_paragraph2_iff (f : Art18Paragraph2Facts) :
    art18Paragraph2.expected f = .established ↔
      (f.implementsClosedManagement = .established ∧
        f.takesNecessarySecurityMeasures = .established ∧
        f.preventsLossOfFirearmsAndParts = .established) := by
  unfold art18Paragraph2
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art18_paragraph2_negated_iff (f : Art18Paragraph2Facts) :
    art18Paragraph2.expected f = .negated ↔
      (f.implementsClosedManagement = .negated ∨
        f.takesNecessarySecurityMeasures = .negated ∨
        f.preventsLossOfFirearmsAndParts = .negated) := by
  unfold art18Paragraph2
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art18_paragraph2_edges :
    art18Paragraph2.expected ⟨.established, .established, .established⟩ = .established ∧
    art18Paragraph2.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art18Paragraph2.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art18Paragraph2.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art18Paragraph2.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art21Facts where
  stateCouncilRelevantBusinessDepartmentOrganizesWithPublicSecurityDepartment : FactStatus
  organizesResearchDevelopmentAndTypeApprovalOfCivilianFirearms : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21 :
    LegalModel (Art21Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 21 "1"
       "民用枪支的研制和定型，由国务院有关业务主管部门会同国务院公安部门组织实施。"
     methods := [.literal]
     conclusion := "国务院有关业务主管部门会同公安部门组织 ∧ 实施民用枪支研制和定型 → 第21条要求成立。"
     scopeNote := "只核第21条民用枪支研制定型组织实施：具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否由国务院有关业务主管部门会同国务院公安部门组织", "是否实施民用枪支研制和定型"] },
   fun f =>
     f.stateCouncilRelevantBusinessDepartmentOrganizesWithPublicSecurityDepartment.and
       f.organizesResearchDevelopmentAndTypeApprovalOfCivilianFirearms⟩

theorem art21_iff (f : Art21Facts) :
    art21.expected f = .established ↔
      (f.stateCouncilRelevantBusinessDepartmentOrganizesWithPublicSecurityDepartment = .established ∧
        f.organizesResearchDevelopmentAndTypeApprovalOfCivilianFirearms = .established) := by
  unfold art21
  simp only [FactStatus.and_eq_established_iff]

theorem art21_negated_iff (f : Art21Facts) :
    art21.expected f = .negated ↔
      (f.stateCouncilRelevantBusinessDepartmentOrganizesWithPublicSecurityDepartment = .negated ∨
        f.organizesResearchDevelopmentAndTypeApprovalOfCivilianFirearms = .negated) := by
  unfold art21
  simp only [FactStatus.and_eq_negated_iff]

theorem art21_edges :
    art21.expected ⟨.established, .established⟩ = .established ∧
    art21.expected ⟨.negated, .established⟩ = .negated ∧
    art21.expected ⟨.established, .negated⟩ = .negated ∧
    art21.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art22Facts where
  prohibitsManufacturingImitationFirearms : FactStatus
  prohibitsSellingImitationFirearms : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22 :
    LegalModel (Art22Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 22 "1"
       "禁止制造、销售仿真枪。"
     methods := [.literal]
     conclusion := "禁止制造仿真枪 ∧ 禁止销售仿真枪 两项均成立 → 第22条要求成立。"
     scopeNote := "只核第22条禁止制造、销售仿真枪：仿真枪认定由外部事实或有权解释核定。"
     externalFacts := ["是否禁止制造仿真枪", "是否禁止销售仿真枪"] },
   fun f =>
     f.prohibitsManufacturingImitationFirearms.and
       f.prohibitsSellingImitationFirearms⟩

theorem art22_iff (f : Art22Facts) :
    art22.expected f = .established ↔
      (f.prohibitsManufacturingImitationFirearms = .established ∧
        f.prohibitsSellingImitationFirearms = .established) := by
  unfold art22
  simp only [FactStatus.and_eq_established_iff]

theorem art22_negated_iff (f : Art22Facts) :
    art22.expected f = .negated ↔
      (f.prohibitsManufacturingImitationFirearms = .negated ∨
        f.prohibitsSellingImitationFirearms = .negated) := by
  unfold art22
  simp only [FactStatus.and_eq_negated_iff]

theorem art22_edges :
    art22.expected ⟨.established, .established⟩ = .established ∧
    art22.expected ⟨.negated, .established⟩ = .negated ∧
    art22.expected ⟨.established, .negated⟩ = .negated ∧
    art22.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art24Facts where
  firearmUserMastersFirearmPerformance : FactStatus
  compliesWithFirearmUseRegulations : FactStatus
  ensuresLawfulAndSafeUseOfFirearms : FactStatus
  officialFirearmUsersMustUndergoSpecializedTraining : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24 :
    LegalModel (Art24Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 24 "1"
       "使用枪支的人员，必须掌握枪支的性能，遵守使用枪支的有关规定，保证枪支的合法、安全使用。使用公务用枪的人员，必须经过专门培训。"
     methods := [.literal]
     conclusion := "第24条四项要求全部成立的，第24条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第24条使用枪支人员要求：掌握性能、遵守规定、合法安全使用及公务用枪人员专门培训，具体认定由外部事实或有权解释核定。"
     externalFacts := ["使用枪支人员是否掌握枪支性能", "是否遵守使用枪支有关规定", "是否保证合法、安全使用", "使用公务用枪人员是否经过专门培训"] },
   fun f =>
     (f.firearmUserMastersFirearmPerformance.and
        f.compliesWithFirearmUseRegulations).and
        (f.ensuresLawfulAndSafeUseOfFirearms.and
          f.officialFirearmUsersMustUndergoSpecializedTraining)⟩

theorem art24_iff (f : Art24Facts) :
    art24.expected f = .established ↔
      (f.firearmUserMastersFirearmPerformance = .established ∧
        f.compliesWithFirearmUseRegulations = .established ∧
        f.ensuresLawfulAndSafeUseOfFirearms = .established ∧
        f.officialFirearmUsersMustUndergoSpecializedTraining = .established) := by
  unfold art24
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art24_negated_iff (f : Art24Facts) :
    art24.expected f = .negated ↔
      (f.firearmUserMastersFirearmPerformance = .negated ∨
        f.compliesWithFirearmUseRegulations = .negated ∨
        f.ensuresLawfulAndSafeUseOfFirearms = .negated ∨
        f.officialFirearmUsersMustUndergoSpecializedTraining = .negated) := by
  unfold art24
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art24_edges :
    art24.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art24.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art24.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art24.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art24.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art24.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art16Paragraph1.reading.source.provision.article.base, art16Paragraph1.reading.source.provision.paragraph),
     (art16Paragraph2.reading.source.provision.article.base, art16Paragraph2.reading.source.provision.paragraph),
     (art16Paragraph3.reading.source.provision.article.base, art16Paragraph3.reading.source.provision.paragraph),
     (art17.reading.source.provision.article.base, art17.reading.source.provision.paragraph),
     (art18Paragraph1.reading.source.provision.article.base, art18Paragraph1.reading.source.provision.paragraph),
     (art18Paragraph2.reading.source.provision.article.base, art18Paragraph2.reading.source.provision.paragraph),
     (art21.reading.source.provision.article.base, art21.reading.source.provision.paragraph),
     (art22.reading.source.provision.article.base, art22.reading.source.provision.paragraph),
     (art24.reading.source.provision.article.base, art24.reading.source.provision.paragraph)] =
      [(16, "1"), (16, "2"), (16, "3"), (17, "1"), (18, "1"), (18, "2"), (21, "1"), (22, "1"), (24, "1")] := rfl

end CnLaw.Semantics.Administrative.FirearmsControl.CivilianFirearms
