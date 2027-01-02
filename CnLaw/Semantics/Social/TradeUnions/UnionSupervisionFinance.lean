import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.Social.TradeUnionLaw

/-!
# CnLaw.Semantics.TradeUnionSupervisionFinance — 《工会法》第 20、24、25、43、45、47 条

依据语料 `corpus/trade_union_law.md`（2021 修正）：

- 第二十条：违反职工代表大会制度和其他民主管理制度时工会要求纠正权；法律、法规规定
  应当提交职工大会或职工代表大会审议、通过、决定的事项，单位应当依法办理。
- 第二十四条：对新建、扩建企业和技术改造工程中的劳动条件与安全卫生设施，工会监督
  「同时设计、同时施工、同时投产使用」；对工会意见，企业或主管部门应当认真处理并
  **书面**通知工会。
- 第二十五条：违章指挥、强令冒险作业或明显重大事故隐患与职业危害，工会有建议权，
  企业应当及时研究答复；危及职工生命安全时，工会可建议组织撤离，企业**必须**及时
  作出处理决定。
- 第四十三条：五项经费来源；第二项在税前列支；经费主要用于为职工服务和工会活动。
- 第四十五条：经费独立原则、预算、决算、经费审查监督制度、经费审查委员会四要件。
- 第四十七条：财产、经费与国家拨给使用的不动产，禁止侵占、挪用、任意调拨。

建模边界：不核定「正当理由」「明显重大」「危及生命安全」等外部事实，不计算经费金额
（金额口径见 `TradeUnionFunds` 与工会法司法解释第四条第二款）。
-/

namespace CnLaw.Semantics.TradeUnionSupervisionFinance

/-! ## 一、第二十条：民主管理纠正权 -/

/-- 第二十条第一款的适用前提与效果。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure DemocraticFacts where
  /-- 单位是否违反职工代表大会制度或其他民主管理制度。 -/
  violatesDemocraticSystem : Bool
  /-- 工会是否已要求纠正。 -/
  unionDemandedCorrection : Bool
  deriving DecidableEq, Repr

/-- 工会要求纠正的权利以存在违反为前提；未违反时该权利无适用对象。 -/
@[legal_model]
def correctionRightApplies (f : DemocraticFacts) : Prop := f.violatesDemocraticSystem = true

theorem no_violation_no_correction_right :
    ¬ correctionRightApplies ⟨false, true⟩ := by
  simp [correctionRightApplies]

/-- 第二十条第二款：法律、法规规定应当提交职工大会或职工代表大会审议、通过、决定的事项，
    单位应当依法办理——即该义务以"法律、法规有规定"为前提，不是单位自选。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure StatutoryReviewItem where
  /-- 法律、法规是否规定该事项须经职工大会或职工代表大会。 -/
  requiredByStatute : Bool
  /-- 单位是否已依法办理。 -/
  handled : Bool
  deriving DecidableEq, Repr

@[legal_model]
def statutoryReviewCompliant (i : StatutoryReviewItem) : Prop :=
  i.requiredByStatute = true → i.handled = true

theorem compliant_when_handled : statutoryReviewCompliant ⟨true, true⟩ := by
  simp [statutoryReviewCompliant]

theorem non_compliant_when_skipped : ¬ statutoryReviewCompliant ⟨true, false⟩ := by
  simp [statutoryReviewCompliant]

/-- 法律、法规未规定须经职代会的事项，第二十条第二款不施加办理义务。 -/
theorem no_statute_no_duty : statutoryReviewCompliant ⟨false, false⟩ := by
  simp [statutoryReviewCompliant]

/-! ## 二、第二十四条：三同时监督 -/

/-- 第二十四条的三个环节。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure ThreeSimultaneous where
  design : Bool
  construction : Bool
  commissioning : Bool
  deriving DecidableEq, Repr

/-- "同时设计、同时施工、同时投产使用"要求三个环节都为真。 -/
@[legal_model]
def threeSimultaneousMet (t : ThreeSimultaneous) : Prop :=
  t.design = true ∧ t.construction = true ∧ t.commissioning = true

/-- 缺任一环节即不满足第二十四条。 -/
theorem missing_link_fails (t : ThreeSimultaneous)
    (h : t.design = false ∨ t.construction = false ∨ t.commissioning = false) :
    ¬ threeSimultaneousMet t := by
  rcases t with ⟨d, c, m⟩
  simp only [threeSimultaneousMet] at h ⊢
  rcases h with h | h | h <;> simp [h]

/-- 三个环节全部到位才满足。 -/
theorem all_links_meet : threeSimultaneousMet ⟨true, true, true⟩ := by
  simp [threeSimultaneousMet]

/-- 第二十四条对工会意见的回应要求：认真处理并**书面**通知工会。 -/
@[legal_model]
def art24RequiresWrittenNotice : Bool := true

/-! ## 三、第二十五条：三类情形与两档回应义务 -/

/-- 第二十五条列举的三类情形。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Art25Situation where
  /-- 违章指挥、强令工人冒险作业。 -/
  | illegalCommand
  /-- 生产过程中的明显重大事故隐患和职业危害。 -/
  | majorHazard
  /-- 危及职工生命安全的情况。 -/
  | imminentDanger
  deriving DecidableEq, Repr

/-- 用人单位在第二十五条下的回应义务。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive EmployerDuty where
  /-- 第一款：应当及时研究答复。 -/
  | researchAndReply
  /-- 第二款：必须及时作出处理决定。 -/
  | decideAndAct
  deriving DecidableEq, Repr

@[legal_model]
def employerDuty : Art25Situation → EmployerDuty
  | .illegalCommand => .researchAndReply
  | .majorHazard => .researchAndReply
  | .imminentDanger => .decideAndAct

/-- 第二十五条只要求第一款的"研究答复"，未要求书面通知；书面通知义务见于第二十四条。 -/
@[legal_model]
def art25Para1RequiresWrittenNotice : Bool := false

/-- 书面通知义务只见于第二十四条。 -/
theorem written_notice_only_in_art24 :
    art24RequiresWrittenNotice = true ∧ art25Para1RequiresWrittenNotice = false :=
  ⟨rfl, rfl⟩

/-- 两类回应义务的强度。 -/
@[legal_model]
def dutyStrength : EmployerDuty → Nat
  | .researchAndReply => 1
  | .decideAndAct => 2

/-- 危及生命安全时用人单位承担更强的义务（"必须及时作出处理决定"）。 -/
theorem imminent_danger_imposes_stronger_duty :
    dutyStrength (employerDuty .majorHazard) < dutyStrength (employerDuty .imminentDanger) := by
  decide

/-- 违章指挥与重大隐患适用同一档回应义务。 -/
theorem same_duty_for_first_two :
    employerDuty .illegalCommand = employerDuty .majorHazard := rfl

/-! ## 四、第四十三条：经费来源穷尽与使用限制 -/

/-- 第四十三条第一款列举的五项经费来源。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive FundingSource where
  /-- 第（一）项：会员缴纳的会费。 -/
  | memberDues
  /-- 第（二）项：用人单位按全部职工工资总额百分之二拨缴的经费。 -/
  | employerTwoPercent
  /-- 第（三）项：工会所属企业、事业单位上缴的收入。 -/
  | subordinateEntityIncome
  /-- 第（四）项：人民政府的补助。 -/
  | governmentSubsidy
  /-- 第（五）项：其他收入。 -/
  | otherIncome
  deriving DecidableEq, Repr

/-- 五项来源构成穷尽列举：不存在第六类来源。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem funding_sources_exhaustive (s : FundingSource) :
    s = .memberDues ∨ s = .employerTwoPercent ∨ s = .subordinateEntityIncome ∨
      s = .governmentSubsidy ∨ s = .otherIncome := by
  cases s <;> simp

/-- 第四十三条第二款：第二项的拨缴经费在税前列支。 -/
@[legal_model]
def preTaxDeductible : FundingSource → Bool
  | .memberDues => false
  | .employerTwoPercent => true
  | .subordinateEntityIncome => false
  | .governmentSubsidy => false
  | .otherIncome => false

/-- 税前列支只适用于用人单位按百分之二拨缴的经费。 -/
theorem pre_tax_only_for_employer_contribution :
    preTaxDeductible .employerTwoPercent = true ∧
      preTaxDeductible .memberDues = false := by
  decide

/-- 对五项经费来源逐项刻画：税前列支当且仅为第二项拨缴经费。
    本接口只接收已核定属于企业、事业单位或社会组织的场景；不裁断其他税法依据。 -/
theorem preTaxDeductible_iff (s : FundingSource) :
    preTaxDeductible s = true ↔ s = .employerTwoPercent := by
  cases s <;> decide

/-! ## 五、第四十五条：经费管理的四要件 -/

/-- 第四十五条要求的四项制度要件。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure FundGovernance where
  /-- 是否按经费独立原则管理。 -/
  independent : Bool
  /-- 是否建立预算制度。 -/
  budget : Bool
  /-- 是否建立决算制度。 -/
  finalAccounts : Bool
  /-- 是否建立经费审查监督制度并设经费审查委员会。 -/
  auditCommittee : Bool
  deriving DecidableEq, Repr

@[legal_model]
def fundGovernanceLawful (g : FundGovernance) : Prop :=
  g.independent = true ∧ g.budget = true ∧ g.finalAccounts = true ∧ g.auditCommittee = true

/-- 四要件齐备才符合第四十五条。 -/
theorem full_governance_lawful :
    fundGovernanceLawful ⟨true, true, true, true⟩ := by
  simp [fundGovernanceLawful]

/-- 缺任一要件即不符合。 -/
theorem missing_any_requirement_unlawful (g : FundGovernance)
    (h : g.independent = false ∨ g.budget = false ∨ g.finalAccounts = false ∨
      g.auditCommittee = false) :
    ¬ fundGovernanceLawful g := by
  rcases g with ⟨i, b, f, a⟩
  simp only [fundGovernanceLawful] at h ⊢
  rcases h with h | h | h | h <;> simp [h]

/-! ## 六、第四十七条：三项禁止 -/

/-- 第四十七条禁止的三类行为。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive PropertyInterference where
  /-- 侵占。 -/
  | misappropriation
  /-- 挪用。 -/
  | diversion
  /-- 任意调拨。 -/
  | arbitraryReallocation
  deriving DecidableEq, Repr

/-- 三类禁止行为构成穷尽列举，并覆盖"财产、经费、国家拨给使用的不动产"三种标的。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem interference_types_exhaustive (p : PropertyInterference) :
    p = .misappropriation ∨ p = .diversion ∨ p = .arbitraryReallocation := by
  cases p <;> simp

/-- 经费处分的事实组合：用途是否符合第四十三条第三款，以及是否发生了第四十七条
    列举的处分行为（`none` 表示三类都没有发生）。

    分开两个字段，是因为两条规范各自独立：第四十三条第三款限定用途，第四十七条
    禁止特定处分方式，任何一款的满足都不能替代另一款。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure FundDisposition where
  /-- 用途是否符合第四十三条第三款"主要用于为职工服务和工会活动"。 -/
  purposeLawful : Bool
  /-- 实际发生的处分行为，`none` 表示未发生第四十七条列举的任何一类。 -/
  interference : Option PropertyInterference
  deriving DecidableEq, Repr

/-- 处分合法需两个要件同时成立：用途合规，且不落入第四十七条的禁止。 -/
@[legal_model]
def dispositionLawful (d : FundDisposition) : Prop :=
  d.purposeLawful = true ∧ d.interference = none

/-- 用途正当不能使被禁止的处分合法：第四十三条第三款的合规性不豁免第四十七条。 -/
theorem lawful_purpose_does_not_excuse_interference (p : PropertyInterference) :
    ¬ dispositionLawful ⟨true, some p⟩ := by
  intro h
  exact Option.some_ne_none p h.2

/-- 用途不合规时，即使没有第四十七条列举的处分行为，处分仍不合法。 -/
theorem unlawful_purpose_still_fails : ¬ dispositionLawful ⟨false, none⟩ := by
  intro h
  exact Bool.false_ne_true h.1

/-- 两个要件都满足时处分合法。 -/
theorem clean_disposition_is_lawful : dispositionLawful ⟨true, none⟩ := ⟨rfl, rfl⟩

/-- 任何合法处分都不含第四十七条列举的处分行为——这是全称结论，不是单点算例。 -/
theorem lawful_disposition_has_no_interference (d : FundDisposition) :
    dispositionLawful d → d.interference = none := fun h => h.2

/-- 三类处分行为中的任意一类都单独足以使处分不合法，与用途是否合规无关。 -/
theorem any_interference_defeats_lawfulness (p : PropertyInterference) (purpose : Bool) :
    ¬ dispositionLawful ⟨purpose, some p⟩ := by
  intro h
  exact Option.some_ne_none p h.2

/-! ## 法源与逐规则法律模型登记

每条实质规则各自登记为一个 `LegalModel`，按其所依据的工会法条、款分别写明原文；
跨款或跨条的组合规则以主法源加辅助法源分别标明出处。不再用单一第 20 条法源
加元组承载第 24、25、43、45、47 条的全部判断。 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-! ### 第 20 条：民主管理纠正权与依规定办理义务 -/

@[legal_model] def correctionRightAppliesModel : LegalModel (DemocraticFacts → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 20, "1"⟩,
          "企业、事业单位、社会组织违反职工代表大会制度和其他民主管理制度，工会有权要求纠正，保障职工依法行使民主管理的权利。"⟩
     methods := [.literal]
     conclusion := "第二十条第一款的纠正权以单位违反职工代表大会制度或其他民主管理制度为前提；未违反时该权利无适用对象。"
     scopeNote := "只规定要求纠正权，不包含强制处罚手段或有期限。"
     externalFacts := ["是否违反职工代表大会制度或其他民主管理制度", "工会是否已要求纠正"] },
    correctionRightApplies⟩

@[legal_model] def statutoryReviewCompliantModel : LegalModel (StatutoryReviewItem → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 20, "2"⟩,
          "法律、法规规定应当提交职工大会或者职工代表大会审议、通过、决定的事项，企业、事业单位、社会组织应当依法办理。"⟩
     methods := [.literal]
     conclusion := "第二十条第二款：法律、法规规定应当提交职工大会或职工代表大会审议、通过、决定的事项，单位应当依法办理；该义务以法律、法规有规定为前提。"
     scopeNote := "法律、法规未规定的事项不依本款施加办理义务。"
     externalFacts := ["法律、法规是否规定该事项须经职工大会或职工代表大会", "单位是否已依法办理"] },
    statutoryReviewCompliant⟩

/-! ### 第 24 条：三同时监督与书面通知 -/

@[legal_model] def threeSimultaneousMetModel : LegalModel (ThreeSimultaneous → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 24, "1"⟩,
          "工会依照国家规定对新建、扩建企业和技术改造工程中的劳动条件和安全卫生设施与主体工程同时设计、同时施工、同时投产使用进行监督。对工会提出的意见，企业或者主管部门应当认真处理，并将处理结果书面通知工会。"⟩
     methods := [.literal]
     conclusion := "第二十四条要求劳动条件和安全卫生设施与主体工程同时设计、同时施工、同时投产使用，三环节缺一即不满足。"
     scopeNote := "不核定'国家规定'的具体技术要求；只建模三环节合取。"
     externalFacts := ["是否同时设计", "是否同时施工", "是否同时投产使用"] }, threeSimultaneousMet⟩

@[legal_model] def art24RequiresWrittenNoticeModel : LegalModel Bool :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 24, "1"⟩,
          "对工会提出的意见，企业或者主管部门应当认真处理，并将处理结果书面通知工会。"⟩
     methods := [.literal]
     conclusion := "第二十四条要求对工会提出的意见认真处理并书面通知处理结果。"
     scopeNote := "只建模第二十四条的书面通知要求；第二十五条不在此列。" }, art24RequiresWrittenNotice⟩

/-! ### 第 25 条：三类情形与两档回应义务 -/

@[legal_model] def employerDutyModel : LegalModel (Art25Situation → EmployerDuty) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 25, "1"⟩,
          "工会发现企业违章指挥、强令工人冒险作业，或者生产过程中发现明显重大事故隐患和职业危害，有权提出解决的建议，企业应当及时研究答复；发现危及职工生命安全的情况时，工会有权向企业建议组织职工撤离危险现场，企业必须及时作出处理决定。"⟩
     methods := [.literal]
     conclusion := "违章指挥、强令冒险作业与明显重大事故隐患、职业危害适用'应当及时研究答复'；危及职工生命安全时适用'必须及时作出处理决定'。"
     scopeNote := "不核定何为明显重大、是否危及生命安全，由外部事实给定。"
     externalFacts := ["情形属于违章指挥或强令冒险作业、明显重大事故隐患和职业危害、危及职工生命安全中的哪一类"] },
    employerDuty⟩

@[legal_model] def art25Para1RequiresWrittenNoticeModel : LegalModel Bool :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 25, "1"⟩,
          "工会发现企业违章指挥、强令工人冒险作业，或者生产过程中发现明显重大事故隐患和职业危害，有权提出解决的建议，企业应当及时研究答复；发现危及职工生命安全的情况时，工会有权向企业建议组织职工撤离危险现场，企业必须及时作出处理决定。"⟩
     methods := [.literal]
     conclusion := "第二十五条只要求及时研究答复与及时作出处理决定，未要求书面通知；书面通知义务见于第二十四条。"
     scopeNote := "消极结论限于第二十五条文本。" }, art25Para1RequiresWrittenNotice⟩

@[legal_model] def dutyStrengthModel : LegalModel (EmployerDuty → Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 25, "1"⟩,
          "企业应当及时研究答复；……企业必须及时作出处理决定。"⟩
     methods := [.literal]
     conclusion := "以数值 1、2 分别编码'应当及时研究答复'与'必须及时作出处理决定'两档回应义务的强度，后者高于前者；数值是模型编码，不是法定数值。"
     scopeNote := "只作两档强度的序数比较，不表示可量化处罚或赔偿。"
     assumptions := ["1、2 为模型编码的序数，不是法定数值"] }, dutyStrength⟩

/-! ### 第 43 条：经费来源与税前列支 -/

@[legal_model] def preTaxDeductibleModel : LegalModel (FundingSource → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 43, "2"⟩,
          "前款第二项规定的企业、事业单位、社会组织拨缴的经费在税前列支。"⟩
     methods := [.literal, .systematic]
     conclusion := "'前款第二项'指第一款第（二）项用人单位按全部职工工资总额百分之二拨缴的经费；税前列支只适用于该项。"
     scopeNote := "只建模哪一项来源可税前列支，不计算税额与基数。"
     supporting := [⟨⟨⟨.registered "cn_06_006", "2021-12-24", 43, "1"⟩,
          "（二）建立工会组织的用人单位按每月全部职工工资总额的百分之二向工会拨缴的经费；"⟩, .relatedProvision,
          "第二款'前款第二项'的指代对象。"⟩]
     externalFacts := ["经费来源属于第 43 条第一款哪一项"] }, preTaxDeductible⟩

/-! ### 第 45 条：经费管理的四要件 -/

@[legal_model] def fundGovernanceLawfulModel : LegalModel (FundGovernance → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 45, "1"⟩,
          "工会应当根据经费独立原则，建立预算、决算和经费审查监督制度。"⟩
     methods := [.literal, .systematic]
     conclusion := "第四十五条第一款要求经费独立原则与预算、决算、经费审查监督制度；第二款要求各级工会建立经费审查委员会，合为四要件。"
     scopeNote := "只建模四要件合取；第三款、第四款的审查报告与监督程序未建模。"
     supporting := [⟨⟨⟨.registered "cn_06_006", "2021-12-24", 45, "2"⟩,
          "各级工会建立经费审查委员会。"⟩, .relatedProvision,
          "第二款：经费审查委员会要件的出处。"⟩]
     externalFacts := ["是否按经费独立原则管理", "是否建立预算制度", "是否建立决算制度", "是否建立经费审查监督制度并设经费审查委员会"] },
    fundGovernanceLawful⟩

/-! ### 第 43 条第 3 款与第 47 条：处分合法的两个要件 -/

@[legal_model] def dispositionLawfulModel : LegalModel (FundDisposition → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 43, "3"⟩,
          "工会经费主要用于为职工服务和工会活动。经费使用的具体办法由中华全国总工会制定。"⟩
     methods := [.literal, .systematic]
     conclusion := "处分合法须同时满足两项独立要件：用途符合第四十三条第三款'主要用于为职工服务和工会活动'，且不落入第四十七条禁止的侵占、挪用、任意调拨。"
     scopeNote := "用途正当不豁免第四十七条；用途不合规时即使无禁止行为也不合法。"
     supporting := [⟨⟨⟨.registered "cn_06_006", "2021-12-24", 47, "1"⟩,
          "工会的财产、经费和国家拨给工会使用的不动产，任何组织和个人不得侵占、挪用和任意调拨。"⟩, .relatedProvision,
          "第四十七条：禁止处分要件的出处。"⟩]
     externalFacts := ["用途是否符合第四十三条第三款", "是否发生第四十七条列举的处分行为"] },
    dispositionLawful⟩

end LawModelRegistration

end CnLaw.Semantics.TradeUnionSupervisionFinance
