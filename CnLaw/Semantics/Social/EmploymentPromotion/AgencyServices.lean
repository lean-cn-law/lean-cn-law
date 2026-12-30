import CnLaw.Semantics.Social.EmploymentPromotion.EqualRecruitment
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 就业促进法第36至39条 公益性服务与职业中介活动
2015-04-24 修正并施行。2026-12-30 核对法律、修正决定及相邻条文。
https://www.gjxfj.gov.cn/2015-04/24/c_139960051.htm
https://www.samr.gov.cn/djzcj/zcfg/fl/art/2023/art_b1691ebb86de439abaaeae675d4947d7.html

承接已有 EqualRecruitment 的版别，区分政府支持、办会收费、用人单位与活动参与者。
人力资源市场暂行条例第15、24、26、28条仅作边界对照。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d0f9fd2e7dcb4286a55c87b188f38bbc.html
-/

namespace CnLaw.Semantics.Social.EmploymentPromotion.AgencyServices
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive AgencyRule where
  | subsidy
  | donation
  | founding
  | fair
  | oversight
  | principles
  | vacancy
  | harm
  deriving Repr, DecidableEq

@[legal_model] def subsidyClause : LegalModel (List AgencyRule) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.EqualRecruitment.family .v2015 (ArticleId.ordinary 36) "1"
       "县级以上地方人民政府对职业中介机构提供公益性就业服务的，按照规定给予补贴。"
     methods := [.literal]
     conclusion := "县级以上地方人民政府对职业中介机构提供的公益性就业服务按规定给予补贴。"
     scopeNote := "不确定具体补贴金额和支付期限。" },
    [.subsidy]⟩

@[legal_model] def subsidyMapping : LegalModel.EnumerationMapping subsidyClause :=
  subsidyClause.mapSingleExplicit
    "县级以上地方人民政府对职业中介机构提供公益性就业服务的，按照规定给予补贴" [.subsidy]

@[norm_projection] def subsidyProjection :
    LegalModel.EnumerationProjection subsidyClause :=
  subsidyMapping.statement .duty "县级以上地方人民政府"
    (decode := subsidyMapping.decodeExact
      "对职业中介机构提供公益性就业服务的，按照规定给予补贴"
      "县级以上地方人民政府对职业中介机构提供公益性就业服务的，按照规定给予补贴")
    (prerequisites := ["职业中介机构提供公益性就业服务"])
    (wrongActors := ["乡级人民政府"])

@[legal_model] def donationClause : LegalModel (List AgencyRule) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.EqualRecruitment.family .v2015 (ArticleId.ordinary 36) "2"
       "国家鼓励社会各界为公益性就业服务提供捐赠、资助。"
     methods := [.literal]
     conclusion := "国家鼓励社会各界为公益性就业服务提供捐赠、资助。"
     scopeNote := "鼓励不产生强制捐助义务。" },
    [.donation]⟩

@[legal_model] def donationMapping : LegalModel.EnumerationMapping donationClause :=
  donationClause.mapSingleExplicit
    "国家鼓励社会各界为公益性就业服务提供捐赠、资助" [.donation]

@[norm_projection] def donationProjection :
    LegalModel.EnumerationProjection donationClause :=
  donationMapping.statement .other "国家"
    (decode := donationMapping.decodeExact
      "鼓励社会各界为公益性就业服务提供捐赠、资助"
      "国家鼓励社会各界为公益性就业服务提供捐赠、资助")
    (wrongActors := ["职业中介机构"])

@[legal_model] def foundingClause : LegalModel (List AgencyRule) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.EqualRecruitment.family .v2015 (ArticleId.ordinary 37) "1"
       "地方各级人民政府和有关部门不得举办或者与他人联合举办经营性的职业中介机构。"
     methods := [.literal]
     conclusion := "地方各级人民政府和有关部门均不得独办或与他人合办经营性职业中介机构。"
     scopeNote := "举办与补贴分开，经营性按实际核实。" },
    [.founding]⟩

@[legal_model] def foundingMapping : LegalModel.EnumerationMapping foundingClause :=
  foundingClause.mapSingleExplicit
    "地方各级人民政府和有关部门不得举办或者与他人联合举办经营性的职业中介机构" [.founding]

@[norm_projection] def foundingProjection :
    LegalModel.EnumerationProjection foundingClause :=
  foundingMapping.statement .prohibition "地方各级人民政府和有关部门"
    (decode := foundingMapping.decodeExact
      "举办或者与他人联合举办经营性的职业中介机构"
      "地方各级人民政府和有关部门不得举办或者与他人联合举办经营性的职业中介机构")
    (wrongActors := ["仅具私人身份的个人"])

@[legal_model] def fairClause : LegalModel (List AgencyRule) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.EqualRecruitment.family .v2015 (ArticleId.ordinary 37) "2"
       "地方各级人民政府和有关部门、公共就业服务机构举办的招聘会，不得向劳动者收取费用。"
     methods := [.literal]
     conclusion := "地方各级人民政府和有关部门、公共就业服务机构举办的招聘会不得向劳动者收费。"
     scopeNote := "查招聘会举办者和收费对象，不对其他收费作许可判断。" },
    [.fair]⟩

@[legal_model] def fairMapping : LegalModel.EnumerationMapping fairClause :=
  fairClause.mapSingleExplicit
    "地方各级人民政府和有关部门、公共就业服务机构举办的招聘会，不得向劳动者收取费用" [.fair]

@[norm_projection] def fairProjection :
    LegalModel.EnumerationProjection fairClause :=
  fairMapping.statement .prohibition "地方各级人民政府和有关部门、公共就业服务机构"
    (decode := fairMapping.decodeExact
      "向劳动者收取费用"
      "地方各级人民政府和有关部门、公共就业服务机构举办的招聘会，不得向劳动者收取费用")
    (prerequisites := ["举办招聘会"])
    (wrongActors := ["单独办会的普通用人单位"])

@[legal_model] def oversightClause : LegalModel (List AgencyRule) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.EqualRecruitment.family .v2015 (ArticleId.ordinary 38) "1"
       "县级以上人民政府和有关部门加强对职业中介机构的管理，鼓励其提高服务质量，发挥其在促进就业中的作用。"
     methods := [.literal]
     conclusion := "县级以上人民政府和有关部门加强管理、鼓励提高服务质量、发挥中介机构促进就业的作用。"
     scopeNote := "不直接推定管理部门有特定处罚权限。" },
    [.oversight]⟩

@[legal_model] def oversightMapping : LegalModel.EnumerationMapping oversightClause :=
  oversightClause.mapSingleExplicit
    "县级以上人民政府和有关部门加强对职业中介机构的管理，鼓励其提高服务质量，发挥其在促进就业中的作用" [.oversight]

@[norm_projection] def oversightProjection :
    LegalModel.EnumerationProjection oversightClause :=
  oversightMapping.statement .duty "县级以上人民政府和有关部门"
    (decode := oversightMapping.decodeExact
      "加强对职业中介机构的管理，鼓励其提高服务质量，发挥其在促进就业中的作用"
      "县级以上人民政府和有关部门加强对职业中介机构的管理，鼓励其提高服务质量，发挥其在促进就业中的作用")
    (wrongActors := ["仅为职业中介机构"])

@[legal_model] def principlesClause : LegalModel (List AgencyRule) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.EqualRecruitment.family .v2015 (ArticleId.ordinary 39) "1"
       "从事职业中介活动，应当遵循合法、诚实信用、公平、公开的原则。"
     methods := [.literal]
     conclusion := "从事职业中介活动应遵循合法、诚实信用、公平、公开原则。"
     scopeNote := "按所涉活动判断，执行判断不另设获许可条件。" },
    [.principles]⟩

@[legal_model] def principlesMapping : LegalModel.EnumerationMapping principlesClause :=
  principlesClause.mapSingleExplicit
    "从事职业中介活动，应当遵循合法、诚实信用、公平、公开的原则" [.principles]

@[norm_projection] def principlesProjection :
    LegalModel.EnumerationProjection principlesClause :=
  principlesMapping.statement .duty "从事职业中介活动的机构"
    (decode := principlesMapping.decodeExact
      "遵循合法、诚实信用、公平、公开的原则"
      "从事职业中介活动，应当遵循合法、诚实信用、公平、公开的原则")
    (wrongActors := ["仅为求职者的劳动者"])

@[legal_model] def vacancyClause : LegalModel (List AgencyRule) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.EqualRecruitment.family .v2015 (ArticleId.ordinary 39) "2"
       "用人单位通过职业中介机构招用人员，应当如实向职业中介机构提供岗位需求信息。"
     methods := [.literal]
     conclusion := "通过职业中介机构招用人员的用人单位应向中介机构如实提供岗位需求信息。"
     scopeNote := "如实向中介提供和中介对外发布分别核对。" },
    [.vacancy]⟩

@[legal_model] def vacancyMapping : LegalModel.EnumerationMapping vacancyClause :=
  vacancyClause.mapSingleExplicit
    "用人单位通过职业中介机构招用人员，应当如实向职业中介机构提供岗位需求信息" [.vacancy]

@[norm_projection] def vacancyProjection :
    LegalModel.EnumerationProjection vacancyClause :=
  vacancyMapping.statement .duty "用人单位"
    (decode := vacancyMapping.decodeExact
      "如实向职业中介机构提供岗位需求信息"
      "用人单位通过职业中介机构招用人员，应当如实向职业中介机构提供岗位需求信息")
    (prerequisites := ["通过职业中介机构招用人员"])
    (wrongActors := ["仅为求职者的劳动者"])

@[legal_model] def harmClause : LegalModel (List AgencyRule) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.EqualRecruitment.family .v2015 (ArticleId.ordinary 39) "3"
       "禁止任何组织或者个人利用职业中介活动侵害劳动者的合法权益。"
     methods := [.literal]
     conclusion := "禁止任何组织或者个人利用职业中介活动侵害劳动者的合法权益。"
     scopeNote := "须核实利用关系，不能仅凭接触中介推定侵害。" },
    [.harm]⟩

@[legal_model] def harmMapping : LegalModel.EnumerationMapping harmClause :=
  harmClause.mapSingleExplicit
    "禁止任何组织或者个人利用职业中介活动侵害劳动者的合法权益" [.harm]

@[norm_projection] def harmProjection :
    LegalModel.EnumerationProjection harmClause :=
  harmMapping.statement .prohibition "任何组织或者个人"
    (decode := harmMapping.decodeExact
      "利用职业中介活动侵害劳动者的合法权益"
      "禁止任何组织或者个人利用职业中介活动侵害劳动者的合法权益")
    (wrongActors := ["非主体的招聘信息"])

example :
    [subsidyClause.expected, donationClause.expected, foundingClause.expected,
     fairClause.expected, oversightClause.expected, principlesClause.expected,
     vacancyClause.expected, harmClause.expected].flatten =
     [.subsidy, .donation, .founding, .fair, .oversight,
     .principles, .vacancy, .harm] := rfl
/-! ## 第36条 政府补贴与社会捐助 -/

@[legal_model] def subsidyDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := subsidyClause.reading.source
     methods := [.literal]
     conclusion := "该地方人民政府对所核职业中介机构提供的公益性就业服务应按规定给予补贴。"
     scopeNote := "县级包括本级。补贴按适用规定核对，不把仅有公益目的或申请等同已提供服务。"
     externalFacts := ["是否地方人民政府，是否县级以上，服务提供者是否职业中介机构。",
       "是否已经提供公益性就业服务，是否满足适用规定的补贴条件。"] },
    fun localGov county agency provided eligible =>
      (localGov.and county).and (agency.and (provided.and eligible))⟩

theorem subsidy_duty_iff (l c a p e : FactStatus) :
    subsidyDuty.expected l c a p e = .established ↔
      (l = .established ∧ c = .established) ∧
        (a = .established ∧ p = .established ∧ e = .established) := by
  simp only [subsidyDuty, FactStatus.and_eq_established_iff]

theorem subsidy_duty_excluded (l c a p e : FactStatus) :
    subsidyDuty.expected l c a p e = .negated ↔
      (l = .negated ∨ c = .negated) ∨
        (a = .negated ∨ p = .negated ∨ e = .negated) := by
  simp only [subsidyDuty, FactStatus.and_eq_negated_iff]

@[legal_model] def encouragedSupport :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := donationClause.reading.source
     methods := [.literal]
     conclusion := "所核社会捐赠或资助属于国家鼓励的范围。"
     scopeNote := "不产生强制捐助义务，受支持者不以职业中介机构为限。"
     externalFacts := ["是否社会各界提供的支持，用途是否公益性就业服务，属于捐赠或资助的情况。"] },
    fun social publicService gift aid => (social.and publicService).and (gift.or aid)⟩

theorem encouraged_support_iff (s p g a : FactStatus) :
    encouragedSupport.expected s p g a = .established ↔
      (s = .established ∧ p = .established) ∧ (g = .established ∨ a = .established) := by
  simp only [encouragedSupport, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem encouraged_support_excluded (s p g a : FactStatus) :
    encouragedSupport.expected s p g a = .negated ↔
      (s = .negated ∨ p = .negated) ∨ (g = .negated ∧ a = .negated) := by
  simp only [encouragedSupport, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem aid_without_agency :
    encouragedSupport.expected .established .established .negated .established = .established ∧
    subsidyDuty.expected .established .established .negated .established .undetermined =
      .negated ∧
    subsidyDuty.expected .established .established .established .established .undetermined =
      .undetermined := by decide

/-! ## 第37条 举办机构与举办招聘会 -/

@[legal_model] structure Organizer where
  localGovernment : FactStatus
  relevantDepartment : FactStatus
  publicServiceInstitution : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def foundingBreach :
    LegalModel (Organizer → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := foundingClause.reading.source
     methods := [.literal]
     conclusion := "地方人民政府或有关部门违反举办经营性职业中介机构的禁令。"
     scopeNote := "地方各级均适用。补贴或捐助不当然构成举办。单凭公共就业服务机构身份不能适用本款。"
     externalFacts := ["是否地方人民政府、有关部门，所办是否经营性职业中介机构。",
       "是否独自举办、是否与他人联合举办。"] },
    fun x commercial alone joint =>
      (x.localGovernment.or x.relevantDepartment).and (commercial.and (alone.or joint))⟩

theorem founding_breach_iff (x : Organizer) (c a j : FactStatus) :
    foundingBreach.expected x c a j = .established ↔
      (x.localGovernment = .established ∨ x.relevantDepartment = .established) ∧
        (c = .established ∧ (a = .established ∨ j = .established)) := by
  simp only [foundingBreach, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem founding_breach_excluded (x : Organizer) (c a j : FactStatus) :
    foundingBreach.expected x c a j = .negated ↔
      (x.localGovernment = .negated ∧ x.relevantDepartment = .negated) ∨
        (c = .negated ∨ (a = .negated ∧ j = .negated)) := by
  simp only [foundingBreach, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem subsidy_no_exception_for_joint_founder :
    let x : Organizer := ⟨.established, .negated, .negated⟩
    subsidyDuty.expected x.localGovernment .established .established .established
      .established = .established ∧
    foundingBreach.expected x .established .negated .negated = .negated ∧
    foundingBreach.expected x .established .negated .established = .established ∧
    foundingBreach.expected x .undetermined .negated .established = .undetermined := by decide

@[legal_model] def fairFeeBreach :
    LegalModel (Organizer → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := fairClause.reading.source
     methods := [.literal]
     conclusion := "法定主体举办的招聘会向劳动者收费，违反本款禁令。"
     scopeNote := "包括公共就业服务机构。查同一招聘会的收费事实，不要求另行证明举办了经营性中介。"
     externalFacts := ["举办方是否地方人民政府、有关部门、公共就业服务机构，是否举办所核招聘会。",
       "是否收取该招聘会的费用，收费对象是否劳动者。"] },
    fun x hosted charged worker =>
      ((x.localGovernment.or x.relevantDepartment).or x.publicServiceInstitution).and
        (hosted.and (charged.and worker))⟩

theorem fair_fee_breach_iff (x : Organizer) (h c w : FactStatus) :
    fairFeeBreach.expected x h c w = .established ↔
      ((x.localGovernment = .established ∨ x.relevantDepartment = .established) ∨
        x.publicServiceInstitution = .established) ∧
      (h = .established ∧ c = .established ∧ w = .established) := by
  simp only [fairFeeBreach, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem fair_fee_breach_excluded (x : Organizer) (h c w : FactStatus) :
    fairFeeBreach.expected x h c w = .negated ↔
      ((x.localGovernment = .negated ∧ x.relevantDepartment = .negated) ∧
        x.publicServiceInstitution = .negated) ∨
      (h = .negated ∨ c = .negated ∨ w = .negated) := by
  simp only [fairFeeBreach, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem different_organizers :
    let x : Organizer := ⟨.negated, .negated, .established⟩
    foundingBreach.expected x .established .established .negated = .negated ∧
    fairFeeBreach.expected x .established .established .established = .established ∧
    fairFeeBreach.expected x .established .established .negated = .negated ∧
    fairFeeBreach.expected x .established .established .undetermined = .undetermined := by decide

/-! ## 第38条 管理与促进就业 -/

@[legal_model] structure Oversight where
  government : FactStatus
  relevantDepartment : FactStatus
  countyOrAbove : FactStatus
  targetsAgency : FactStatus
  management : FactStatus
  qualityEncouragement : FactStatus
  employmentRole : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def oversightGap : LegalModel (Oversight → FactStatus) :=
  ⟨{ source := oversightClause.reading.source
     methods := [.literal]
     conclusion := "在对职业中介机构的管理、鼓励提高质量或发挥促进就业作用方面存在履职缺口。"
     scopeNote := "按政府或有关部门所属层级检查。鼓励提高服务质量不以结果达到特定指标为前提。"
     externalFacts := ["是否人民政府或其有关部门，层级是否县级以上，工作对象是否职业中介机构。",
       "是否加强管理、鼓励提高服务质量、发挥职业中介机构促进就业的作用。"] },
    fun x => ((x.government.or x.relevantDepartment).and (x.countyOrAbove.and x.targetsAgency)).and
      (x.management.and (x.qualityEncouragement.and x.employmentRole)).not⟩

theorem oversight_gap_iff (x : Oversight) :
    oversightGap.expected x = .established ↔
      ((x.government = .established ∨ x.relevantDepartment = .established) ∧
        (x.countyOrAbove = .established ∧ x.targetsAgency = .established)) ∧
      (x.management = .negated ∨ x.qualityEncouragement = .negated ∨
        x.employmentRole = .negated) := by
  simp only [oversightGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem oversight_gap_excluded (x : Oversight) :
    oversightGap.expected x = .negated ↔
      ((x.government = .negated ∧ x.relevantDepartment = .negated) ∨
        (x.countyOrAbove = .negated ∨ x.targetsAgency = .negated)) ∨
      (x.management = .established ∧ x.qualityEncouragement = .established ∧
        x.employmentRole = .established) := by
  simp only [oversightGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem below_county_still_bound_by_ban :
    let x : Oversight :=
      ⟨.established, .negated, .negated, .established, .negated, .negated, .negated⟩
    oversightGap.expected x = .negated ∧
    oversightGap.expected { x with countyOrAbove := .established } = .established ∧
    foundingBreach.expected ⟨x.government, x.relevantDepartment, .negated⟩
      .established .established .negated = .established := by decide

/-! ## 第39条 中介活动的原则、岗位需求与合法权益 -/

@[legal_model] structure Principles where
  lawful : FactStatus
  goodFaith : FactStatus
  fair : FactStatus
  openPractice : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def principleGap : LegalModel (FactStatus → Principles → FactStatus) :=
  ⟨{ source := principlesClause.reading.source
     methods := [.literal]
     conclusion := "从事职业中介活动未遵循本款所列原则中的至少一项。"
     scopeNote := "针对从事活动的事实，不把执业资格作为适用原则的门槛。"
     externalFacts := ["是否从事职业中介活动，是否分别遵循合法、诚实信用、公平、公开原则。"] },
    fun engaged p => engaged.and
      ((p.lawful.and p.goodFaith).and (p.fair.and p.openPractice)).not⟩

theorem principle_gap_iff (e : FactStatus) (p : Principles) :
    principleGap.expected e p = .established ↔
      e = .established ∧ ((p.lawful = .negated ∨ p.goodFaith = .negated) ∨
        (p.fair = .negated ∨ p.openPractice = .negated)) := by
  simp only [principleGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem principle_gap_excluded (e : FactStatus) (p : Principles) :
    principleGap.expected e p = .negated ↔
      e = .negated ∨ ((p.lawful = .established ∧ p.goodFaith = .established) ∧
        (p.fair = .established ∧ p.openPractice = .established)) := by
  simp only [principleGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

@[legal_model] def vacancyGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := vacancyClause.reading.source
     methods := [.literal]
     conclusion := "用人单位通过职业中介机构招用人员时未向该机构如实提供岗位需求信息。"
     scopeNote := "区分未提供和提供不实。仅核用人单位向机构提供信息这一环。"
     externalFacts := ["是否用人单位，是否通过职业中介机构招用人员。",
       "是否向该机构提供岗位需求信息，所提供的内容是否真实。"] },
    fun employer viaAgency supplied truthful =>
      (employer.and viaAgency).and (supplied.and truthful).not⟩

theorem vacancy_gap_iff (e v s t : FactStatus) :
    vacancyGap.expected e v s t = .established ↔
      (e = .established ∧ v = .established) ∧ (s = .negated ∨ t = .negated) := by
  simp only [vacancyGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem vacancy_gap_excluded (e v s t : FactStatus) :
    vacancyGap.expected e v s t = .negated ↔
      (e = .negated ∨ v = .negated) ∨ (s = .established ∧ t = .established) := by
  simp only [vacancyGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

@[legal_model] def rightsBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := harmClause.reading.source
     methods := [.literal]
     conclusion := "组织或个人利用职业中介活动侵害劳动者合法权益，违反本款禁令。"
     scopeNote := "不限于中介机构或用人单位。未如实提供岗位需求不能独自证明利用关系和权益侵害。"
     externalFacts := ["主体是否组织或个人，是否利用职业中介活动实施所核行为。",
       "行为是否侵害劳动者的合法权益。"] },
    fun organization individual usesActivity infringes =>
      (organization.or individual).and (usesActivity.and infringes)⟩

theorem rights_breach_iff (o i u v : FactStatus) :
    rightsBreach.expected o i u v = .established ↔
      (o = .established ∨ i = .established) ∧ (u = .established ∧ v = .established) := by
  simp only [rightsBreach, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem rights_breach_excluded (o i u v : FactStatus) :
    rightsBreach.expected o i u v = .negated ↔
      (o = .negated ∧ i = .negated) ∨ (u = .negated ∨ v = .negated) := by
  simp only [rightsBreach, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem disclosure_and_harm_differ :
    vacancyGap.expected .established .established .negated .undetermined = .established ∧
    vacancyGap.expected .established .established .established .undetermined = .undetermined ∧
    rightsBreach.expected .established .negated .established .undetermined = .undetermined ∧
    rightsBreach.expected .negated .established .established .established =
      .established := by decide

theorem agency_service_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_019", "2015-04-24", ArticleId.ordinary n, p⟩
    [subsidyClause.reading, donationClause.reading, foundingClause.reading, fairClause.reading,
     oversightClause.reading, principlesClause.reading, vacancyClause.reading, harmClause.reading].map
      (·.source.provision) =
      [ref 36 "1", ref 36 "2", ref 37 "1", ref 37 "2", ref 38 "1", ref 39 "1", ref 39 "2",
       ref 39 "3"] := rfl

end CnLaw.Semantics.Social.EmploymentPromotion.AgencyServices
