import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第三十条：经营者宣传警示、媒体宣传教育与举报处理

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第三十条：

电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者应当对从业人员和用户开展反电信网络诈骗宣传，在有关业务活动中对防范电信网络诈骗作出提示，对本领域新出现的电信网络诈骗手段及时向用户作出提醒，对非法买卖、出租、出借本人有关卡、账户、账号等被用于电信网络诈骗的法律责任作出警示。

新闻、广播、电视、文化、互联网信息服务等单位，应当面向社会有针对性地开展反电信网络诈骗宣传教育。

任何单位和个人有权举报电信网络诈骗活动，有关部门应当依法及时处理，对提供有效信息的举报人依照规定给予奖励和保护。

本模块核验第30条的三组要件：
经营者宣传警示：电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者 ∧ 对从业人员和用户开展宣传 ∧ 业务活动中作出提示 ∧ 对新出现诈骗手段及时提醒 ∧ 对非法买卖出租出借卡账户账号等法律责任作出警示 → 第30条第一款要求成立；
媒体宣传教育：新闻、广播、电视、文化、互联网信息服务等单位 ∧ 面向社会有针对性地开展反电信网络诈骗宣传教育 → 第30条第二款要求成立；
举报处理：任何单位和个人 ∧ 有权举报电信网络诈骗活动 ∧ 有关部门依法及时处理 ∧ 对提供有效信息的举报人给予奖励和保护 → 第30条第三款要求成立。
“从业人员和用户”“新出现的电信网络诈骗手段”“非法买卖、出租、出借本人有关卡、账户、账号等”“新闻、广播、电视、文化、互联网信息服务等单位”“有效信息”“奖励和保护”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.PublicityReporting

open CnLaw CnLaw.Organization

/-! ## 一、第30条第一款：经营者宣传、提示、提醒与警示 -/

@[legal_model] structure OperatorPublicityFacts where
  /-- 电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者。 -/
  isListedOperatorOrInstitution : FactStatus
  /-- 对从业人员和用户开展反电信网络诈骗宣传。 -/
  conductsAntiFraudPublicityForStaffAndUsers : FactStatus
  /-- 在有关业务活动中对防范电信网络诈骗作出提示。 -/
  givesTipsInBusinessActivities : FactStatus
  /-- 对本领域新出现的电信网络诈骗手段及时向用户作出提醒。 -/
  timelyRemindsNewFraudMeans : FactStatus
  /-- 对非法买卖、出租、出借本人有关卡、账户、账号等被用于电信网络诈骗的法律责任作出警示。 -/
  warnsLegalLiabilityForIllegalCardsAccounts : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30OperatorPublicity :
    LegalModel (OperatorPublicityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 30 "1"
       "电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者应当对从业人员和用户开展反电信网络诈骗宣传，在有关业务活动中对防范电信网络诈骗作出提示，对本领域新出现的电信网络诈骗手段及时向用户作出提醒，对非法买卖、出租、出借本人有关卡、账户、账号等被用于电信网络诈骗的法律责任作出警示。"
     methods := [.literal]
     conclusion := "属于所列经营者或机构 ∧ 对从业人员和用户开展宣传 ∧ 业务活动中作出提示 ∧ 对新出现诈骗手段及时提醒 ∧ 对非法买卖出租出借卡账户账号等法律责任作出警示的，第30条第一款要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第30条第一款经营者宣传警示的五要件：“从业人员和用户”“新出现的电信网络诈骗手段”“非法买卖、出租、出借本人有关卡、账户、账号等法律责任”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者，是否对从业人员和用户开展宣传，是否在业务活动中作出提示，是否对新出现诈骗手段及时提醒，是否对非法买卖出租出借卡账户账号等法律责任作出警示。"] },
   fun f =>
     ((((f.isListedOperatorOrInstitution.and
         f.conductsAntiFraudPublicityForStaffAndUsers).and
        f.givesTipsInBusinessActivities).and
       f.timelyRemindsNewFraudMeans).and
      f.warnsLegalLiabilityForIllegalCardsAccounts)⟩

theorem art30_operator_publicity_iff (f : OperatorPublicityFacts) :
    art30OperatorPublicity.expected f = .established ↔
      (f.isListedOperatorOrInstitution = .established ∧
        f.conductsAntiFraudPublicityForStaffAndUsers = .established ∧
        f.givesTipsInBusinessActivities = .established ∧
        f.timelyRemindsNewFraudMeans = .established ∧
        f.warnsLegalLiabilityForIllegalCardsAccounts = .established) := by
  unfold art30OperatorPublicity
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art30_operator_publicity_negated_iff (f : OperatorPublicityFacts) :
    art30OperatorPublicity.expected f = .negated ↔
      (f.isListedOperatorOrInstitution = .negated ∨
        f.conductsAntiFraudPublicityForStaffAndUsers = .negated ∨
        f.givesTipsInBusinessActivities = .negated ∨
        f.timelyRemindsNewFraudMeans = .negated ∨
        f.warnsLegalLiabilityForIllegalCardsAccounts = .negated) := by
  unfold art30OperatorPublicity
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art30_operator_publicity_edges :
    art30OperatorPublicity.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art30OperatorPublicity.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art30OperatorPublicity.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art30OperatorPublicity.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art30OperatorPublicity.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art30OperatorPublicity.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art30OperatorPublicity.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第30条第二款：媒体单位面向社会开展宣传教育 -/

@[legal_model] structure MediaEducationFacts where
  /-- 新闻、广播、电视、文化、互联网信息服务等单位。 -/
  isMediaOrInformationServiceUnit : FactStatus
  /-- 面向社会有针对性地开展反电信网络诈骗宣传教育。 -/
  conductsTargetedAntiFraudEducation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30MediaEducation :
    LegalModel (MediaEducationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 30 "2"
       "新闻、广播、电视、文化、互联网信息服务等单位，应当面向社会有针对性地开展反电信网络诈骗宣传教育。"
     methods := [.literal]
     conclusion := "属于新闻、广播、电视、文化、互联网信息服务等单位 ∧ 面向社会有针对性地开展反电信网络诈骗宣传教育的，第30条第二款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第30条第二款媒体宣传教育的二要件：“新闻、广播、电视、文化、互联网信息服务等单位”“有针对性地开展”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否新闻、广播、电视、文化、互联网信息服务等单位，是否面向社会有针对性地开展反电信网络诈骗宣传教育。"] },
   fun f => f.isMediaOrInformationServiceUnit.and f.conductsTargetedAntiFraudEducation⟩

theorem art30_media_education_iff (f : MediaEducationFacts) :
    art30MediaEducation.expected f = .established ↔
      (f.isMediaOrInformationServiceUnit = .established ∧
        f.conductsTargetedAntiFraudEducation = .established) := by
  unfold art30MediaEducation
  simp only [FactStatus.and_eq_established_iff]

theorem art30_media_education_negated_iff (f : MediaEducationFacts) :
    art30MediaEducation.expected f = .negated ↔
      (f.isMediaOrInformationServiceUnit = .negated ∨
        f.conductsTargetedAntiFraudEducation = .negated) := by
  unfold art30MediaEducation
  simp only [FactStatus.and_eq_negated_iff]

theorem art30_media_education_edges :
    art30MediaEducation.expected ⟨.established, .established⟩ = .established ∧
    art30MediaEducation.expected ⟨.negated, .established⟩ = .negated ∧
    art30MediaEducation.expected ⟨.established, .negated⟩ = .negated ∧
    art30MediaEducation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第30条第三款：举报、及时处理、奖励与保护 -/

@[legal_model] structure ReportingFacts where
  /-- 任何单位和个人。 -/
  isUnitOrIndividual : FactStatus
  /-- 举报电信网络诈骗活动。 -/
  reportsTelecomFraudActivity : FactStatus
  /-- 有关部门依法及时处理。 -/
  departmentsHandleTimelyAccordingToLaw : FactStatus
  /-- 对提供有效信息的举报人依照规定给予奖励和保护。 -/
  rewardsAndProtectsWhistleblowers : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30Reporting :
    LegalModel (ReportingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 30 "3"
       "任何单位和个人有权举报电信网络诈骗活动，有关部门应当依法及时处理，对提供有效信息的举报人依照规定给予奖励和保护。"
     methods := [.literal]
     conclusion := "任何单位和个人 ∧ 举报电信网络诈骗活动 ∧ 有关部门依法及时处理 ∧ 对提供有效信息的举报人依照规定给予奖励和保护的，第30条第三款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第30条第三款举报处理的四要件：“有效信息”“依照规定给予奖励和保护”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否任何单位和个人，是否举报电信网络诈骗活动，有关部门是否依法及时处理，是否对提供有效信息的举报人依照规定给予奖励和保护。"] },
   fun f =>
     ((f.isUnitOrIndividual.and f.reportsTelecomFraudActivity).and
        f.departmentsHandleTimelyAccordingToLaw).and
     f.rewardsAndProtectsWhistleblowers⟩

theorem art30_reporting_iff (f : ReportingFacts) :
    art30Reporting.expected f = .established ↔
      (f.isUnitOrIndividual = .established ∧
        f.reportsTelecomFraudActivity = .established ∧
        f.departmentsHandleTimelyAccordingToLaw = .established ∧
        f.rewardsAndProtectsWhistleblowers = .established) := by
  unfold art30Reporting
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art30_reporting_negated_iff (f : ReportingFacts) :
    art30Reporting.expected f = .negated ↔
      (f.isUnitOrIndividual = .negated ∨
        f.reportsTelecomFraudActivity = .negated ∨
        f.departmentsHandleTimelyAccordingToLaw = .negated ∨
        f.rewardsAndProtectsWhistleblowers = .negated) := by
  unfold art30Reporting
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art30_reporting_edges :
    art30Reporting.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art30Reporting.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art30Reporting.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art30Reporting.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art30Reporting.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art30Reporting.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art30OperatorPublicity.reading.source.provision.article.base,
        art30OperatorPublicity.reading.source.provision.paragraph),
      (art30MediaEducation.reading.source.provision.article.base,
        art30MediaEducation.reading.source.provision.paragraph),
      (art30Reporting.reading.source.provision.article.base,
        art30Reporting.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(30, "1"), (30, "2"), (30, "3")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.PublicityReporting
