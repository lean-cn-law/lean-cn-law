import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第三十二条：反制技术研发支持、统筹建设与处置告知申诉

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第三十二条：

国家支持电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者研究开发有关电信网络诈骗反制技术，用于监测识别、动态封堵和处置涉诈异常信息、活动。

国务院公安部门、金融管理部门、电信主管部门和国家网信部门等应当统筹负责本行业领域反制技术措施建设，推进涉电信网络诈骗样本信息数据共享，加强涉诈用户信息交叉核验，建立有关涉诈异常信息、活动的监测识别、动态封堵和处置机制。

依据本法第十一条、第十二条、第十八条、第二十二条和前款规定，对涉诈异常情形采取限制、暂停服务等处置措施的，应当告知处置原因、救济渠道及需要提交的资料等事项，被处置对象可以向作出决定或者采取措施的部门、单位提出申诉。作出决定的部门、单位应当建立完善申诉渠道，及时受理申诉并核查，核查通过的，应当即时解除有关措施。

本模块按款核验第32条三组要件：支持反制技术研发、统筹反制技术措施建设、处置告知申诉与即时解除。
“反制技术”“反制技术措施建设”“涉电信网络诈骗样本信息数据共享”“涉诈用户信息交叉核验”“申诉渠道”“核查通过”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.CountermeasureTech

open CnLaw CnLaw.Organization

/-! ## 一、第32条第一款：支持反制技术研究开发 -/

@[legal_model] structure CountermeasureTechSupportFacts where
  /-- 国家支持电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者研究开发有关电信网络诈骗反制技术。 -/
  stateSupportsCountermeasureTechDevelopment : FactStatus
  /-- 用于监测识别、动态封堵和处置涉诈异常信息、活动。 -/
  usedForMonitoringBlockingAndDisposal : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32CountermeasureTechSupport :
    LegalModel (CountermeasureTechSupportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 32 "1"
       "国家支持电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者研究开发有关电信网络诈骗反制技术，用于监测识别、动态封堵和处置涉诈异常信息、活动。"
     methods := [.literal]
     conclusion := "国家支持相关机构与经营者开发反制技术 ∧ 用于监测识别、动态封堵和处置涉诈异常信息、活动的，第32条第一款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第32条第一款反制技术研发支持的二要件：“反制技术”“监测识别、动态封堵和处置”的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否支持相关机构与经营者研究开发反制技术，是否用于监测识别、动态封堵和处置涉诈异常信息、活动。"] },
   fun f =>
     f.stateSupportsCountermeasureTechDevelopment.and
       f.usedForMonitoringBlockingAndDisposal⟩

theorem art32_countermeasure_tech_support_iff (f : CountermeasureTechSupportFacts) :
    art32CountermeasureTechSupport.expected f = .established ↔
      (f.stateSupportsCountermeasureTechDevelopment = .established ∧
        f.usedForMonitoringBlockingAndDisposal = .established) := by
  unfold art32CountermeasureTechSupport
  simp only [FactStatus.and_eq_established_iff]

theorem art32_countermeasure_tech_support_negated_iff (f : CountermeasureTechSupportFacts) :
    art32CountermeasureTechSupport.expected f = .negated ↔
      (f.stateSupportsCountermeasureTechDevelopment = .negated ∨
        f.usedForMonitoringBlockingAndDisposal = .negated) := by
  unfold art32CountermeasureTechSupport
  simp only [FactStatus.and_eq_negated_iff]

theorem art32_countermeasure_tech_support_edges :
    art32CountermeasureTechSupport.expected ⟨.established, .established⟩ = .established ∧
    art32CountermeasureTechSupport.expected ⟨.negated, .established⟩ = .negated ∧
    art32CountermeasureTechSupport.expected ⟨.established, .negated⟩ = .negated ∧
    art32CountermeasureTechSupport.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第32条第二款：统筹反制技术措施建设 -/

@[legal_model] structure CountermeasureConstructionFacts where
  /-- 国务院公安部门、金融管理部门、电信主管部门和国家网信部门等。 -/
  isListedDepartment : FactStatus
  /-- 统筹负责本行业领域反制技术措施建设。 -/
  coordinatesCountermeasureConstruction : FactStatus
  /-- 推进涉电信网络诈骗样本信息数据共享。 -/
  promotesSampleInfoDataSharing : FactStatus
  /-- 加强涉诈用户信息交叉核验。 -/
  strengthensCrossVerificationOfSuspectedUsers : FactStatus
  /-- 建立监测识别、动态封堵和处置机制。 -/
  establishesMonitoringBlockingDisposalMechanism : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32CountermeasureConstruction :
    LegalModel (CountermeasureConstructionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 32 "2"
       "国务院公安部门、金融管理部门、电信主管部门和国家网信部门等应当统筹负责本行业领域反制技术措施建设，推进涉电信网络诈骗样本信息数据共享，加强涉诈用户信息交叉核验，建立有关涉诈异常信息、活动的监测识别、动态封堵和处置机制。"
     methods := [.literal]
     conclusion := "属于所列部门 ∧ 统筹负责本行业反制技术措施建设 ∧ 推进样本信息数据共享 ∧ 加强涉诈用户信息交叉核验 ∧ 建立监测识别、动态封堵和处置机制的，第32条第二款要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第32条第二款统筹建设的五要件：“反制技术措施建设”“样本信息数据共享”“涉诈用户信息交叉核验”“监测识别、动态封堵和处置机制”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国务院公安部门、金融管理部门、电信主管部门和国家网信部门等，是否统筹负责本行业反制技术措施建设，是否推进样本信息数据共享，是否加强涉诈用户信息交叉核验，是否建立监测识别、动态封堵和处置机制。"] },
   fun f =>
     ((((f.isListedDepartment.and f.coordinatesCountermeasureConstruction).and
        f.promotesSampleInfoDataSharing).and
       f.strengthensCrossVerificationOfSuspectedUsers).and
      f.establishesMonitoringBlockingDisposalMechanism)⟩

theorem art32_countermeasure_construction_iff (f : CountermeasureConstructionFacts) :
    art32CountermeasureConstruction.expected f = .established ↔
      (f.isListedDepartment = .established ∧
        f.coordinatesCountermeasureConstruction = .established ∧
        f.promotesSampleInfoDataSharing = .established ∧
        f.strengthensCrossVerificationOfSuspectedUsers = .established ∧
        f.establishesMonitoringBlockingDisposalMechanism = .established) := by
  unfold art32CountermeasureConstruction
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art32_countermeasure_construction_negated_iff (f : CountermeasureConstructionFacts) :
    art32CountermeasureConstruction.expected f = .negated ↔
      (f.isListedDepartment = .negated ∨
        f.coordinatesCountermeasureConstruction = .negated ∨
        f.promotesSampleInfoDataSharing = .negated ∨
        f.strengthensCrossVerificationOfSuspectedUsers = .negated ∨
        f.establishesMonitoringBlockingDisposalMechanism = .negated) := by
  unfold art32CountermeasureConstruction
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art32_countermeasure_construction_edges :
    art32CountermeasureConstruction.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art32CountermeasureConstruction.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art32CountermeasureConstruction.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art32CountermeasureConstruction.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art32CountermeasureConstruction.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art32CountermeasureConstruction.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art32CountermeasureConstruction.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 三、第32条第三款：处置告知、申诉与核查后即时解除 -/

@[legal_model] structure NoticeAndAppealFacts where
  /-- 对涉诈异常情形采取限制、暂停服务等处置措施。 -/
  takesRestrictiveMeasures : FactStatus
  /-- 告知处置原因、救济渠道及需要提交的资料等事项。 -/
  informsReasonRemediesAndMaterials : FactStatus
  /-- 作出决定的部门、单位建立完善申诉渠道，及时受理申诉并核查。 -/
  establishesAppealChannelAndHandlesTimely : FactStatus
  /-- 核查通过的，即时解除有关措施。 -/
  liftsMeasuresPromptlyAfterVerificationPassed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32NoticeAndAppeal :
    LegalModel (NoticeAndAppealFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 32 "3"
       "依据本法第十一条、第十二条、第十八条、第二十二条和前款规定，对涉诈异常情形采取限制、暂停服务等处置措施的，应当告知处置原因、救济渠道及需要提交的资料等事项，被处置对象可以向作出决定或者采取措施的部门、单位提出申诉。作出决定的部门、单位应当建立完善申诉渠道，及时受理申诉并核查，核查通过的，应当即时解除有关措施。"
     methods := [.literal]
     conclusion := "采取限制、暂停服务等处置措施 ∧ 告知处置原因、救济渠道及需要提交资料 ∧ 建立完善申诉渠道及时受理核查 ∧ 核查通过即时解除措施的，第32条第三款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第32条第三款告知申诉解除的四要件：“告知处置原因、救济渠道及需要提交的资料”“申诉渠道”“核查通过即时解除”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否对涉诈异常情形采取限制、暂停服务等处置措施，是否告知处置原因、救济渠道及需要提交的资料等事项，是否建立完善申诉渠道及时受理申诉并核查，核查通过是否即时解除有关措施。"] },
   fun f =>
     ((f.takesRestrictiveMeasures.and f.informsReasonRemediesAndMaterials).and
        f.establishesAppealChannelAndHandlesTimely).and
     f.liftsMeasuresPromptlyAfterVerificationPassed⟩

theorem art32_notice_and_appeal_iff (f : NoticeAndAppealFacts) :
    art32NoticeAndAppeal.expected f = .established ↔
      (f.takesRestrictiveMeasures = .established ∧
        f.informsReasonRemediesAndMaterials = .established ∧
        f.establishesAppealChannelAndHandlesTimely = .established ∧
        f.liftsMeasuresPromptlyAfterVerificationPassed = .established) := by
  unfold art32NoticeAndAppeal
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art32_notice_and_appeal_negated_iff (f : NoticeAndAppealFacts) :
    art32NoticeAndAppeal.expected f = .negated ↔
      (f.takesRestrictiveMeasures = .negated ∨
        f.informsReasonRemediesAndMaterials = .negated ∨
        f.establishesAppealChannelAndHandlesTimely = .negated ∨
        f.liftsMeasuresPromptlyAfterVerificationPassed = .negated) := by
  unfold art32NoticeAndAppeal
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art32_notice_and_appeal_edges :
    art32NoticeAndAppeal.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art32NoticeAndAppeal.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art32NoticeAndAppeal.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art32NoticeAndAppeal.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art32NoticeAndAppeal.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art32NoticeAndAppeal.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art32CountermeasureTechSupport.reading.source.provision.article.base,
        art32CountermeasureTechSupport.reading.source.provision.paragraph),
      (art32CountermeasureConstruction.reading.source.provision.article.base,
        art32CountermeasureConstruction.reading.source.provision.paragraph),
      (art32NoticeAndAppeal.reading.source.provision.article.base,
        art32NoticeAndAppeal.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(32, "1"), (32, "2"), (32, "3")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.CountermeasureTech
