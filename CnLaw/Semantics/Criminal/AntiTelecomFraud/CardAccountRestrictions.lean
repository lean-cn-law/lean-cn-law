import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第三十一条：禁止非法买卖出租出借卡账户账号、信用记录限制措施与申诉救济

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第三十一条：

任何单位和个人不得非法买卖、出租、出借电话卡、物联网卡、电信线路、短信端口、银行账户、支付账户、互联网账号等，不得提供实名核验帮助；不得假冒他人身份或者虚构代理关系开立上述卡、账户、账号等。

对经设区的市级以上公安机关认定的实施前款行为的单位、个人和相关组织者，以及因从事电信网络诈骗活动或者关联犯罪受过刑事处罚的人员，可以按照国家有关规定记入信用记录，采取限制其有关卡、账户、账号等功能和停止非柜面业务、暂停新业务、限制入网等措施。对上述认定和措施有异议的，可以提出申诉，有关部门应当建立健全申诉渠道、信用修复和救济制度。具体办法由国务院公安部门会同有关主管部门规定。

第一款核对是否发生禁止行为。第二款分别核对对象事由、报审记录、实际措施、申诉资格与制度履行。
《电信网络诈骗及其关联违法犯罪联合惩戒办法》仅用于对照第9、11、13、14条的场景。
本模块不计算该办法的数量门槛、惩戒级别、期限、解除程序或其他申诉路径。
“电话卡、物联网卡、电信线路、短信端口、银行账户、支付账户、互联网账号等”“实名核验帮助”“假冒他人身份或者虚构代理关系”“设区的市级以上公安机关”“信用记录”“申诉渠道、信用修复和救济制度”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.CardAccountRestrictions

open CnLaw CnLaw.Organization

/-! ## 一、第31条第一款：禁止非法买卖出租出借卡账户账号等 -/

@[legal_model] structure ProhibitedCardAccountActsFacts where
  /-- 任何单位和个人。 -/
  isUnitOrIndividual : FactStatus
  /-- 非法买卖、出租、出借电话卡、物联网卡、电信线路、短信端口、银行账户、支付账户、互联网账号等。 -/
  illegalTradingRentingLendingCardsOrAccounts : FactStatus
  /-- 提供实名核验帮助。 -/
  providesRealNameVerificationHelp : FactStatus
  /-- 假冒他人身份或者虚构代理关系开立上述卡、账户、账号等。 -/
  impersonatesOrFabricatesAgency : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31ProhibitedCardAccountActs :
    LegalModel (ProhibitedCardAccountActsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 31 "1"
       "任何单位和个人不得非法买卖、出租、出借电话卡、物联网卡、电信线路、短信端口、银行账户、支付账户、互联网账号等，不得提供实名核验帮助；不得假冒他人身份或者虚构代理关系开立上述卡、账户、账号等。"
     methods := [.literal]
     conclusion := "任何单位和个人 ∧ （非法买卖出租出借卡账户账号等 ∨ 提供实名核验帮助 ∨ 假冒他人身份或者虚构代理关系开立）的，属于第31条第一款禁止的行为。"
     scopeNote := "只核第31条第一款禁止行为的三类择一：“电话卡、物联网卡、电信线路、短信端口、银行账户、支付账户、互联网账号等”“实名核验帮助”“假冒他人身份或者虚构代理关系”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否任何单位和个人，是否非法买卖、出租、出借相关卡、线路、端口、账户、账号等，是否提供实名核验帮助，是否假冒他人身份或者虚构代理关系开立。"] },
   fun f =>
     f.isUnitOrIndividual.and
       ((f.illegalTradingRentingLendingCardsOrAccounts.or
         f.providesRealNameVerificationHelp).or f.impersonatesOrFabricatesAgency)⟩

theorem art31_prohibited_card_account_acts_iff (f : ProhibitedCardAccountActsFacts) :
    art31ProhibitedCardAccountActs.expected f = .established ↔
      (f.isUnitOrIndividual = .established ∧
        (f.illegalTradingRentingLendingCardsOrAccounts = .established ∨
          f.providesRealNameVerificationHelp = .established ∨
          f.impersonatesOrFabricatesAgency = .established)) := by
  unfold art31ProhibitedCardAccountActs
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art31_prohibited_card_account_acts_negated_iff (f : ProhibitedCardAccountActsFacts) :
    art31ProhibitedCardAccountActs.expected f = .negated ↔
      (f.isUnitOrIndividual = .negated ∨
        (f.illegalTradingRentingLendingCardsOrAccounts = .negated ∧
          f.providesRealNameVerificationHelp = .negated ∧
          f.impersonatesOrFabricatesAgency = .negated)) := by
  unfold art31ProhibitedCardAccountActs
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art31_prohibited_card_account_acts_edges :
    art31ProhibitedCardAccountActs.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art31ProhibitedCardAccountActs.expected ⟨.established, .negated, .established, .negated⟩ = .established ∧
    art31ProhibitedCardAccountActs.expected ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art31ProhibitedCardAccountActs.expected ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    art31ProhibitedCardAccountActs.expected ⟨.negated, .established, .negated, .negated⟩ = .negated ∧
    art31ProhibitedCardAccountActs.expected ⟨.established, .undetermined, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第二款的两种对象事由 -/

@[legal_model] structure SubjectFacts where
  /-- 同一对象的第一款行为事实。 -/
  acts : ProhibitedCardAccountActsFacts
  /-- 系组织实施前款行为的相关组织者。 -/
  relatedOrganizer : FactStatus
  /-- 经设区的市级以上公安机关认定为前项行为实施者或相关组织者。 -/
  identifiedForConductOrOrganization : FactStatus
  /-- 属于因从事电信网络诈骗活动或者关联犯罪受过刑事处罚的人员。 -/
  criminalPenaltyForFraudOrRelatedCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31RecognizedSubject :
    LegalModel (SubjectFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 31 "2"
       "对经设区的市级以上公安机关认定的实施前款行为的单位、个人和相关组织者，以及因从事电信网络诈骗活动或者关联犯罪受过刑事处罚的人员，可以按照国家有关规定记入信用记录，采取限制其有关卡、账户、账号等功能和停止非柜面业务、暂停新业务、限制入网等措施。"
     methods := [.literal]
     conclusion := "第一款行为实施者或相关组织者，经设区的市级以上公安机关认定，符合第一类事由。"
     scopeNote := "这里只问第一类。直接引用第一款行为判断，相关组织者可单独满足角色条件。"
     supporting := [{ source := art31ProhibitedCardAccountActs.reading.source, role := .relatedProvision,
                      scopeNote := "第二款所指前款行为。" }]
     externalFacts := ["第一款事实、组织者角色、公安机关的对应认定。"] },
   fun f => f.identifiedForConductOrOrganization.and ((art31ProhibitedCardAccountActs.expected f.acts).or f.relatedOrganizer)⟩

theorem art31_recognized_subject_iff (f : SubjectFacts) :
    art31RecognizedSubject.expected f = .established ↔
      f.identifiedForConductOrOrganization = .established ∧
      (art31ProhibitedCardAccountActs.expected f.acts = .established ∨ f.relatedOrganizer = .established) := by
  unfold art31RecognizedSubject
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art31_recognized_subject_negated_iff (f : SubjectFacts) :
    art31RecognizedSubject.expected f = .negated ↔
      f.identifiedForConductOrOrganization = .negated ∨
      (art31ProhibitedCardAccountActs.expected f.acts = .negated ∧ f.relatedOrganizer = .negated) := by
  unfold art31RecognizedSubject
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art31_recognized_subject_edges :
    art31RecognizedSubject.expected ⟨⟨.established, .established, .negated, .negated⟩, .negated, .established, .negated⟩ = .established ∧
    art31RecognizedSubject.expected ⟨⟨.established, .negated, .negated, .negated⟩, .established, .established, .negated⟩ = .established ∧
    art31RecognizedSubject.expected ⟨⟨.established, .established, .negated, .negated⟩, .negated, .negated, .negated⟩ = .negated ∧
    art31RecognizedSubject.expected ⟨⟨.established, .established, .negated, .negated⟩, .negated, .undetermined, .negated⟩ = .undetermined ∧
    art31RecognizedSubject.expected ⟨⟨.established, .negated, .negated, .negated⟩, .negated, .established, .established⟩ = .negated ∧
    art31RecognizedSubject.expected ⟨⟨.established, .negated, .negated, .negated⟩, .negated, .established, .negated⟩ = .negated ∧
    art31RecognizedSubject.expected ⟨⟨.established, .negated, .negated, .negated⟩, .undetermined, .established, .negated⟩ = .undetermined := by decide

@[legal_model] def art31SubjectScope :
    LegalModel (SubjectFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 31 "2"
       "对经设区的市级以上公安机关认定的实施前款行为的单位、个人和相关组织者，以及因从事电信网络诈骗活动或者关联犯罪受过刑事处罚的人员，可以按照国家有关规定记入信用记录，采取限制其有关卡、账户、账号等功能和停止非柜面业务、暂停新业务、限制入网等措施。"
     methods := [.literal]
     conclusion := "两类事由之一成立即进入本款可依法记入信用记录、采取措施的对象范围。"
     scopeNote := "受过刑事处罚一类无需再证明第一类事由。符合对象范围不代表已完成报审、可以省略程序或措施已落实。"
     externalFacts := ["第一类事由及指定犯罪的刑事处罚事实。"] },
   fun f => (art31RecognizedSubject.expected f).or f.criminalPenaltyForFraudOrRelatedCrime⟩

theorem art31_subject_scope_iff (f : SubjectFacts) :
    art31SubjectScope.expected f = .established ↔
      art31RecognizedSubject.expected f = .established ∨
      f.criminalPenaltyForFraudOrRelatedCrime = .established := by
  unfold art31SubjectScope
  simp only [FactStatus.or_eq_established_iff]

theorem art31_subject_scope_negated_iff (f : SubjectFacts) :
    art31SubjectScope.expected f = .negated ↔
      art31RecognizedSubject.expected f = .negated ∧
      f.criminalPenaltyForFraudOrRelatedCrime = .negated := by
  unfold art31SubjectScope
  simp only [FactStatus.or_eq_negated_iff]

theorem art31_subject_scope_edges :
    art31SubjectScope.expected ⟨⟨.established, .established, .negated, .negated⟩, .negated, .established, .negated⟩ = .established ∧
    art31SubjectScope.expected ⟨⟨.established, .negated, .negated, .negated⟩, .established, .established, .negated⟩ = .established ∧
    art31SubjectScope.expected ⟨⟨.established, .negated, .negated, .negated⟩, .negated, .negated, .established⟩ = .established ∧
    art31SubjectScope.expected ⟨⟨.established, .established, .negated, .negated⟩, .negated, .negated, .established⟩ = .established ∧
    art31SubjectScope.expected ⟨⟨.established, .established, .negated, .negated⟩, .negated, .negated, .negated⟩ = .negated ∧
    art31SubjectScope.expected ⟨⟨.established, .negated, .negated, .negated⟩, .negated, .negated, .undetermined⟩ = .undetermined ∧
    art31SubjectScope.expected ⟨⟨.established, .established, .negated, .negated⟩, .negated, .undetermined, .negated⟩ = .undetermined ∧
    art31SubjectScope.expected ⟨⟨.established, .established, .negated, .negated⟩, .negated, .established, .established⟩ = .established := by decide

theorem art31_penalty_sufficient_for_scope (f : SubjectFacts)
    (h : f.criminalPenaltyForFraudOrRelatedCrime = .established) :
    art31SubjectScope.expected f = .established :=
  (art31_subject_scope_iff f).mpr (.inr h)

/-! ## 三、另行记录报审与实施，不作完整惩戒程序判断 -/

@[legal_model] structure ImplementationFacts where
  /-- 已依法呈报有关公安机关审核。 -/
  submittedForReview : FactStatus
  /-- 有权公安机关已经审核认定。 -/
  approvedByCompetentAuthority : FactStatus
  /-- 有无在实施前书面告知，单列以供对照办法第13条。 -/
  writtenNoticeBeforeMeasures : FactStatus
  /-- 已经记入信用记录。 -/
  creditRecorded : FactStatus
  /-- 已经采取限制等措施。 -/
  restrictionsApplied : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31ReportAndApproval :
    LegalModel (ImplementationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 31 "2"
       "对经设区的市级以上公安机关认定的实施前款行为的单位、个人和相关组织者，以及因从事电信网络诈骗活动或者关联犯罪受过刑事处罚的人员，可以按照国家有关规定记入信用记录，采取限制其有关卡、账户、账号等功能和停止非柜面业务、暂停新业务、限制入网等措施。"
     methods := [.systematic]
     conclusion := "报审记录显示已经呈报且获审核认定。"
     scopeNote := "按国家有关规定报审的记录核对，参照联合惩戒办法第11条。该记录不涵盖全部移送程序或事前告知。"
     assumptions := ["为区分实体事由与程序，把呈报和获认定两个事实作为独立观察项。"]
     externalFacts := ["实际呈报和相应审核认定。"] },
   fun f => f.submittedForReview.and f.approvedByCompetentAuthority⟩

theorem art31_report_and_approval_iff (f : ImplementationFacts) :
    art31ReportAndApproval.expected f = .established ↔
      f.submittedForReview = .established ∧
      f.approvedByCompetentAuthority = .established := by
  unfold art31ReportAndApproval
  simp only [FactStatus.and_eq_established_iff]

theorem art31_report_and_approval_negated_iff (f : ImplementationFacts) :
    art31ReportAndApproval.expected f = .negated ↔
      f.submittedForReview = .negated ∨
      f.approvedByCompetentAuthority = .negated := by
  unfold art31ReportAndApproval
  simp only [FactStatus.and_eq_negated_iff]

theorem art31_report_and_approval_edges :
    art31ReportAndApproval.expected ⟨.established, .established, .negated, .negated, .negated⟩ = .established ∧
    art31ReportAndApproval.expected ⟨.established, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art31ReportAndApproval.expected ⟨.established, .undetermined, .negated, .negated, .negated⟩ = .undetermined ∧
    art31ReportAndApproval.expected ⟨.negated, .established, .established, .negated, .established⟩ = .negated ∧
    art31ReportAndApproval.expected ⟨.established, .established, .established, .undetermined, .established⟩ = .established ∧
    art31ReportAndApproval.expected ⟨.negated, .negated, .established, .established, .established⟩ = .negated := by decide

@[legal_model] def art31MeasuresObserved :
    LegalModel (ImplementationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 31 "2"
       "对经设区的市级以上公安机关认定的实施前款行为的单位、个人和相关组织者，以及因从事电信网络诈骗活动或者关联犯罪受过刑事处罚的人员，可以按照国家有关规定记入信用记录，采取限制其有关卡、账户、账号等功能和停止非柜面业务、暂停新业务、限制入网等措施。"
     methods := [.literal]
     conclusion := "已经记入信用记录或已经采取限制等措施，表示至少一类措施发生。"
     scopeNote := "分别保留两类实际记录。这个汇总不判断是否需要同时实施、是否告知或措施是否合法。"
     externalFacts := ["信用记录和限制等措施各自的实际情况。"] },
   fun f => f.creditRecorded.or f.restrictionsApplied⟩

theorem art31_measures_observed_iff (f : ImplementationFacts) :
    art31MeasuresObserved.expected f = .established ↔
      f.creditRecorded = .established ∨
      f.restrictionsApplied = .established := by
  unfold art31MeasuresObserved
  simp only [FactStatus.or_eq_established_iff]

theorem art31_measures_observed_negated_iff (f : ImplementationFacts) :
    art31MeasuresObserved.expected f = .negated ↔
      f.creditRecorded = .negated ∧
      f.restrictionsApplied = .negated := by
  unfold art31MeasuresObserved
  simp only [FactStatus.or_eq_negated_iff]

theorem art31_measures_observed_edges :
    art31MeasuresObserved.expected ⟨.established, .established, .established, .negated, .negated⟩ = .negated ∧
    art31MeasuresObserved.expected ⟨.established, .established, .negated, .established, .negated⟩ = .established ∧
    art31MeasuresObserved.expected ⟨.established, .established, .negated, .negated, .established⟩ = .established ∧
    art31MeasuresObserved.expected ⟨.established, .established, .established, .undetermined, .negated⟩ = .undetermined ∧
    art31MeasuresObserved.expected ⟨.negated, .negated, .negated, .established, .established⟩ = .established ∧
    art31MeasuresObserved.expected ⟨.established, .established, .undetermined, .established, .established⟩ = .established := by decide

-- 参照办法第9、11、13条，改变事由不会补足报审，报审也不能证明已告知或已实施。
theorem art31_distinct_grounds_pending_review :
    let a : SubjectFacts := ⟨⟨.established, .established, .negated, .negated⟩, .negated, .established, .negated⟩
    let b : SubjectFacts := ⟨⟨.established, .negated, .negated, .negated⟩, .negated, .negated, .established⟩
    let pending : ImplementationFacts := ⟨.established, .undetermined, .negated, .negated, .negated⟩
    let approved := { pending with approvedByCompetentAuthority := .established }
    art31RecognizedSubject.expected a = .established ∧
    art31RecognizedSubject.expected b = .negated ∧
    art31SubjectScope.expected a = .established ∧ art31SubjectScope.expected b = .established ∧
    art31ReportAndApproval.expected pending = .undetermined ∧
    art31ReportAndApproval.expected approved = .established ∧
    approved.writtenNoticeBeforeMeasures = .negated ∧
    art31MeasuresObserved.expected approved = .negated := by decide

/-! ## 四、申诉资格、权利行使和救济制度 -/

@[legal_model] structure RemedyFacts where
  /-- 对上述认定有异议。 -/
  objectsToIdentification : FactStatus
  /-- 对上述措施有异议。 -/
  objectsToMeasures : FactStatus
  /-- 本人是否已提出申诉。 -/
  appealFiled : FactStatus
  /-- 部门已建立健全申诉渠道且渠道畅通。 -/
  channelAvailable : FactStatus
  /-- 已建立健全信用修复制度。 -/
  creditRepairSystem : FactStatus
  /-- 已建立健全救济制度。 -/
  remediesSystem : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31AppealRight :
    LegalModel (RemedyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 31 "2"
       "对上述认定和措施有异议的，可以提出申诉，有关部门应当建立健全申诉渠道、信用修复和救济制度。具体办法由国务院公安部门会同有关主管部门规定。"
     methods := [.literal]
     conclusion := "对上述认定或措施有异议即可提出申诉。"
     scopeNote := "不以本人实际申诉或部门履行为条件。不判断办法中措施到期未解除的另一路径。"
     assumptions := ["认定和措施列举异议对象，对其中任一项有异议即可。"]
     externalFacts := ["对认定及措施本身是否有异议。"] },
   fun f => f.objectsToIdentification.or f.objectsToMeasures⟩

theorem art31_appeal_right_iff (f : RemedyFacts) :
    art31AppealRight.expected f = .established ↔
      f.objectsToIdentification = .established ∨
      f.objectsToMeasures = .established := by
  unfold art31AppealRight
  simp only [FactStatus.or_eq_established_iff]

theorem art31_appeal_right_negated_iff (f : RemedyFacts) :
    art31AppealRight.expected f = .negated ↔
      f.objectsToIdentification = .negated ∧
      f.objectsToMeasures = .negated := by
  unfold art31AppealRight
  simp only [FactStatus.or_eq_negated_iff]

theorem art31_appeal_right_edges :
    art31AppealRight.expected ⟨.established, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art31AppealRight.expected ⟨.negated, .established, .negated, .negated, .negated, .negated⟩ = .established ∧
    art31AppealRight.expected ⟨.established, .negated, .established, .negated, .negated, .negated⟩ = .established ∧
    art31AppealRight.expected ⟨.established, .negated, .negated, .established, .established, .established⟩ = .established ∧
    art31AppealRight.expected ⟨.negated, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art31AppealRight.expected ⟨.undetermined, .negated, .established, .negated, .negated, .negated⟩ = .undetermined := by decide

@[legal_model] def art31RemedySystem :
    LegalModel (RemedyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 31 "2"
       "对上述认定和措施有异议的，可以提出申诉，有关部门应当建立健全申诉渠道、信用修复和救济制度。具体办法由国务院公安部门会同有关主管部门规定。"
     methods := [.literal]
     conclusion := "有关部门建立健全申诉渠道、信用修复和救济制度三个方面均落实。"
     scopeNote := "独立核查部门履行。任一项缺失不消灭当事人的申诉资格。"
     externalFacts := ["渠道是否可用和两项制度建设情况。"] },
   fun f => f.channelAvailable.and (f.creditRepairSystem.and f.remediesSystem)⟩

theorem art31_remedy_system_iff (f : RemedyFacts) :
    art31RemedySystem.expected f = .established ↔
      f.channelAvailable = .established ∧
      (f.creditRepairSystem = .established ∧ f.remediesSystem = .established) := by
  unfold art31RemedySystem
  simp only [FactStatus.and_eq_established_iff]

theorem art31_remedy_system_negated_iff (f : RemedyFacts) :
    art31RemedySystem.expected f = .negated ↔
      f.channelAvailable = .negated ∨
      (f.creditRepairSystem = .negated ∨ f.remediesSystem = .negated) := by
  unfold art31RemedySystem
  simp only [FactStatus.and_eq_negated_iff]

theorem art31_remedy_system_edges :
    art31RemedySystem.expected ⟨.established, .negated, .negated, .established, .established, .established⟩ = .established ∧
    art31RemedySystem.expected ⟨.negated, .negated, .negated, .negated, .established, .established⟩ = .negated ∧
    art31RemedySystem.expected ⟨.established, .negated, .established, .negated, .established, .established⟩ = .negated ∧
    art31RemedySystem.expected ⟨.negated, .established, .negated, .undetermined, .established, .established⟩ = .undetermined ∧
    art31RemedySystem.expected ⟨.established, .negated, .negated, .established, .negated, .established⟩ = .negated ∧
    art31RemedySystem.expected ⟨.negated, .negated, .negated, .established, .established, .negated⟩ = .negated := by decide

theorem art31_appeal_independent (f : RemedyFacts) (filed channel repair remedy : FactStatus) :
    art31AppealRight.expected { f with
      appealFiled := filed
      channelAvailable := channel
      creditRepairSystem := repair
      remediesSystem := remedy } =
    art31AppealRight.expected f := rfl

example :
    [art31ProhibitedCardAccountActs.reading.source,
     art31RecognizedSubject.reading.source,
     art31SubjectScope.reading.source,
     art31ReportAndApproval.reading.source,
     art31MeasuresObserved.reading.source,
     art31AppealRight.reading.source,
     art31RemedySystem.reading.source].map
      (fun r => (r.provision.article.base, r.provision.paragraph)) =
    [(31, "1"), (31, "2"), (31, "2"), (31, "2"), (31, "2"), (31, "2"), (31, "2")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.CardAccountRestrictions
