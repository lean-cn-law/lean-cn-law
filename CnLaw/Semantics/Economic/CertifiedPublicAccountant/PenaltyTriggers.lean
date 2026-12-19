import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国注册会计师法》第39、40、41、42条 · 法律责任触发、罚款倍数与救济分流

1993年10月31日通过、2014年8月31日修正本（版本键
2014-08-31），全法共46条。原文逐字核对仓库固定镜像的
逐条规范层（CnLawNational.N.Economic.S017）。

本专题只核四条：第39条会计师事务所与注册会计师违反
第二十条、第二十一条规定的警告、没收违法所得、违法
所得一倍以上五倍以下罚款、暂停经营或者执行业务、撤销
或者吊销证书与刑事责任三款；第40条未经批准承办第十四
条业务的责令停止、没收与倍数罚款；第41条行政处罚救济
三款；第42条赔偿责任。既有登记第24条不重证；第41条第2款引文为镜像三句相邻拼接、各句均为镜像子串；第43条
注册审计师资格、第44条外国人考试注册与外国会计师事务
所临时业务、第45条实施条例与第46条施行不在本专题内，
施行条款不另写本地日期比较。

并列行为、并列主体、并列处置逐项独立入参；情节严重、
构成犯罪等附加事实未定时只影响依赖该事实的结论，未定
不塌陷为否定、也不污染无关结论，强三值析取中任一分支
确立时结论即确立。金额以整数分入参：倍数拟定值触发确
立时须落入违法所得一倍以上五倍以下区间、触发否定时只
以零合规，违法所得或者拟定值为负数时该项保留未定且不
污染其他结论，违法所得为零时区间退化为零。多项结论依
次对应各模型结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Economic.CertifiedPublicAccountant.PenaltyTriggers
open CnLaw CnLaw.Organization

/-- 1项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerSingle where
  firstTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 2项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerPair where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 3项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerTriple where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 4项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerQuad where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

/-- 倍数拟定值合规核对：触发确立时拟定值须落入违法所得
一倍以上五倍以下区间，触发否定时只以零合规，违法所得
或者拟定值为负数时保留未定，触发未定时零或者区间内拟
定值保留未定、区间外正拟定值无论触发与否均不合规。 -/
@[legal_auxiliary "倍数拟定值合规核对，供罚款倍数模型使用"]
def multiplierProposalFits (trigger : FactStatus) (gains proposal : Int) :
    FactStatus :=
  if gains < 0 ∨ proposal < 0 then .undetermined
  else match trigger with
    | .established =>
        if gains ≤ proposal ∧ proposal ≤ 5 * gains then .established
        else .negated
    | .negated => if proposal = 0 then .established else .negated
    | .undetermined =>
        if proposal = 0 ∨ (gains ≤ proposal ∧ proposal ≤ 5 * gains)
        then .undetermined else .negated

@[legal_auxiliary "倍数拟定值合规确证条件，供各条刻画证明"]
theorem multiplierProposalFits_established_iff (trigger : FactStatus)
    (gains proposal : Int) :
    multiplierProposalFits trigger gains proposal = .established ↔
      (trigger = .established ∧ 0 ≤ gains ∧ gains ≤ proposal ∧
        proposal ≤ 5 * gains) ∨
        (trigger = .negated ∧ 0 ≤ gains ∧ proposal = 0) := by
  cases trigger <;> simp only [multiplierProposalFits] <;>
    (try split) <;> (try split) <;> simp_all <;> omega

@[legal_auxiliary "倍数拟定值触发未定时零或者区间内拟定值保留未定，供边界核对"]
theorem multiplierProposalFits_undetermined_zero_or_in_band
    (gains proposal : Int) (hg : 0 ≤ gains)
    (h : proposal = 0 ∨ (gains ≤ proposal ∧ proposal ≤ 5 * gains)) :
    multiplierProposalFits .undetermined gains proposal = .undetermined := by
  unfold multiplierProposalFits
  rw [ite_eq_right (by omega : ¬ (gains < 0 ∨ proposal < 0)),
    ite_eq_left h]


@[legal_model] def article39Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → Int → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ 39 "1"
        "会计师事务所违反本法第二十条、第二十一条规定的，由省级以上人民政府财政部门给予警告，没收违法所得，可以并处违法所得一倍以上五倍以下的罚款；情节严重的，并可以由省级以上人民政府财政部门暂停其经营业务或者予以撤销。"
     methods := [.literal]
     conclusion := "会计师事务所违反本法第二十条或者第二十一条规定时，触发由省级以上人民政府财政部门给予警告、没收违法所得与可以并处违法所得一倍以上五倍以下的罚款，拟定罚款额以整数分按违法所得倍数核对；情节严重时另触发并可以由省级以上人民政府财政部门暂停其经营业务或者予以撤销。"
     scopeNote := "只核第39条第1款给予警告、没收违法所得、拟定罚款额合规、暂停经营业务或者予以撤销四项，依次为第一至第四项结论；违反第二十条与违反第二十一条逐项独立入参，情节严重未定时只影响第四项，罚款为违法所得一倍以上五倍以下倍数拟定额合规核对，违法所得或者拟定额为负数时该项保留未定且不污染其他结论，违法所得为零时倍数区间退化为零。"
     externalFacts := ["会计师事务所是否违反本法第二十条规定", "会计师事务所是否违反本法第二十一条规定", "是否情节严重", "违法所得（整数分）", "拟定罚款额（整数分）"] },
   fun violatesArticle20 violatesArticle21 seriousCircumstances illegalGainsFen proposalFen =>
     ⟨(violatesArticle20.or violatesArticle21), (violatesArticle20.or violatesArticle21), multiplierProposalFits (violatesArticle20.or violatesArticle21) illegalGainsFen proposalFen, ((violatesArticle20.or violatesArticle21).and seriousCircumstances)⟩⟩

theorem article39Paragraph1_established :
    (article39Paragraph1.expected .established .established .established 10000 10000).firstTrigger = .established ∧
      (article39Paragraph1.expected .established .established .established 10000 10000).secondTrigger = .established ∧
      (article39Paragraph1.expected .established .established .established 10000 10000).thirdTrigger = .established ∧
      (article39Paragraph1.expected .established .established .established 10000 10000).fourthTrigger = .established := by
  decide

theorem article39Paragraph1_gates :
    (article39Paragraph1.expected .undetermined .undetermined .undetermined 10000 0).firstTrigger = .undetermined ∧
      (article39Paragraph1.expected .undetermined .undetermined .undetermined 10000 0).secondTrigger = .undetermined ∧
      (article39Paragraph1.expected .undetermined .undetermined .undetermined 10000 0).thirdTrigger = .undetermined ∧
      (article39Paragraph1.expected .undetermined .undetermined .undetermined 10000 0).fourthTrigger = .undetermined ∧
      (article39Paragraph1.expected .negated .negated .negated 10000 0).firstTrigger = .negated ∧
      (article39Paragraph1.expected .negated .negated .negated 10000 0).secondTrigger = .negated ∧
      (article39Paragraph1.expected .negated .negated .negated 10000 0).thirdTrigger = .established ∧
      (article39Paragraph1.expected .negated .negated .negated 10000 0).fourthTrigger = .negated := by
  decide

theorem article39Paragraph1_characterization (violatesArticle20 : FactStatus) (violatesArticle21 : FactStatus) (seriousCircumstances : FactStatus) (illegalGainsFen : Int) (proposalFen : Int) :
    ((article39Paragraph1.expected violatesArticle20 violatesArticle21 seriousCircumstances illegalGainsFen proposalFen).firstTrigger = .established ↔
        (violatesArticle20 = .established ∨ violatesArticle21 = .established)) ∧
      ((article39Paragraph1.expected violatesArticle20 violatesArticle21 seriousCircumstances illegalGainsFen proposalFen).secondTrigger = .established ↔
        (violatesArticle20 = .established ∨ violatesArticle21 = .established)) ∧
      ((article39Paragraph1.expected violatesArticle20 violatesArticle21 seriousCircumstances illegalGainsFen proposalFen).thirdTrigger = .established ↔
        (((violatesArticle20 = .established ∨ violatesArticle21 = .established) ∧ 0 ≤ illegalGainsFen ∧ illegalGainsFen ≤ proposalFen ∧ proposalFen ≤ 5 * illegalGainsFen) ∨ ((violatesArticle20.or violatesArticle21) = .negated ∧ 0 ≤ illegalGainsFen ∧ proposalFen = 0))) ∧
      ((article39Paragraph1.expected violatesArticle20 violatesArticle21 seriousCircumstances illegalGainsFen proposalFen).fourthTrigger = .established ↔
        ((violatesArticle20 = .established ∨ violatesArticle21 = .established) ∧ seriousCircumstances = .established)) := by
  simp [article39Paragraph1, factStatus_or_established_iff, factStatus_and_established_iff, multiplierProposalFits_established_iff]

@[legal_model] def article39Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ 39 "2"
        "注册会计师违反本法第二十条、第二十一条规定的，由省级以上人民政府财政部门给予警告；情节严重的，可以由省级以上人民政府财政部门暂停其执行业务或者吊销注册会计师证书。"
     methods := [.literal]
     conclusion := "注册会计师违反本法第二十条或者第二十一条规定时，触发由省级以上人民政府财政部门给予警告；情节严重时另触发可以由省级以上人民政府财政部门暂停其执行业务或者吊销注册会计师证书。"
     scopeNote := "只核第39条第2款给予警告、暂停执行业务或者吊销注册会计师证书两项，依次为第一、第二项结论；违反第二十条与违反第二十一条逐项独立入参，情节严重未定时只影响第二项。"
     externalFacts := ["注册会计师是否违反本法第二十条规定", "注册会计师是否违反本法第二十一条规定", "是否情节严重"] },
   fun violatesArticle20 violatesArticle21 seriousCircumstances =>
     ⟨(violatesArticle20.or violatesArticle21), ((violatesArticle20.or violatesArticle21).and seriousCircumstances)⟩⟩

theorem article39Paragraph2_established :
    (article39Paragraph2.expected .established .established .established).firstTrigger = .established ∧
      (article39Paragraph2.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article39Paragraph2_gates :
    (article39Paragraph2.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article39Paragraph2.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article39Paragraph2.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article39Paragraph2.expected .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article39Paragraph2_characterization (violatesArticle20 : FactStatus) (violatesArticle21 : FactStatus) (seriousCircumstances : FactStatus) :
    ((article39Paragraph2.expected violatesArticle20 violatesArticle21 seriousCircumstances).firstTrigger = .established ↔
        (violatesArticle20 = .established ∨ violatesArticle21 = .established)) ∧
      ((article39Paragraph2.expected violatesArticle20 violatesArticle21 seriousCircumstances).secondTrigger = .established ↔
        ((violatesArticle20 = .established ∨ violatesArticle21 = .established) ∧ seriousCircumstances = .established)) := by
  simp [article39Paragraph2, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article39Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ 39 "3"
        "会计师事务所、注册会计师违反本法第二十条、第二十一条的规定，故意出具虚假的审计报告、验资报告，构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "会计师事务所或者注册会计师违反本法第二十条或者第二十一条的规定，故意出具虚假的审计报告或者验资报告，构成犯罪时，触发依法追究刑事责任。"
     scopeNote := "只核第39条第3款依法追究刑事责任一项触发；会计师事务所与注册会计师两类主体、违反第二十条与第二十一条、故意出具虚假审计报告与虚假验资报告逐项独立入参，构成犯罪未定时保留未定，罪名与刑罚不在本结论内。"
     externalFacts := ["主体是否为会计师事务所", "主体是否为注册会计师", "是否违反本法第二十条规定", "是否违反本法第二十一条规定", "是否故意出具虚假的审计报告", "是否故意出具虚假的验资报告", "是否构成犯罪"] },
   fun isAccountingFirm isCertifiedPublicAccountant violatesArticle20 violatesArticle21 intentionallyIssuesFalseAuditReport intentionallyIssuesFalseCapitalVerificationReport constitutesCrime =>
     ⟨((((isAccountingFirm.or isCertifiedPublicAccountant).and (violatesArticle20.or violatesArticle21)).and (intentionallyIssuesFalseAuditReport.or intentionallyIssuesFalseCapitalVerificationReport)).and constitutesCrime)⟩⟩

theorem article39Paragraph3_established :
    (article39Paragraph3.expected .established .established .established .established .established .established .established).firstTrigger = .established := by
  decide

theorem article39Paragraph3_gates :
    (article39Paragraph3.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article39Paragraph3.expected .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article39Paragraph3_characterization (isAccountingFirm : FactStatus) (isCertifiedPublicAccountant : FactStatus) (violatesArticle20 : FactStatus) (violatesArticle21 : FactStatus) (intentionallyIssuesFalseAuditReport : FactStatus) (intentionallyIssuesFalseCapitalVerificationReport : FactStatus) (constitutesCrime : FactStatus) :
    ((article39Paragraph3.expected isAccountingFirm isCertifiedPublicAccountant violatesArticle20 violatesArticle21 intentionallyIssuesFalseAuditReport intentionallyIssuesFalseCapitalVerificationReport constitutesCrime).firstTrigger = .established ↔
        ((((isAccountingFirm = .established ∨ isCertifiedPublicAccountant = .established) ∧ (violatesArticle20 = .established ∨ violatesArticle21 = .established)) ∧ (intentionallyIssuesFalseAuditReport = .established ∨ intentionallyIssuesFalseCapitalVerificationReport = .established)) ∧ constitutesCrime = .established)) := by
  simp [article39Paragraph3, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article40 :
    LegalModel (FactStatus → FactStatus → Int → Int → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ 40 "1"
        "对未经批准承办本法第十四条规定的注册会计师业务的单位，由省级以上人民政府财政部门责令其停止违法活动，没收违法所得，可以并处违法所得一倍以上五倍以下的罚款。"
     methods := [.literal]
     conclusion := "未经批准承办本法第十四条规定的注册会计师业务的单位，触发由省级以上人民政府财政部门责令其停止违法活动、没收违法所得与可以并处违法所得一倍以上五倍以下的罚款，拟定罚款额以整数分按违法所得倍数核对。"
     scopeNote := "只核第40条责令停止违法活动、没收违法所得、拟定罚款额合规三项，依次为第一至第三项结论；未经批准与承办第十四条规定的注册会计师业务逐项独立入参，罚款为违法所得一倍以上五倍以下倍数拟定额合规核对，违法所得或者拟定额为负数时该项保留未定且不污染其他结论，违法所得为零时倍数区间退化为零。"
     externalFacts := ["是否未经批准", "是否承办本法第十四条规定的注册会计师业务", "违法所得（整数分）", "拟定罚款额（整数分）"] },
   fun withoutApproval undertakesArticle14Business illegalGainsFen proposalFen =>
     ⟨(withoutApproval.and undertakesArticle14Business), (withoutApproval.and undertakesArticle14Business), multiplierProposalFits (withoutApproval.and undertakesArticle14Business) illegalGainsFen proposalFen⟩⟩

theorem article40_established :
    (article40.expected .established .established 10000 50000).firstTrigger = .established ∧
      (article40.expected .established .established 10000 50000).secondTrigger = .established ∧
      (article40.expected .established .established 10000 50000).thirdTrigger = .established := by
  decide

theorem article40_gates :
    (article40.expected .undetermined .undetermined 10000 0).firstTrigger = .undetermined ∧
      (article40.expected .undetermined .undetermined 10000 0).secondTrigger = .undetermined ∧
      (article40.expected .undetermined .undetermined 10000 0).thirdTrigger = .undetermined ∧
      (article40.expected .negated .negated 10000 0).firstTrigger = .negated ∧
      (article40.expected .negated .negated 10000 0).secondTrigger = .negated ∧
      (article40.expected .negated .negated 10000 0).thirdTrigger = .established := by
  decide

theorem article40_characterization (withoutApproval : FactStatus) (undertakesArticle14Business : FactStatus) (illegalGainsFen : Int) (proposalFen : Int) :
    ((article40.expected withoutApproval undertakesArticle14Business illegalGainsFen proposalFen).firstTrigger = .established ↔
        (withoutApproval = .established ∧ undertakesArticle14Business = .established)) ∧
      ((article40.expected withoutApproval undertakesArticle14Business illegalGainsFen proposalFen).secondTrigger = .established ↔
        (withoutApproval = .established ∧ undertakesArticle14Business = .established)) ∧
      ((article40.expected withoutApproval undertakesArticle14Business illegalGainsFen proposalFen).thirdTrigger = .established ↔
        (((withoutApproval = .established ∧ undertakesArticle14Business = .established) ∧ 0 ≤ illegalGainsFen ∧ illegalGainsFen ≤ proposalFen ∧ proposalFen ≤ 5 * illegalGainsFen) ∨ ((withoutApproval.and undertakesArticle14Business) = .negated ∧ 0 ≤ illegalGainsFen ∧ proposalFen = 0))) := by
  simp [article40, factStatus_and_established_iff, multiplierProposalFits_established_iff]

@[legal_model] def article41Paragraph1 :
    LegalModel (FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ 41 "1"
        "当事人对行政处罚决定不服的，可以在接到处罚通知之日起十五日内向作出处罚决定的机关的上一级机关申请复议；当事人也可以在接到处罚决定通知之日起十五日内直接向人民法院起诉。"
     methods := [.literal]
     conclusion := "当事人对行政处罚决定不服时，触发可以在接到处罚通知之日起十五日内向作出处罚决定的机关的上一级机关申请复议，与可以在接到处罚决定通知之日起十五日内直接向人民法院起诉两项救济路径。"
     scopeNote := "只核第41条第1款申请复议、直接向人民法院起诉两项救济触发，依次为第一、第二项结论；十五日期限的起算与届满不在本结论内，期限计算另行核对。"
     externalFacts := ["当事人是否对行政处罚决定不服"] },
   fun dissatisfiedWithPenaltyDecision =>
     ⟨dissatisfiedWithPenaltyDecision, dissatisfiedWithPenaltyDecision⟩⟩

theorem article41Paragraph1_established :
    (article41Paragraph1.expected .established).firstTrigger = .established ∧
      (article41Paragraph1.expected .established).secondTrigger = .established := by
  decide

theorem article41Paragraph1_gates :
    (article41Paragraph1.expected .undetermined).firstTrigger = .undetermined ∧
      (article41Paragraph1.expected .undetermined).secondTrigger = .undetermined ∧
      (article41Paragraph1.expected .negated).firstTrigger = .negated ∧
      (article41Paragraph1.expected .negated).secondTrigger = .negated := by
  decide

theorem article41Paragraph1_characterization (dissatisfiedWithPenaltyDecision : FactStatus) :
    ((article41Paragraph1.expected dissatisfiedWithPenaltyDecision).firstTrigger = .established ↔
        dissatisfiedWithPenaltyDecision = .established) ∧
      ((article41Paragraph1.expected dissatisfiedWithPenaltyDecision).secondTrigger = .established ↔
        dissatisfiedWithPenaltyDecision = .established) := by
  simp [article41Paragraph1]

@[legal_model] def article41Paragraph2 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ 41 "2"
        "复议机关应当在接到复议申请之日起六十日内作出复议决定。当事人对复议决定不服的，可以在接到复议决定之日起十五日内向人民法院起诉。复议机关逾期不作出复议决定的，当事人可以在复议期满之日起十五日内向人民法院起诉。"
     methods := [.literal]
     conclusion := "当事人对复议决定不服时，触发可以在接到复议决定之日起十五日内向人民法院起诉；复议机关逾期不作出复议决定时，另触发当事人可以在复议期满之日起十五日内向人民法院起诉。"
     scopeNote := "只核第41条第2款对复议决定不服起诉、复议机关逾期不作出决定起诉两项救济触发，依次为第一、第二项结论；六十日复议期限与十五日起诉期限的起算与届满不在本结论内，两项事实逐项独立入参、互不污染。"
     externalFacts := ["当事人是否对复议决定不服", "复议机关是否逾期不作出复议决定"] },
   fun dissatisfiedWithReconsiderationDecision reconsiderationOverdueWithoutDecision =>
     ⟨dissatisfiedWithReconsiderationDecision, reconsiderationOverdueWithoutDecision⟩⟩

theorem article41Paragraph2_established :
    (article41Paragraph2.expected .established .established).firstTrigger = .established ∧
      (article41Paragraph2.expected .established .established).secondTrigger = .established := by
  decide

theorem article41Paragraph2_gates :
    (article41Paragraph2.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article41Paragraph2.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article41Paragraph2.expected .negated .negated).firstTrigger = .negated ∧
      (article41Paragraph2.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article41Paragraph2_characterization (dissatisfiedWithReconsiderationDecision : FactStatus) (reconsiderationOverdueWithoutDecision : FactStatus) :
    ((article41Paragraph2.expected dissatisfiedWithReconsiderationDecision reconsiderationOverdueWithoutDecision).firstTrigger = .established ↔
        dissatisfiedWithReconsiderationDecision = .established) ∧
      ((article41Paragraph2.expected dissatisfiedWithReconsiderationDecision reconsiderationOverdueWithoutDecision).secondTrigger = .established ↔
        reconsiderationOverdueWithoutDecision = .established) := by
  simp [article41Paragraph2]

@[legal_model] def article41Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ 41 "3"
        "当事人逾期不申请复议，也不向人民法院起诉，又不履行处罚决定的，作出处罚决定的机关可以申请人民法院强制执行。"
     methods := [.literal]
     conclusion := "当事人逾期不申请复议，也不向人民法院起诉，又不履行处罚决定时，触发作出处罚决定的机关可以申请人民法院强制执行。"
     scopeNote := "只核第41条第3款申请人民法院强制执行一项触发；逾期不申请复议、逾期不向人民法院起诉、不履行处罚决定三项事实逐项独立入参，任一未定时保留未定。"
     externalFacts := ["当事人是否逾期不申请复议", "当事人是否逾期不向人民法院起诉", "当事人是否不履行处罚决定"] },
   fun overdueNoReconsiderationApplication overdueNoLawsuit failsToPerformPenaltyDecision =>
     ⟨((overdueNoReconsiderationApplication.and overdueNoLawsuit).and failsToPerformPenaltyDecision)⟩⟩

theorem article41Paragraph3_established :
    (article41Paragraph3.expected .established .established .established).firstTrigger = .established := by
  decide

theorem article41Paragraph3_gates :
    (article41Paragraph3.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article41Paragraph3.expected .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article41Paragraph3_characterization (overdueNoReconsiderationApplication : FactStatus) (overdueNoLawsuit : FactStatus) (failsToPerformPenaltyDecision : FactStatus) :
    ((article41Paragraph3.expected overdueNoReconsiderationApplication overdueNoLawsuit failsToPerformPenaltyDecision).firstTrigger = .established ↔
        ((overdueNoReconsiderationApplication = .established ∧ overdueNoLawsuit = .established) ∧ failsToPerformPenaltyDecision = .established)) := by
  simp [article41Paragraph3, factStatus_and_established_iff]

@[legal_model] def article42 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ 42 "1"
        "会计师事务所违反本法规定，给委托人、其他利害关系人造成损失的，应当依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "会计师事务所违反本法规定，给委托人或者其他利害关系人造成损失时，触发应当依法承担赔偿责任。"
     scopeNote := "只核第42条依法承担赔偿责任一项触发；给委托人造成损失与给其他利害关系人造成损失逐项独立入参，赔偿数额条文未定不在本结论内。"
     externalFacts := ["会计师事务所是否违反本法规定", "是否给委托人造成损失", "是否给其他利害关系人造成损失"] },
   fun firmViolatesThisLaw causesLossToClient causesLossToOtherInterestedParty =>
     ⟨(firmViolatesThisLaw.and (causesLossToClient.or causesLossToOtherInterestedParty))⟩⟩

theorem article42_established :
    (article42.expected .established .established .established).firstTrigger = .established := by
  decide

theorem article42_gates :
    (article42.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article42.expected .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article42_characterization (firmViolatesThisLaw : FactStatus) (causesLossToClient : FactStatus) (causesLossToOtherInterestedParty : FactStatus) :
    ((article42.expected firmViolatesThisLaw causesLossToClient causesLossToOtherInterestedParty).firstTrigger = .established ↔
        (firmViolatesThisLaw = .established ∧ (causesLossToClient = .established ∨ causesLossToOtherInterestedParty = .established))) := by
  simp [article42, factStatus_or_established_iff, factStatus_and_established_iff]

end CnLaw.Semantics.Economic.CertifiedPublicAccountant.PenaltyTriggers
