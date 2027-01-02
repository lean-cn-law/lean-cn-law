import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 行刑移送双规定与反向衔接：2020 国务院令第 730 号 × 2021 高检发释字〔2021〕4 号

主法源：
1. 《行政执法机关移送涉嫌犯罪案件的规定》（2001-07-09 国务院令第 310 号公布，
   2020-08-07 国务院令第 730 号修订施行；待登记标识 `sc_decree_730_2020`，版本键 `"2020-08-07"`）。
   官方原文：`https://www.gov.cn/zhengce/zhengceku/2020-08/14/content_5534841.htm`。
2. 《最高人民检察院关于推进行政执法与刑事司法衔接工作的规定》（`高检发释字〔2021〕4号`，
   2021-09-06 印发施行，同时废止 2001 年旧规 `高检发释字〔2001〕4号`；
   待登记标识 `gaojian_2021_4`，版本键 `"2021-09-06"`）。
   官方原文：`https://www.spp.gov.cn/spp/xwfbh/wsfbh/202110/t20211011_531819.shtml`。

阅读与核验导航：
1. **正向移送门槛（国务院第 3 条，含 2020 知识产权合理嫌疑新增第 2 款）**；
2. **内部审批、受理审查与复议监督时限门控（国务院第 5、8、9 条）**；
3. **禁止以罚代刑、非罚款处罚决定不停止执行与罚款折抵罚金（国务院第 11 条）**；
4. **检察双向衔接闭环（国务院第 10、13、18、19 条 × 最高检第 7、8、9、13、16、17 条）**：
   正向监督检察意见、不起诉 3 日内反向移送行政处罚意见、两个月回复期限（不作 60 天近似）、
   职务违法犯罪移送监察/检察机关、7 日书面回复与信息共享平台录入边界。

模型边界：本模块刻画两部现行规范的法定门槛、程序时限与双向衔接逻辑，
不替代个案是否达到刑事立案追诉标准或应予行政处罚之实体认定。
-/

namespace CnLaw.Semantics.Administrative.AdministrativePenalty.AdminCriminalTransferLinkage

open CnLaw CnLaw.LawSource CnLaw.Organization

/-! ## 一、正向移送门槛（国务院第 3 条，含 2020 知识产权新增款） -/

/-- 国务院第 3 条：一般涉嫌犯罪移送或知识产权合理嫌疑进一步取证移送。 -/
@[legal_model] def art3TransferRequired :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "sc_decree_730_2020" "行政执法机关移送涉嫌犯罪案件的规定",
         "2020-08-07", .ordinary 3, "1"⟩,
       "行政执法机关在依法查处违法行为过程中，发现违法事实涉及的金额、违法事实的情节、违法事实造成的后果等，根据刑法关于破坏社会主义市场经济秩序罪、妨害社会管理秩序罪等罪的规定和最高人民法院、最高人民检察院关于破坏社会主义市场经济秩序罪、妨害社会管理秩序罪等罪的司法解释以及最高人民检察院、公安部关于经济犯罪案件的追诉标准等规定，涉嫌构成犯罪，依法需要追究刑事责任的，必须依照本规定向公安机关移送。"⟩
     supporting := [
       ⟨⟨⟨.pending "sc_decree_730_2020" "行政执法机关移送涉嫌犯罪案件的规定",
            "2020-08-07", .ordinary 3, "2"⟩,
         "知识产权领域的违法案件，行政执法机关根据调查收集的证据和查明的案件事实，认为存在犯罪的合理嫌疑，需要公安机关采取措施进一步获取证据以判断是否达到刑事案件立案追诉标准的，应当向公安机关移送。"⟩,
        .relatedProvision, "2020 年修订新增第 2 款降低知识产权领域移送证据门槛。"⟩]
     methods := [.literal]
     conclusion := "满足一般涉嫌犯罪且依法需追究刑事责任，或属知识产权领域且存在犯罪合理嫌疑需公安进一步取证者，均应当向公安机关移送。"
     scopeNote := "不替代具体罪名司法解释与立案追诉标准之实体审查。" },
   fun suspectedCrimeNeedsLiability isIpCase reasonableSuspicionNeedPoliceEvidence =>
     suspectedCrimeNeedsLiability.or
       (isIpCase.and reasonableSuspicionNeedPoliceEvidence)⟩

theorem art3_transfer_required_iff (a b c : FactStatus) :
    (art3TransferRequired.expected a b c = .established ↔
      a = .established ∨ (b = .established ∧ c = .established)) ∧
    (art3TransferRequired.expected a b c = .negated ↔
      a = .negated ∧ (b = .negated ∨ c = .negated)) := by
  simp only [art3TransferRequired, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  exact ⟨trivial, trivial⟩

/-! ## 二、移送审批、立案审查与复议监督时限门控（国务院第 5、8、9 条） -/

/-- 国务院第 5 条移送审批与发出程序输入。 -/
@[legal_model] structure Art5ApprovalInput where
  taskForceSize : Nat
  approvalDays : Nat
  dispatchHoursAfterApproval : Nat
  deriving DecidableEq, Repr

/-- 国务院第 5 条：专案组至少 2 人、负责人 3 日内审批、批准后 24 小时内移送。 -/
@[legal_model] def art5TransferApprovalCompliant : LegalModel (Art5ApprovalInput → Bool) :=
  ⟨{ source := ⟨⟨.pending "sc_decree_730_2020" "行政执法机关移送涉嫌犯罪案件的规定",
         "2020-08-07", .ordinary 5, "1"⟩,
       "行政执法机关对应当向公安机关移送的涉嫌犯罪案件，应当立即指定2名或者2名以上行政执法人员组成专案组专门负责，核实情况后提出移送涉嫌犯罪案件的书面报告，报经本机关正职负责人或者主持工作的负责人审批。"⟩
     supporting := [
       ⟨⟨⟨.pending "sc_decree_730_2020" "行政执法机关移送涉嫌犯罪案件的规定",
            "2020-08-07", .ordinary 5, "2"⟩,
         "行政执法机关正职负责人或者主持工作的负责人应当自接到报告之日起3日内作出批准移送或者不批准移送的决定。决定批准的，应当在24小时内向同级公安机关移送；决定不批准的，应当将不予批准的理由记录在案。"⟩,
        .relatedProvision, "第 2 款明确 3 日审批与 24 小时移送时限。"⟩]
     methods := [.literal]
     conclusion := "专案组人数 >= 2、审批天数 <= 3 且批准后移送小时数 <= 24 时程序合规。"
     scopeNote := "不予批准移送记录在案路径另行审查；本函数核验批准移送分支。" },
   fun x =>
     decide (x.taskForceSize ≥ 2 ∧ x.approvalDays ≤ 3 ∧ x.dispatchHoursAfterApproval ≤ 24)⟩

/-- 国务院第 8 条公安受理审查决定标签。 -/
@[legal_auxiliary "国务院第8条公安立案审查输出标签（非制定法独立枚举）"]
inductive PoliceFilingDecision where
  | fileAndNotify
  | refuseWithReasonsAndReturn
  | overdueReviewViolation
  deriving DecidableEq, Repr

/-- 国务院第 8 条：公安机关自接受移送之日起 3 日内审查决定立案或不予立案。 -/
@[legal_model] def art8PoliceReviewAndFiling :
    LegalModel (Nat → Bool → PoliceFilingDecision) :=
  ⟨{ source := ⟨⟨.pending "sc_decree_730_2020" "行政执法机关移送涉嫌犯罪案件的规定",
         "2020-08-07", .ordinary 8, "1"⟩,
       "公安机关应当自接受行政执法机关移送的涉嫌犯罪案件之日起3日内，依照刑法、刑事诉讼法以及最高人民法院、最高人民检察院关于立案标准和公安部关于公安机关办理刑事案件程序的规定，对所移送的案件进行审查。认为有犯罪事实，需要追究刑事责任，依法决定立案的，应当书面通知移送案件的行政执法机关；认为没有犯罪事实，或者犯罪事实显著轻微，不需要追究刑事责任，依法不予立案的，应当说明理由，并书面通知移送案件的行政执法机关，相应退回案卷材料。"⟩
     methods := [.literal]
     conclusion := "审查超过 3 日属程序逾期；3 日内认为有犯罪事实需追刑责者立案并书面通知，否则说明理由书面退回。"
     scopeNote := "仅核 3 日时限与二分结果，不替代立案实质标准审查。" },
   fun reviewDays hasCrimeFactsNeedsLiability =>
     if reviewDays > 3 then .overdueReviewViolation
     else if hasCrimeFactsNeedsLiability then .fileAndNotify
     else .refuseWithReasonsAndReturn⟩

/-- 国务院第 9 条：行政执法机关对不予立案提出复议或建议检察监督的 3 日时限核验。 -/
@[legal_model] def art9ReconsiderationAndSupervision :
    LegalModel (Nat → Nat → Nat → Bool × Bool × Bool) :=
  ⟨{ source := ⟨⟨.pending "sc_decree_730_2020" "行政执法机关移送涉嫌犯罪案件的规定",
         "2020-08-07", .ordinary 9, "1"⟩,
       "行政执法机关接到公安机关不予立案的通知书后，认为依法应当由公安机关决定立案的，可以自接到不予立案通知书之日起3日内，提请作出不予立案决定的公安机关复议，也可以建议人民检察院依法进行立案监督。"⟩
     supporting := [
       ⟨⟨⟨.pending "sc_decree_730_2020" "行政执法机关移送涉嫌犯罪案件的规定",
            "2020-08-07", .ordinary 9, "2"⟩,
         "作出不予立案决定的公安机关应当自收到行政执法机关提请复议的文件之日起3日内作出立案或者不予立案的决定，并书面通知移送案件的行政执法机关。移送案件的行政执法机关对公安机关不予立案的复议决定仍有异议的，应当自收到复议决定通知书之日起3日内建议人民检察院依法进行立案监督。"⟩,
        .relatedProvision, "第 2 款明确复议决定及复议后再提请检察监督各 3 日时限。"⟩]
     methods := [.literal]
     conclusion := "三段期限（提请复议、公安复议决定、异议后建议检察监督）均须 <= 3 日。"
     scopeNote := "严格按三段分别独立返回布尔核验值。" },
   fun requestDays policeReconsiderDays supervisionDays =>
     (decide (requestDays ≤ 3), decide (policeReconsiderDays ≤ 3), decide (supervisionDays ≤ 3))⟩

theorem art5_art8_art9_timing_bounds :
    art5TransferApprovalCompliant.expected ⟨2, 3, 24⟩ = true ∧
    art5TransferApprovalCompliant.expected ⟨1, 3, 24⟩ = false ∧
    art5TransferApprovalCompliant.expected ⟨2, 4, 24⟩ = false ∧
    art5TransferApprovalCompliant.expected ⟨2, 3, 25⟩ = false ∧
    art8PoliceReviewAndFiling.expected 3 true = .fileAndNotify ∧
    art8PoliceReviewAndFiling.expected 3 false = .refuseWithReasonsAndReturn ∧
    art8PoliceReviewAndFiling.expected 4 true = .overdueReviewViolation ∧
    art9ReconsiderationAndSupervision.expected 3 3 3 = (true, true, true) ∧
    art9ReconsiderationAndSupervision.expected 4 3 3 = (false, true, true) ∧
    art9ReconsiderationAndSupervision.expected 3 4 3 = (true, false, true) ∧
    art9ReconsiderationAndSupervision.expected 3 3 4 = (true, true, false) := by
  decide

/-! ## 三、禁止以罚代刑、资格罚不停止与罚款折抵（国务院第 11 条） -/

/-- 国务院第 11 条：严禁以罚代刑；非罚款资格行为罚不停止执行；已缴罚款依法折抵罚金。 -/
@[legal_model] def art11NoFineSubstitutionAndOffset :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "sc_decree_730_2020" "行政执法机关移送涉嫌犯罪案件的规定",
         "2020-08-07", .ordinary 11, "1"⟩,
       "行政执法机关对应当向公安机关移送的涉嫌犯罪案件，不得以行政处罚代替移送。"⟩
     supporting := [
       ⟨⟨⟨.pending "sc_decree_730_2020" "行政执法机关移送涉嫌犯罪案件的规定",
            "2020-08-07", .ordinary 11, "2"⟩,
         "行政执法机关向公安机关移送涉嫌犯罪案件前已经作出的警告，责令停产停业，暂扣或者吊销许可证、暂扣或者吊销执照的行政处罚决定，不停止执行。"⟩,
        .relatedProvision, "第 2 款确立移送前已作警告、停产停业及暂扣吊销许可执照决定不停止执行。"⟩,
       ⟨⟨⟨.pending "sc_decree_730_2020" "行政执法机关移送涉嫌犯罪案件的规定",
            "2020-08-07", .ordinary 11, "3"⟩,
         "依照行政处罚法的规定，行政执法机关向公安机关移送涉嫌犯罪案件前，已经依法给予当事人罚款的，人民法院判处罚金时，依法折抵相应罚金。"⟩,
        .relatedProvision, "第 3 款确立移送前罚款对后续罚金的折抵规则。"⟩]
     methods := [.literal]
     conclusion := "第 1 分量表示以行政处罚代替移送这一禁止行为的状态（当应移送成立时为 `.negated`，即禁止以罚代刑）；第 2 分量表示移送前已作警告、责令停产停业及暂扣吊销许可执照决定不停止执行；第 3 分量表示移送前已依法给予罚款的在判处罚金时依法折抵。"
     scopeNote := "第 1 分量取 `mustTransfer.not` 刻画“不得以罚代刑”的反向状态；仅核第 11 条三款规则结果，不替代具体罚金数额折抵计算。" },
   fun mustTransfer priorNonFinePenaltyExists priorFineImposed =>
     (mustTransfer.not, priorNonFinePenaltyExists, priorFineImposed)⟩

theorem art11_no_fine_sub_and_offset_iff (a b c : FactStatus) :
    ((art11NoFineSubstitutionAndOffset.expected a b c).1 = .negated ↔ a = .established) ∧
    ((art11NoFineSubstitutionAndOffset.expected a b c).1 = .established ↔ a = .negated) ∧
    (art11NoFineSubstitutionAndOffset.expected a b c).2 = (b, c) := by
  simp only [art11NoFineSubstitutionAndOffset, FactStatus.not_eq_negated_iff,
    FactStatus.not_eq_established_iff]
  exact ⟨trivial, trivial, trivial⟩

/-! ## 四、检察双向衔接闭环与职务犯罪移送（最高检第 7、8、9、13、16、17 条 × 国务院第 10、13、18、19 条） -/

/-- 最高检第 7 条正向监督：应移送不移送时，经检察长批准提检察意见，仍不移送时书面通知公安机关。 -/
@[legal_model] def sppArt7ForwardSupervision :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "gaojian_2021_4" "最高人民检察院关于推进行政执法与刑事司法衔接工作的规定",
         "2021-09-06", .ordinary 7, "1"⟩,
       "人民检察院对本规定第四条至第六条的线索审查后，认为行政执法机关应当依法移送涉嫌犯罪案件而不移送的，经检察长批准，应当向同级行政执法机关提出检察意见，要求行政执法机关及时向公安机关移送案件并将有关材料抄送人民检察院。人民检察院应当将检察意见抄送同级司法行政机关，行政执法机关实行垂直管理的，应当将检察意见抄送其上级机关。"⟩
     supporting := [
       ⟨⟨⟨.pending "gaojian_2021_4" "最高人民检察院关于推进行政执法与刑事司法衔接工作的规定",
            "2021-09-06", .ordinary 7, "2"⟩,
         "行政执法机关收到检察意见后无正当理由仍不移送的，人民检察院应当将有关情况书面通知公安机关。"⟩,
        .relatedProvision, "第 2 款确立无正当理由仍不移送时书面通知公安机关升级路径。"⟩]
     methods := [.literal]
     conclusion := "应移送未移送且经检察长批准即须向同级行政执法机关提出检察意见；收到意见后无正当理由仍不移送则书面通知公安机关。"
     scopeNote := "抄送同级司法行政机关或垂直上级机关程序义务另行审查。" },
   fun shouldTransferNotSent chiefApproved stillRefusedNoReason =>
     let issueOpinion := shouldTransferNotSent.and chiefApproved
     let notifyPolice := issueOpinion.and stillRefusedNoReason
     (issueOpinion, notifyPolice)⟩

/-- 最高检第 8–9 条反向衔接：不起诉须同步审查是否应予行政处罚，3 日内制发检察意见书，回复期限遵守法定两个月（不作 60 天近似）。 -/
@[legal_model] def sppArt8ReverseLinkage :
    LegalModel (FactStatus → FactStatus → FactStatus → Nat → FactStatus → FactStatus × Bool × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "gaojian_2021_4" "最高人民检察院关于推进行政执法与刑事司法衔接工作的规定",
         "2021-09-06", .ordinary 8, "1"⟩,
       "人民检察院决定不起诉的案件，应当同时审查是否需要对被不起诉人给予行政处罚。对被不起诉人需要给予行政处罚的，经检察长批准，人民检察院应当向同级有关主管机关提出检察意见，自不起诉决定作出之日起三日以内连同不起诉决定书一并送达。人民检察院应当将检察意见抄送同级司法行政机关，主管机关实行垂直管理的，应当将检察意见抄送其上级机关。"⟩
     supporting := [
       ⟨⟨⟨.pending "gaojian_2021_4" "最高人民检察院关于推进行政执法与刑事司法衔接工作的规定",
            "2021-09-06", .ordinary 9, "1"⟩,
         "人民检察院提出对被不起诉人给予行政处罚的检察意见，应当要求有关主管机关自收到检察意见书之日起两个月以内将处理结果或者办理情况书面回复人民检察院。因情况紧急需要立即处理的，人民检察院可以根据实际情况确定回复期限。"⟩,
        .relatedProvision, "第 9 条规定两个月法定回复期限（未作固定天数近似）。"⟩,
       ⟨⟨⟨.pending "sc_decree_730_2020" "行政执法机关移送涉嫌犯罪案件的规定",
            "2020-08-07", .ordinary 13, "1"⟩,
         "公安机关对发现的违法行为，经审查，没有犯罪事实，或者立案侦查后认为犯罪事实显著轻微，不需要追究刑事责任，但依法应当追究行政责任的，应当及时将案件移送同级行政执法机关，有关行政执法机关应当依法作出处理。"⟩,
        .companionNorm, "国务院第 13 条确立公安端反向移送行政责任接口。"⟩,
       ⟨⟨⟨.pending "sc_decree_730_2020" "行政执法机关移送涉嫌犯罪案件的规定",
            "2020-08-07", .ordinary 10, "1"⟩,
         "行政执法机关对公安机关决定不予立案的案件，应当依法作出处理；其中，依照有关法律、法规或者规章的规定应当给予行政处罚的，应当依法实施行政处罚。"⟩,
        .companionNorm, "国务院第 10 条确立不予立案后行政处罚兜底义务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "不起诉且需给予行政处罚并经检察长批准时，应当提出检察意见且须在 3 日内送达；主管机关须在法定回复期限（一般两个月）内书面回复。"
     scopeNote := "法定“两个月”期限以外部历法判定输入 `repliedWithinStatutoryPeriod` 表达，绝不使用 60 天近似。" },
   fun nonProsecution needsAdminPenalty chiefApproved deliveryDays repliedWithinStatutoryPeriod =>
     let mustSend := nonProsecution.and (needsAdminPenalty.and chiefApproved)
     let deliveryOnTime := decide (deliveryDays ≤ 3)
     let replyCompliant := mustSend.not.or repliedWithinStatutoryPeriod
     (mustSend, deliveryOnTime, replyCompliant)⟩

/-- 国务院第 18–19 条：公职人员职务违法犯罪移送监察/检察机关；
最高检第 13、16 条：书面咨询 7 日内回复与平台决定 7 日内录入边界。 -/
@[legal_model] def dutyCrimeReferralAndSevenDayDeadlines :
    LegalModel (FactStatus → Nat → Nat → FactStatus × Bool × Bool) :=
  ⟨{ source := ⟨⟨.pending "sc_decree_730_2020" "行政执法机关移送涉嫌犯罪案件的规定",
         "2020-08-07", .ordinary 19, "1"⟩,
       "行政执法机关在依法查处违法行为过程中，发现公职人员有贪污贿赂、失职渎职或者利用职权侵犯公民人身权利和民主权利等违法行为，涉嫌构成职务犯罪的，应当依照刑法、刑事诉讼法、监察法等法律规定及时将案件线索移送监察机关或者人民检察院处理。"⟩
     supporting := [
       ⟨⟨⟨.pending "sc_decree_730_2020" "行政执法机关移送涉嫌犯罪案件的规定",
            "2020-08-07", .ordinary 18, "1"⟩,
         "有关机关存在本规定第十五条、第十六条、第十七条所列违法行为，需要由监察机关依法给予违法的公职人员政务处分的，该机关及其上级主管机关或者有关人民政府应当依照有关规定将相关案件线索移送监察机关处理。"⟩,
        .relatedProvision, "国务院第 18 条（2020 修订新增）明确政务处分线索移送监察机关。"⟩,
       ⟨⟨⟨.pending "gaojian_2021_4" "最高人民检察院关于推进行政执法与刑事司法衔接工作的规定",
            "2021-09-06", .ordinary 13, "1"⟩,
         "行政执法机关就刑事案件立案追诉标准、证据收集固定保全等问题咨询人民检察院，或者公安机关就行政执法机关移送的涉嫌犯罪案件主动听取人民检察院意见建议的，人民检察院应当及时答复。书面咨询的，人民检察院应当在七日以内书面回复。"⟩,
        .companionNorm, "最高检第 13 条确立 7 日内书面回复期限。"⟩,
       ⟨⟨⟨.pending "gaojian_2021_4" "最高人民检察院关于推进行政执法与刑事司法衔接工作的规定",
            "2021-09-06", .ordinary 16, "1"⟩,
         "人民检察院应当配合司法行政机关建设行政执法与刑事司法衔接信息共享平台。已经接入信息共享平台的人民检察院，应当自作出相关决定之日起七日以内，录入相关案件信息。尚未建成信息共享平台的人民检察院，应当及时向有关单位通报相关案件信息。"⟩,
        .companionNorm, "最高检第 16 条确立接入平台后 7 日内录入期限。"⟩]
     methods := [.literal, .systematic]
     conclusion := "发现公职人员涉嫌职务犯罪须及时移送监察或检察机关；书面咨询回复与平台信息录入均须在 7 日内完成。"
     scopeNote := "第 17 条同步废止 `高检发释字〔2001〕4号`，本模块仅适用 2021 现行文本。" },
   fun suspectedDutyCrime writtenReplyDays platformEntryDays =>
     (suspectedDutyCrime, decide (writtenReplyDays ≤ 7), decide (platformEntryDays ≤ 7))⟩

theorem spp_bidirectional_and_deadlines_verified :
    sppArt7ForwardSupervision.expected .established .established .established =
      (.established, .established) ∧
    sppArt7ForwardSupervision.expected .established .established .negated =
      (.established, .negated) ∧
    sppArt7ForwardSupervision.expected .established .negated .established =
      (.negated, .negated) ∧
    sppArt8ReverseLinkage.expected .established .established .established 3 .established =
      (.established, true, .established) ∧
    sppArt8ReverseLinkage.expected .established .established .established 4 .established =
      (.established, false, .established) ∧
    sppArt8ReverseLinkage.expected .established .established .established 3 .negated =
      (.established, true, .negated) ∧
    sppArt8ReverseLinkage.expected .established .negated .established 3 .negated =
      (.negated, true, .established) ∧
    sppArt8ReverseLinkage.expected .established .established .established 3 .undetermined =
      (.established, true, .undetermined) ∧
    dutyCrimeReferralAndSevenDayDeadlines.expected .established 7 7 = (.established, true, true) ∧
    dutyCrimeReferralAndSevenDayDeadlines.expected .negated 8 7 = (.negated, false, true) ∧
    dutyCrimeReferralAndSevenDayDeadlines.expected .established 7 8 = (.established, true, false) := by
  decide

theorem anchor_locations :
    art3TransferRequired.provision.article = .ordinary 3 ∧
    (art3TransferRequired.supporting.map (fun s => s.provision.article)) = [.ordinary 3] ∧
    art5TransferApprovalCompliant.provision.article = .ordinary 5 ∧
    art8PoliceReviewAndFiling.provision.article = .ordinary 8 ∧
    art9ReconsiderationAndSupervision.provision.article = .ordinary 9 ∧
    art11NoFineSubstitutionAndOffset.provision.article = .ordinary 11 ∧
    sppArt7ForwardSupervision.provision.article = .ordinary 7 ∧
    sppArt8ReverseLinkage.provision.article = .ordinary 8 ∧
    dutyCrimeReferralAndSevenDayDeadlines.provision.article = .ordinary 19 := by
  decide

end CnLaw.Semantics.Administrative.AdministrativePenalty.AdminCriminalTransferLinkage
