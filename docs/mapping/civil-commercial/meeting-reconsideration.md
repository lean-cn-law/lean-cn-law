## 《企业破产法》第64条第2、3款、第65条、第66条：债权人会议决议撤销与法院裁定复议期限

[《中华人民共和国企业破产法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html)（2006年8月27日通过，2007年6月1日起施行，`cn_03_020`，版本 `2007-06-01`，`corpus/enterprise_bankruptcy_law.md`，全国骨架 `CnLawNational.S.CivilCommercial.S020`）第64条第2、3款、第65条、第66条。

模块 [`CnLaw.Semantics.CivilCommercial.Bankruptcy.MeetingReconsideration`](../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/MeetingReconsideration.lean)，定理命名空间 `CnLaw.Semantics.Bankruptcy.MeetingReconsideration`。既有 [`Meeting.lean`](../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/Meeting.lean) 已覆盖第62、63条会议召集与通知排期；既有 [`Basic.lean`](../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/Basic.lean) 已建模第64条第1款表决门槛及其解释分歧。本模块不重复第64条第1款结论，补充第64条第2、3款、第65条与第66条，并核验待复核线索 `0e2d72cafb75`。日期按同一日序表示，十五日窗口作末日含本的整数日序比较，不处理节假日顺延；金额用非负整数“分”。

| 条款 | 建模对象与核验结论 | 公开定理 |
|---|---|---|
| 第64条第2、3款 | 请求撤销决议须为债权人、主张决议违法并损害其利益；期间自会议作出决议之日起十五日，日期缺失保留未定。第3款全体债权人约束力作为体系支持。 | `resolutionChallengeGrounds_iff`、`timelyChallenge_iff`、`resolution_challenge_boundaries` |
| 第65条第1至3款 | 第61条第1款第8、9项表决未通过，或第10项二次表决仍未通过，均触发法院裁定；两条路径择一满足即裁定。第3款会议宣布与另行通知两途径分别对应字面起算日。 | `courtRulingTriggered_iff`、`announcement_without_separate_notice`、`separate_notice_without_announcement` |
| 第65条第3款、第66条 | 会议宣布或另行通知形成两种起算事实。第66条前段第1款裁定不设债权额门槛；中段第2款裁定要求债权额占无财产担保债权总额二分之一以上（精确分数边界含本，总额为零或低于本人债权额保留未定）。 | `secondParagraphThreshold_iff`、`applicantEligible_iff`、`first_paragraph_eligibility`、`second_paragraph_eligibility`、`half_threshold_boundary`、`threshold_examples` |
| 第66条起算分歧 | 字面起算：会议宣布即从宣布日起算；保护性候选：缺席且未获另行通知者自收到通知或实际知悉日起算。证明缺席未受通知债权人在知悉日申请时，字面起算已逾期而保护性候选仍在期内；两种解释均以 `unverified` 并列保存，不擅自选择。 | `unnotified_absent_literal_vs_protective`、`meeting_reconsideration_scenario`、`candidate_status_and_holds`、`candidate_readings_disagree` |

**合成回归。** `meeting_reconsideration_scenario`：假设第65条第2款裁定于第1日（6月1日）在会议宣布，债权人缺席且未另行收到通知，第20日（6月20日）知悉并在同日申请；其无担保债权60分占无担保债权总额100分之二分之一以上，故申请人资格成立。字面起算从第1日起算至第16日届满，第20日申请已逾期；保护性候选从第20日起算仍在十五日内。仅将债权额改为40分（占40%），第2款门槛即否定资格。`threshold_examples` 另核验50/100恰好二分之一通过、49/100与40/100不通过、总额与债权额均为零保留未定。

**待法学复核边界。** 第65条第3款允许法院仅在债权人会议上宣布裁定而不另行通知，第66条又把“裁定宣布之日”与“收到通知之日”并列为起算点；对缺席且未受通知的债权人，是否拟制送达、是否因第63条已知债权人通知义务而自负风险，以及程序期限顺延与过渡期案件处理，均须法学复核。本模块仅并列字面与保护性候选（两者均未认定为现行有权解释），不认定 `legislativeDefect`，不判断送达效力、逾期后果、复议是否停止执行或复议结果。保护性起算可视为“缺席且未受通知者自收到通知或知悉起算”的解释/修法对照线索，**明确标注不是现行明文**。
