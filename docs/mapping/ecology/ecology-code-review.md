---

## 《中华人民共和国生态环境法典》第 102、106、107 条：环评审批与重新审核通知衔接

[《中华人民共和国生态环境法典》](https://flk.npc.gov.cn/)（`cn_07_001`，2026-08-15 施行，核对日期 2026-12-15）。
本案对应法学复核认领 [#447](https://github.com/lean-cn-law/lean-cn-law/issues/447) 与线索 `fb68589a9788`。
模块 `CnLaw.Semantics.Ecology.EcologicalCode.ReviewAnchors`，命名空间 `CnLaw.Semantics.EcologicalCode`。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第 102 条第 2 款 | 生态环境影响报告书六十日、报告表三十日内作出审批决定并书面通知；收到日或决定日缺失时保留未定；第 60/30 日与次日为端点。 | `approvalDeadline_iff`、`approvalDeadline_unknown`、`approvalDeadline_boundary` |
| 第 106 条第 1 款 | 已批准项目发生重大变动须重新报批；无重大变动或已重新报批时链条满足；重新报批事实未定时保留未定。 | `changeApprovalChain_iff`、`changeApprovalChain_unknown` |
| 第 106 条第 2 款 | 原审批部门自收到报告之日起十日内书面通知审核意见；第十日仍属期内，第十一日未通知或逾期通知为已逾期；缺少日期以及观察日早于收到日的时序倒置输入均保留未定。 | `noticeWithinTen_iff`、`noticeTiming_boundary`、`noticeOverdue_iff_known`、`noticeTiming_unknown`、`noticeOverdue_time_order` |
| 第 107 条 | 未超过五年的项目须依法审查批准；超过五年的项目以原报告书、报告表已依法获批为前提，并须经原审批部门重新审核同意；已开工且不满足对应路径时违反开工禁止。逾期未通知并列明示同意、拟制同意、效果未定三项未核验候选解释，三者均回答“是否允许开工”的同一问题。 | `mayStart107_iff`、`unlawfulStart107_iff`、`readingCandidates_pending`、`overdue_notice_reading_contrast`、`overdue_readings_disagree`、`open_readings_disagree` |

合成回归以收到日第 100 日、观察日第 111 日、未通知为例：第 110 日届满，第 111 日构成逾期；在重新审核同意为否定时，字面读法得出不得开工，拟制同意读法得出可开工，效果未定读法保留未定。观察日早于收到日（如收到日第 100 日、观察日第 50 日）的时序倒置输入不会静默得出逾期结论，保留未定。第 102 条报告书第 60 日、报告表第 30 日及次日端点均固定其他事实逐项核验。第 106 条第 1 款只改变重大变动或重新报批事实，确认无重大变动时不触发、重新报批事实不明时保持待定。

“自批准之日起超过五年”按日历年度由外部核定，不换算为固定天数；实际起止日期、书面通知送达日与项目开工事实亦须另核。本模块只证明条文列明条件的逻辑结构和三项待复核候选解释的差异，不判断应采何种解释，不进入现行规则集，不认定立法瑕疵、解释空白或有意留白。请复核第 106 条第 2 款逾期未通知的后果、第 107 条开工条件的解释衔接及是否存在补充规范。尚未进行独立 Norm 对照与法学复核定性。
