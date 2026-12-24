---

## 监察法第19—33条：调查措施、责令候查、留置、管护、查询冻结、技术调查与限制出境

[《中华人民共和国监察法》](https://flk.npc.gov.cn/)（2024年12月25日修正，2025年6月1日施行，现行有效，`cn_02_043`；全国骨架 `CnLawNational.S.Constitutional.S043`；官方来源核对日期 2026年12月15日）。
模块 `CnLaw.Semantics.Constitutional.Supervision.CoerciveMeasures`，定理命名空间 `CnLaw.Semantics.Constitutional.Supervision.CoerciveMeasures`。
本模块依据《监察法》第19—33条文本建模调查措施，并联核第25条管护与第46、50条的明文衔接；配套监察法规、实施细则和具体审批程序未在本专题展开，须另行核查。全部模型与定理用于防误报和结构核对，不作为缺陷入库，待法学复核。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第19条 | 对可能发生职务违法的监察对象，按管理权限由监察机关直接或委托有关机关、人员谈话或函询；三项条件并列核对。 | `talkOrInquiry_iff` |
| 第20条 | 职务违法谈话与职务犯罪讯问分别核对；必要时出具书面通知为独立条件，不以通知替代谈话条件。 | `interviewModes_iff`、`writtenNotice_iff` |
| 第21条 | 强制到案核对案件情况、依法审批、涉嫌严重职务违法或职务犯罪及被调查人身份四项条件。 | `compelledAppearance_iff` |
| 第22条 | 调查过程中可询问证人等人员；对象范围由外部事实核定。 | `witnessQuestion_iff` |
| 第23条第1款 | 责令候查核对主体、涉嫌严重职务违法或职务犯罪、审批及四类情形之一；分别建模：（一）不具有第24条第1款情形；（二）符合留置条件并有严重疾病、生活不能自理、怀孕或哺乳、唯一扶养人情形的任一；（三）案件未办结且留置期限届满或不需继续留置；（四）符合留置条件、特殊情形或办案需要且更适宜。 | `orderedWaiting_iff` |
| 第23条第2款 | 五项义务并列；变动后二十四小时以内报告含本数，未变动时不触发报告义务；第二十四小时满足、超过二十四小时（如第二十五、二十六小时）否定、缺用时待定；全称三态另区分任一义务明确违反与缺证。 | `waitingObligations_iff`、`waitingObligations_negated_iff`、`waitingObligations_undetermined_iff`、`reportWithin24_three_state`、`reportWithin24_boundary` |
| 第23条第3款 | 违反第2款义务且情节严重，可以依法留置；“依法”所需法定依据另由外部事实核定，不把违反义务直接等同于留置成立；可从原始五项义务直接证明任一明确违反加情节严重与法定依据即触发，缺证保留未定。 | `detentionAfterWaitingBreach_iff`、`detentionAfterWaitingBreach_negated_iff`、`detentionAfterWaitingBreach_undetermined_iff`、`detentionAfterWaitingBreach_of_clearViolation` |
| 第24条第1、2款 | 留置核对被调查人或第2款涉嫌行贿犯罪、共同职务犯罪的涉案人员、涉嫌严重职务违法或职务犯罪、已掌握部分事实及证据、仍有重要问题需调查、四类情形之一及审批；第2款适用第1款条件。第3款场所设置管理监督依国家有关规定，不建模。 | `mayDetain_iff`、`detention_examples` |
| 第25条第1款、第46条第1款 | 管护限于未被留置的三类人员之一，且存在逃跑、自杀等重大安全风险并经依法审批；第46条第1款补充管护须按规定的权限和程序经监察机关主要负责人批准。 | `mayGuard_iff`、`guardingApproval_iff`、`guarding_examples` |
| 第25条第2款、第46条第4款 | 采取管护后应立即送留置场所，至迟不得超过二十四小时；第46条第4款要求采取管护后七日以内依法作出留置或者解除管护的决定，特殊情况下可延长一日至三日（最迟十日）。决定期限以完整日数计：第七日按期、第八日逾期；特殊延长三日至第十日按期、第十一日逾期；超过十日且决定事实明确（已决定或明确未决定）一律否定，第八至第十日特殊待查且延长足以覆盖时保留未定，决定事实本身未定亦保留未定。 | `guardTransfer_iff`、`guardTransfer_examples`、`guardingDecision_iff`、`guardingDecision_negated_iff`、`guardingDecision_absoluteOverdue_negated`、`guardingDecision_undetermined_iff`、`guardingDecision_examples` |
| 第50条第1—4款 | 第1款以实际首次通知时点、有碍调查情形是否存在及消失时点分别核对：无障碍二十四小时以内通知通过、二十五小时首次通知否定；期内未通知待定、逾期未通知否定；障碍持续属持续例外，障碍消失后未补通知否定、实际立即通知通过；解除后及时通知独立核对。第2款变更申请三日内作出决定，不同意须告知并说明理由。第3款保障饮食、休息、安全与医疗服务，谈话讯问合理安排并签阅笔录。第4款移送司法机关后依法判处管制、拘役或有期徒刑的，管护、留置一日折抵管制二日、折抵拘役或者有期徒刑一日；仅计本次管护、留置并排除其他羁押来源，刑期须足够长，实际折抵日数须与法定倍数精确一致（多折与少折均不通过）。 | `notifyWithin24_three_state`、`afterObstructionNotice_three_state`、`releaseNotification_three_state`、`notification_iff`、`notification_negated_iff`、`notification_undetermined_iff`、`notification_examples`、`changeDecision_iff`、`custodyCare_iff`、`credit_iff`、`credit_negated_iff`、`credit_undetermined_iff`、`credit_examples` |
| 第26条第1款 | 查询、冻结核对调查严重职务违法或职务犯罪、依照规定、工作需要、涉案单位和个人、列明财产类型五项条件。 | `mayQueryOrFreeze_iff` |
| 第26条第2款 | 冻结财产查明与案件无关后三日内解除冻结并退还；第三日含本数、第四日越界。合成算例：在第三日这一前提下，无关性未定保留待定，未查明无关为否定；第四日即使无关性未定（或查明无关）也因超期否定。 | `freezeRelease_iff`、`freezeRelease_examples` |
| 第27条第1、2款 | 搜查核对对象、范围、出示搜查证、见证人在场及搜查女性身体由女性工作人员进行；女性身体要件仅在对应事实成立时触发。第3款公安协助不建模。 | `searchLawful_iff` |
| 第28条第1—3款 | 调取、查封、扣押分别核对调查过程中、证明用途、列明对象、原物原件、会同持有人或保管人及见证人、当面逐一拍照、登记、编号、开列清单、在场核对签名、副本交付、专用保管、交接对账、禁止毁损他用；漏任一项不能通过；价值不明物品鉴定封存仅在价值不明成立时触发，价值明确时免鉴定。查明无关后三日内解除退还，第三日含本数、第四日越界。 | `maySeizeOrCollect_iff`、`seizureProcedure_iff`、`seizureProcedure_negated_iff`、`seizureProcedure_examples`、`seizureRelease_iff`、`seizureRelease_examples` |
| 第29条第1、2款 | 勘验检查核对调查过程中、直接或指派聘请专门知识人员、调查人员主持、笔录及参加人员和见证人签名盖章；调查实验核对必要性、笔录及参加实验人员签名盖章。 | `inspectionCompliant_iff`、`experimentCompliant_iff` |
| 第30条 | 鉴定核对调查过程中、案件专门性问题、指派聘请专门知识人员、鉴定意见出具并签名。 | `appraisalCompliant_iff` |
| 第31条第1款 | 技术调查核对重大贪污贿赂等职务犯罪、需要、严格批准手续、按规定交有关机关执行。 | `technicalAuthority_iff` |
| 第31条第2款 | 批准决定明确种类和适用对象，自签发之日起三个月以内有效；复杂疑难案件期限届满仍有必要并经批准可延长，每次不超过三个月且延长月数为正；不需要继续时及时解除。按整月口径核对，三个月与每次延长三个月含本数、四个月及零延长越界；具体日历日换算和累计延长次数/总上限待复核。 | `technicalInitial_iff`、`technicalExtension_iff`、`technicalRelease_iff`、`technicalDuration_examples` |
| 第32条 | 应当留置的被调查人在逃可决定在本行政区域内通缉；超出本行政区域须报请有权决定的上级监察机关决定；公安机关发布通缉令的执行程序不建模。 | `wantedLawful_iff` |
| 第33条 | 限制出境核对防止逃匿境外目的、省级以上监察机关批准、被调查人及相关人员范围及公安机关依法执行；不需要继续时应当及时解除。 | `exitRestriction_iff`、`exitRelease_iff` |

全称充要定理与固定算例分列：第23条报告第二十四小时满足、第二十五与第二十六小时否定、缺用时待定、未变动满足，另由三态定理区分任一义务明确违反与缺证；第24条涉案人员可适用同款条件，缺情节或审批不成立；第25条三类对象分别成立，并以自动投案类为基准仅改未被留置或审批、仅改重大安全风险为未定，二十四小时移送边界另由 `guardTransfer_examples` 核对；第46条第4款七日决定期限与一至三日特殊延长边界；第50条通知各项（无障碍二十四小时通过、二十五小时首次通知越界、期内待履行、逾期未履行、持续例外、例外消失未补通知、解除通知）、变更、保障与折抵三刑种精确倍数均单独核对；第26、28条解除退还第三日满足、第四日越界；第31条初始三个月满足、四个月越界，每次延长三个月满足、四个月和零个月越界。

**待法学复核事项**：第46条第4款七日决定期限的起算、特殊情况及一至三日延长的具体适用、第50条有碍调查通知例外的实质认定、障碍消失时点的证明与折抵刑期适用（含其他羁押来源排除及刑期足够长的前提）须复核；第23条“情节严重”与“依法”留置依据、第24条开放概念与场所管理、第31条三个月按日历月或固定天数的口径及多次延长是否受总上限约束均须法学复核。模型不推断现实审批、起止日期或个案合法性，尚未进行独立 Norm 对照，未认定任何缺陷。
