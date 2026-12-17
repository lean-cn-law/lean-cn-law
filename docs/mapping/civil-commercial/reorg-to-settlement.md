## 《企业破产法》第72、75、93、95、96、98条：重整期间、担保权暂停与重整转和解

[《中华人民共和国企业破产法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html)（2006年8月27日通过，2007年6月1日起施行，`cn_03_020`，版本 `2007-06-01`，`corpus/enterprise_bankruptcy_law.md`，全国骨架 `CnLawNational.S.CivilCommercial.S020`）第72、75、93、95、96、98条。

模块 [`CnLaw.Semantics.CivilCommercial.Bankruptcy.ReorgToSettlement`](../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/ReorgToSettlement.lean)，定理命名空间 `CnLaw.Semantics.Bankruptcy.ReorgToSettlement`。既有 [`ReorganizationTermination.lean`](../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/ReorganizationTermination.lean) 处理第78条，[`ReorganizationManagement.lean`](../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/ReorganizationManagement.lean) 处理第72至74条管理职权，[`Meeting.lean`](../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/Meeting.lean) 处理第62、63条会议；本模块聚焦待复核线索 `5c3c72a129e1` 及上述条款衔接。日期用同一日序自然数表示，不判断重整计划或和解协议的实体合法性或法院裁量。

| 条款 | 建模对象与核验结论 | 公开定理 |
|---|---|---|
| 第72条 | 自法院裁定重整之日起至重整程序终止为重整期间；未裁定重整即不在期间，终止状态未知保留未定。 | `inReorgPeriod_iff` |
| 第75条第1款 | 重整期间对特定财产担保权暂停行使；担保物有损坏或明显贬值可能且足以危害权利时，可请求法院恢复行使；法院恢复裁定成立则暂停解除。 | `stayApplies_iff`、`mayRequestRestoration_iff`、`restoration_lifts_stay` |
| 第75条第2款 | 重整期间债务人或管理人为继续营业借款，可为该借款设定担保。 | `mayGrantLoanSecurity_iff` |
| 第93条第1款 | 债务人不能执行或不执行重整计划，经管理人或利害关系人请求，法院应裁定终止计划执行并宣告破产；本模块仅核验该两项要件。 | `planExecutionTerminationDuty_iff` |
| 第95条 | 债务人提出和解协议草案，可直接申请（以尚未受理破产申请、尚未宣告破产为前提）或在受理后、宣告破产前申请；字面未排除重整期间。另并列“重整期间与和解互斥”的限缩候选，二者在重整期间事实下给出相反资格；已受理或已宣告破产时直接申请路径返回否定。 | `settlementWindow_iff`、`eligibleSettlementLiteral_iff`、`settlement_exclusion_difference`、`settlement_direct_route_fail_closed` |
| 第96条 | 法院审查认为和解申请符合本法规定即应裁定和解、公告并召集会议；对特定财产享有担保权的权利人自裁定和解之日起可以行使权利，审查否定申请时不进入行使权。`settlementRulingDuty_iff` 仅作模块内单字段裁定义务背景，不登记全国覆盖。 | `settlementRulingDuty_iff`、`mayExerciseFromSettlement_iff` |
| 第96条与第75条衔接 | 在第72条重整程序未终止的同一事实下，第75条暂停行使与第96条第2款可行使权利同时成立，如实证成规范冲突；并显式校验重整裁定日不晚于和解裁定日、和解裁定日不晚于请求行使日，倒序日期保留未定。并列“字面并存”与“和解裁定终止重整期间”两种未核验解释候选并证明分歧。 | `conversionStay_iff`、`literal_conflict_on_conversion`、`conversion_candidates_diverge`、`conversion_candidate_disagreement`、`conversion_candidate_status`、`reorg_to_settlement_scenario` |
| 第98条 | 仅作模块内体系背景支持（和解协议通过后的程序衔接），不登记全国语义覆盖；法院裁定认可、终止和解程序并公告及管理人移交与报告义务不在登记覆盖范围。 | （不登记；模块内保留 `settlementClosureDuty_iff` 作背景） |
| 修法对照 | 假设法院裁定和解同时明确终止重整程序，则第75条暂停不再适用；该对照不是现行明文。 | `patched_conversion_removes_stay` |

**合成回归。** `reorg_to_settlement_scenario`：第1日（1月1日）裁定重整，第32日（2月1日）申请和解并已提交草案，第33日（2月2日）法院裁定和解，第41日（2月10日）担保权人请求行使权利，重整程序尚未终止。此时重整期间成立、第95条字面申请资格成立而互斥候选否定资格；第75条暂停与第96条可行使同时成立。`literal_conflict_on_conversion` 对日期顺序合法的一般事实全称证明两项法律效果并存，`conversion_dates_fail_closed` 证明倒序日期下暂停、行使权与程序转换候选均保留未定，`conversion_candidates_diverge` 证明字面候选继续暂停而程序转换候选解除暂停。

**待法学复核边界。** 第95条“受理破产申请后、宣告债务人破产前”是否涵盖重整期间、重整转和解由哪一份裁定终止担保权暂停、第72条“重整程序终止”与第93条“终止重整计划的执行”、第98条“终止和解程序”的体系关系，均待法学复核。解释候选均以 `unverified` 保存，不擅自作为现行规则；明确终止重整程序与担保权恢复的修法对照已标注非现行明文，不认定 `legislativeDefect`。第75条第2款仅核验许可条件；第93条第2至4款、第98条管理人移交与报告的实际履行及法院裁量未建模。
