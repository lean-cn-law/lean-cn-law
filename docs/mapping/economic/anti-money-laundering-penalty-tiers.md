## 反洗钱金融机构罚款档次、涉及金额门槛与责任人员罚款

《中华人民共和国反洗钱法》 · cn_05_039 · 2024-11-08 修订通过 · 2025-01-01 施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.AntiMoneyLaundering.PenaltyTiers` · 命名空间 `CnLaw.Semantics.Economic.AntiMoneyLaundering.PenaltyTiers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 52 | 金融机构有本条列举情形之一即责令限期改正。情节较重档罚款上限二十万元（条文未写下限，下限记为无）；情节严重或者逾期未改正档罚款二十万元以上二百万元以下，两项并列独立，任一确立即入该档，另一未定不阻断。两档同时确立属输入矛盾，不产生罚款区间；无档确立、档次未定、情形未定或者被否定时罚款区间无结果，不编码为零罚款。 | `article52_correction_iff`, `article52_heavier_tier`, `article52_severe_tier`, `article52_severe_or_overdue_independent`, `article52_both_tiers_conflict`, `article52_undetermined_or_absent_none`, `article52_no_tier_no_fine` |
| 53 | 有本条列举行为之一即责令限期改正，基准档罚款上限二十万元，不以情节较重为条件；情节严重或者逾期未改正档罚款二十万元以上二百万元以下，两项并列独立。档次未定、行为未定或者被否定时罚款区间无结果。 | `article53_correction_iff`, `article53_base_tier`, `article53_severe_tier`, `article53_severe_or_overdue_independent`, `article53_undetermined_or_absent_none` |
| 54 | 有本条列举行为之一即责令限期改正，基准档罚款上限五十万元；情节严重档罚款五十万元以上五百万元以下。情节严重未定、行为未定或者被否定时罚款区间无结果。 | `article54_correction_iff`, `article54_tiers`, `article54_undetermined_or_absent_none` |
| 55 | 有第53、54条行为并致使犯罪所得及其收益通过本机构得以掩饰、隐瞒，或者致使恐怖主义融资后果发生的，责令限期改正。涉及金额以整数分输入：不足一千万元档罚款五十万元以上一千万元以下；一千万元以上档罚款为涉及金额百分之二十以上二倍以下，界限以分计精确有理数给出、不预设舍入。门槛两侧一分之差分别落入两档，恰一千万元时区间为二百万元以上二千万元以下；涉及金额为负属非法输入，无结果；行为未定或者被否定时无结果；任一产生结果的区间下限不高于上限。 | `article55_correction_iff`, `article55_below_threshold`, `article55_at_or_above_threshold`, `article55_threshold_boundary`, `article55_invalid_amount_none`, `article55_undetermined_or_absent_none`, `article55_range_ordered` |
| 56.1、56.3 | 机构依照第52至54条被处罚、人员负有责任且未证明勤勉尽责时，责任人员罚款上限二十万元；三项中任一未定或者被否定时不产生该区间。机构处罚、人员责任与勤勉尽责证明三项均确立时，可以不予处罚可用；已有否定项时未定不改变不可用结论。 | `article56Paragraph1_fine_iff`, `article56Paragraph1_exemption_iff`, `article56Paragraph1_undetermined` |
| 56.2、56.3 | 机构依照第55条被处罚、人员负有责任且未证明勤勉尽责时，责任人员罚款二十万元以上一百万元以下；可以不予处罚的可用条件同前。两款区间在二十万元处相接，机构处罚的条款来源不同则责任人员档次不同，两款来源互不替代。 | `article56Paragraph2_fine_iff`, `article56Paragraph2_exemption_iff`, `article56Paragraph2_undetermined`, `article56_tiers_meet_at_twenty_wan` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S039，锚点 lexifina/china-law@8cfb75cfc5），全法共65条。既有登记第29、30、32、34、43、44、45条不重证；第55条门槛另有既有审查笔记与 Findings 定理讨论区间重叠，本专题只做正面语义建模，不重证其定性。警告、限制或者禁止开展相关业务、停业整顿、吊销经营许可证、取消任职资格、禁止从事有关金融行业工作属裁量事项，不建模为必然结论。事实未定时按强克莱尼三值语义传播，未定只在可能影响档次时使罚款区间无结果。待法学复核：第52条情节较重与情节严重或者逾期未改正两档同时确立时何档优先；第55条涉及金额的认定口径与百分之二十界限不足一分时的舍入；第53条基准档「可以」与第54条基准档应当处的裁量强度差异在个案中的适用；第65条施行待共享效力事件登记后绑定、本专题不另设本地日期比较。
