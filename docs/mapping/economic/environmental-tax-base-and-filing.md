## 环境保护税应税污染物、税额程序、污染当量数、排序征收、低浓度减征与申报期限

《中华人民共和国环境保护税法》 · cn_05_049 · 2025-10-28 第二次修正 · 核对 2026-12-17

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxBaseAndFiling` · 命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxBaseAndFiling`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 3 | 应税污染物须同时属于大气污染物、水污染物、固体废物或者噪声之一，并为《环境保护税税目税额表》《应税污染物和当量值表》所规定；未列入附表时恒不属于应税污染物，未定只在可能影响结果时传播。 | `taxablePollutant_iff`, `taxablePollutant_unlisted_negated`, `taxablePollutant_undetermined_propagates` |
| 6 第2款 | 应税大气污染物和水污染物的具体适用税额由省级人民政府统筹考虑法定因素、在附表幅度内提出，报同级人大常委会决定，并报全国人大常委会和国务院备案；提出与决定均成立才算税额已确定，已决定而任一备案被否定时存在备案缺口，备案缺口不推定决定无效。 | `rateDetermination_decided_iff`, `rateDetermination_filingGap_iff`, `rateDetermination_undetermined_propagates` |
| 8 | 污染当量数以排放量除以污染当量值计算，排放量与当量值以精确有理数输入；排放量为负或当量值非正的非法输入不给出当量数，排放量为零时当量数为零，当量数随排放量单调不减，排放量等于当量值时当量数恰为一。 | `pollutionEquivalent_formula`, `pollutionEquivalent_invalid`, `pollutionEquivalent_zero`, `pollutionEquivalent_monotone`, `pollutionEquivalent_eq_one_iff` |
| 9 | 每一排放口或者没有排放口的应税大气污染物按污染当量数排序对前三项征收；应税水污染物第一类对前五项、其他类对前三项征收，法定默认上限只取三项或五项，第四项只在第一类水污染物上限内。省级根据减排特殊需要增加项目数须经同级人大常委会决定并报全国人大常委会和国务院备案。 | `rankedItemLimit_firstClass`, `rankedItemLimit_other`, `rankedItemLimit_undetermined`, `rankedItemLimit_values`, `rankedItemLimit_rank_four`, `increaseItemsProcedure_decided_iff`, `increaseItemsProcedure_filingGap_iff` |
| 13 减按百分之七十五档 | 第13条法定两档：浓度低于排放标准百分之三十（严格小于标准值的百分之七十，恰为百分之七十不减征）减按百分之七十五，低于百分之五十（严格小于标准值的百分之五十）减按百分之五十。仓库镜像 S049 只载第一句、缺第二句（语料缺陷，见 issue #2704），本专题只建模百分之七十五档：严格低于标准值百分之五十的区间返回 none 待定、不输出百分之七十五档金额，恰为标准值百分之五十仍属百分之七十五档。减征另以逐次合规为前提（实施条例第10、11条按排放口、污染物分别核定，当月每次监测浓度均不得超标，月均浓度不代替逐次合规：标准100、浓度60、税额200时逐次合规成立为150、任一次超标按全额200、待查不给出金额）；逐次合规待查但浓度已达不减档时恒按减征前税额。浓度为负、标准非正或减征前税额为负的非法输入不给出金额，非低档区间减征后金额不超过减征前税额。 | `reducedRateAmount_reduced_iff`, `reducedRateAmount_below_half_none`, `reducedRateAmount_half_boundary`, `reducedRateAmount_boundary`, `reducedRateAmount_invalid`, `reducedRateAmount_not_above_taxBefore`, `reducedRateAmount_noncompliant_full`, `reducedRateAmount_undetermined_in_band_none`, `reducedRateAmount_undetermined_above_band_full`, `reducedRateAmount_same_average_examples` |
| 18、19 第1款 | 环境保护税按月计算、按季申报缴纳，不能按固定期限计算缴纳的可以按次申报缴纳（许可而非无条件义务，触发与已适用分列）；按季自季度终了之日起十五日内、已适用按次自纳税义务发生之日起十五日内申报缴纳，仅不能按固定期限而未适用按次时不径推按次锚点，路径未定时起算锚点未定但两路径期限天数均为十五日。 | `filingDeadline_days_always`, `filingDeadline_quarterly_anchor`, `filingDeadline_perOccurrence_anchor`, `filingDeadline_cannot_fixed_alone_not_perOccurrence`, `filingDeadline_undetermined_route` |

所引原文逐字核对仓库固定镜像逐条规范层。第2条纳税人、第4条不属于直接排放、第5条集中处理场所与固体废物、第12条暂予免征、第20条数据比对复核、第26条损害责任已有既有模块登记，本专题不重证。欠缺备案的效力后果、污染当量数排序并列名次处理、十五日期限的具体到期日历计算均待法学复核，未主张立法缺陷。
