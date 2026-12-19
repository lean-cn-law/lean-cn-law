## 预算法中央债务余额限额、预算周转金与预算稳定调节基金、结转资金转结余、预备费动用、周转金管理、执行中新政策安排与预算调整决定

《中华人民共和国预算法》 · cn_05_019 · 2018-12-29 修正公布 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.Budget.DebtFundsAndAdjustment` · 命名空间 `CnLaw.Semantics.Economic.Budget.DebtFundsAndAdjustment`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 34.2 | 中央一般公共预算举借债务实行余额管理，余额规模不得超过全国人民代表大会批准的限额。限额按年度外部配置，条文不保证各年度恒同；批准确立、余额与限额非负且余额不超过限额时剩余限额空间为限额减余额，余额、限额与剩余空间一律以整数分计；恰达限额时空间为零，余额差限额一分时空间为一分、超限额一分时不产生结果。余额超过限额、负余额、限额未批准或者批准未定时不产生结果，不编码为零空间；余额越大剩余空间越小。 | `debtHeadroom_formula`, `debtHeadroom_at_limit_zero`, `debtHeadroom_over_limit_none`, `debtHeadroom_boundary_fen`, `debtHeadroom_invalid_or_unapproved_none`, `debtHeadroom_years_may_differ`, `debtHeadroom_monotone_balance` |
| 41 | 预算周转金按照国务院的规定设置、用于调剂预算年度内季节性收支差额；预算稳定调节基金按照国务院的规定设置、用于弥补以后年度预算资金的不足。两基金各有独立的按照国务院规定设置事实，一基金已设置不代替另一基金：周转金已设置而稳定调节基金未设置时，只有周转金用途可成立，反之亦然。两种用途分别成立、互不替代；本基金设置未定时其用途未定，设置被否定时其用途不成立，另一基金的设置状态不污染本基金用途。 | `fundPurpose_working_iff`, `fundPurpose_stabilization_iff`, `fundPurpose_purposes_distinct`, `fundPurpose_setups_independent`, `fundPurpose_undetermined` |
| 42.1 | 连续两年未用完的结转资金应当作为结余资金管理：「连续两年」按连续未用完的预算年度个数计数，不转成流逝时长；未用完确立且连续年度个数达到两个预算年度时触发，恰两个在内、只有一个在外、三个在内。未用完未定且个数达到两个时未定，个数只有一个时不触发且不因未用完未定而改变；起算年度认定待法学复核。 | `carryoverToSurplus_established_iff`, `carryoverToSurplus_boundary`, `carryoverToSurplus_undetermined` |
| 64 | 各级预算预备费的动用方案由本级政府财政部门提出、报本级政府决定，两步均确立时程序成立，任一步被否定即不成立，一步未定且无否定步时未定，已有否定步时未定不改变否定结论。 | `reserveUseProcedure_established_iff`, `reserveUseProcedure_negated_iff`, `reserveUseProcedure_undetermined` |
| 65 | 各级预算周转金由本级政府财政部门管理、不得挪作他用：管理主体确立且未挪用时合规，挪作他用确立即不合规且不因管理主体未定而受阻，未挪用未定时合规性未定。 | `workingCapitalCustody_established_iff`, `workingCapitalCustody_diversion_negates` |
| 68 | 预算执行中增加财政收入、增加财政支出、减少财政收入三类新政策并列，任一类确立且必须作出、需要进行预算调整均确立时，应当在预算调整方案中作出安排，一类确立不因其他类未定而受阻；必须作出被否定时安排义务不成立。「一般不制定」为原则性表述，不编码为绝对禁止。 | `newPolicyArrangement_established_iff`, `newPolicyArrangement_independent_types`, `newPolicyArrangement_undetermined` |
| 70 | 未经第六十九条规定的程序，各级政府不得作出预算调整的决定，第六十九条第7款并明示未经批准不得调整预算：决定门控合取程序履行与方案批准，两者均确立才许可；程序已履行但方案未批准时不许可、已作出决定时纠正触发成立，应当被责令改变或者撤销，与仓内既有未获批准即受阻模型一致。程序与批准均确立时不触发纠正；任一环节未定且已作出决定时纠正触发未定；经批准的预算调整方案应当严格执行，未批准时严格执行义务不成立。 | `budgetAdjustment_permitted_iff`, `budgetAdjustment_correction_iff`, `budgetAdjustment_unapproved_not_permitted`, `budgetAdjustment_undetermined`, `budgetAdjustment_no_correction_when_gate_met` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S019），全法共101条。既有登记第35、40、44、52、66、67、69、71、80条不重证，第69条仅作第70条转致前提。事实未定时按强克莱尼三值语义传播，未定只在可能影响结果时使结果未定。待法学复核：债务限额的年度批准与余额口径；连续两年未用完的起算口径；第68条「一般不制定」的例外范围；责令改变与撤销之间的选择。
