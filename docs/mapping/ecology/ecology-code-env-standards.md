---

## 生态环境法典 · 生态环境质量与排放标准衔接（总则及污染防治编选条）

《中华人民共和国生态环境法典》（`cn_07_001`，2026-08-15 施行；固定语料锚点 `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`，原文逐条取自 `法律/生态环境法典/第0049条.md`、`第0153条.md` 至 `第0156条.md`、`第0158条.md`）。全国骨架：`CnLawNational/S/Ecology/S001`、`CnLawNational/N/Ecology/S001`。模块 [`CnLaw.Semantics.Ecology.EcologicalCode.EnvStandardsLinkage`](../../../CnLaw/Semantics/Ecology/EcologicalCode/EnvStandardsLinkage.lean)，命名空间 `CnLaw.Semantics.Ecology.EcologicalCode.EnvStandardsLinkage`。

本专题从第 40–60 条中选取具有私人主体硬义务与明确禁止的第 49 条（淘汰严重污染环境、破坏生态的技术、工艺、设备、材料、产品），并从第 148–159 条质量、排放标准与总量控制部分选取第 153–156、158 条。已由 `PollutionControlGeneral` 覆盖的第 150–152、157、162–164 条不重复建模，第 102、106、107 条不在本专题范围内；第 148、149、159 条以及第 40–48、50–60 条其余多为适用边界、方针宣示、机构职责或制度建设，不将其改写为私人禁止或私人义务。

| 条款 | 要件与边界 | 定理 |
| --- | --- | --- |
| 第 49 条第 3 款 | 生产者、进口者、销售者、使用者对列入国家综合性产业政策目录的设备、材料、产品，以及技术、工艺采用者对列入目录的技术、工艺，须在规定期限内停止生产、进口、销售、使用或采用；生产、进口、销售、使用、采用技术、采用工艺六类停止义务分别核定，任一义务适用而未按期停止即构成违反。 | `elimination_stop_breach_iff`、`elimination_stop_producer_enforced`、`elimination_stop_all_stopped_compliant`、`elimination_stop_all_inapplicable_compliant`、`elimination_stop_producer_unknown` |
| 第 49 条第 4 款 | 被淘汰的设备、材料、产品不得转让给他人使用；标的物属于被淘汰设备、材料、产品、发生转让、受让方为他人、供他人使用四项同时成立即违反；技术、工艺不扩张纳入本款对象。 | `elimination_transfer_iff`、`elimination_transfer_not_transferred_compliant`、`elimination_transfer_not_eliminated_compliant`、`elimination_transfer_unknown` |
| 第 153 条第 1 款 | 国家污染物排放标准由国务院生态环境主管部门制定；非该部门制定国家污染物排放标准，构成本款公权力配置越权。不为尚无制定行为者创设时限义务，不将该职责改写为私人义务。 | `national_standard_ultra_vires_iff`、`national_standard_by_ecology_dept_compliant` |
| 第 153 条第 2 款 | 省级人民政府仅可在国家标准未规定项目，或国家标准已规定但地方标准严于国家标准时制定地方污染物排放标准；违者成立制定越权。地方污染物排放标准一经制定即应报国务院生态环境主管部门备案，未备案成立备案义务违反；不制定地方标准不违法。 | `local_unlawful_iff`、`local_scope_authorized_iff`、`local_unprescribed_provincial_authorized`、`local_prescribed_not_stricter_unlawful`、`local_non_provincial_unlawful`、`local_not_made_no_breach`、`local_filing_breach_iff`、`local_filing_breach_even_if_unauthorized`、`local_filing_compliant`、`local_made_unknown_filing` |
| 第 154 条（并列根据读法） | 制定污染物排放标准以生态环境质量标准和经济、技术条件为根据，并反映排放特征、可接受生态环境风险、科学合理确定控制要求；六项并列独立要求，任一确定不成立即违反。 | `standard_basis_cumulative_iff`、`standard_basis_cumulative_missing_technical`、`standard_basis_cumulative_compliant` |
| 第 154 条（质量目标主导／经济技术条件权衡读法） | 以生态环境质量标准为根据，反映排放特征与可接受风险并科学合理确定控制要求，同时须将经济、技术条件纳入权衡；经济、技术条件未单独成立不当然违反。与上读法并列，冲突未定。 | `standard_basis_balancing_iff`、`standard_basis_balancing_quality_missing`、`standard_basis_balancing_reasoned_technical_gap`、`standard_basis_candidates_disagree` |
| 第 155 条第 2 款前句 | 重点污染物排放总量控制指标由国务院生态环境主管部门在征求有关部门和各省、自治区、直辖市人民政府意见后，会同国务院发展改革部门报国务院批准并下达实施；指标已下达而法定主体、征求、会同报批或批准程序未完成的，构成程序义务违反。 | `indicator_prerequisites_negated_iff`、`indicator_issuance_breach_iff`、`indicator_missing_consultation_breach`、`indicator_not_issued_no_breach`、`indicator_approved_compliant`、`indicator_unknown_procedure` |
| 第 155 条第 2 款后句 | 省、自治区、直辖市人民政府对国务院已下达的总量控制指标须分解落实，并控制或者削减本行政区域重点污染物排放总量；“控制或者削减”为析取要求，两项要求任一未落实即违反；指标未下达时不触发本款义务。 | `provincial_total_reduced_iff`、`provincial_decomposition_missing`、`provincial_reduction_missing`、`provincial_control_satisfies_reduction_branch`、`provincial_no_issued_indicators_no_breach`、`provincial_unknown_decomposition` |
| 第 155 条第 3 款 | 确定和分解总量控制指标的具体办法由国务院生态环境主管部门会同有关部门制定；具体办法已制定而非该部门会同有关部门制定的，越出本款权限配置；未制定不当然违法。 | `total_control_measures_breach_iff`、`total_control_measures_not_adopted_no_breach`、`total_control_measures_correct_actor_compliant` |
| 第 156 条 | 省、自治区、直辖市人民政府可以对国家确定的重点污染物之外的其他重点污染物排放实行总量控制；因“可以”并非义务，未实施不违法；已实施而主体、污染因子范围、质量状况根据或防治工作需要根据不成立的，越出本条授权；对全国重点污染物不得依本条另行实施。 | `other_pollutant_control_authorized_iff`、`other_pollutant_control_exercise_iff`、`other_pollutant_control_not_exercised`、`other_pollutant_control_national_key_excluded`、`other_pollutant_control_basis_missing`、`other_pollutant_control_condition_met`、`other_pollutant_control_unknown` |
| 第 158 条 | 对超过重点污染物排放总量控制指标或者未完成生态环境质量目标的地区，省级以上人民政府生态环境主管部门应当暂停审批该地区新增重点污染物排放总量的建设项目的生态环境影响报告书、报告表；主体、地区触发（二者择一）、项目在该地区、项目新增重点污染物总量及已审批任一环评文件同时成立即构成义务违反。 | `suspension_region_trigger_iff`、`suspension_approved_eia_iff`、`suspension_approval_breach_iff`、`suspension_total_control_trigger`、`suspension_quality_trigger`、`suspension_approval_breach_from_total_control`、`suspension_approval_breach_from_form`、`suspension_wrong_authority_compliant`、`suspension_no_trigger_compliant`、`suspension_outside_region_compliant`、`suspension_no_added_total_compliant`、`suspension_not_approved_compliant`、`suspension_unknown` |

**建模口径**　全部事实以 `FactStatus` 三值表示，未核定事实不推定为成立，也不推定为违法；否定结果只排除所问条件，不推出一般许可。第 49 条第 3、4 款是私人硬义务与明确禁止，直接按私人主体义务建模；第 153、155、156、158 条主要配置公权力主体、标准制定权限、总量指标程序与暂停审批义务，均按公权力法无授权不可为及程序义务建模，不改写成私人义务。第 153 条第 2 款“可以”、第 156 条“可以”均不编码为应当实施义务，未实施不构成违反；第 154 条各项根据、标准是否严于国家标准、目录范围、规定期限、项目新增排放总量、质量目标完成情况等开放要件均作为外部核定事实，不自行创设数值阈值或考核标准。

**解释并列与未决**　第 154 条“应当以生态环境质量标准和经济、技术条件为根据……科学合理确定”在解释上存在两种可接受读法：

1. `ecology-code-art154-cumulative-basis`（并列根据说，`.admissibleOpen`）：六项要素均为独立要件，经济技术条件未成立即违反；
2. `ecology-code-art154-quality-lead-balancing`（质量目标主导／经济技术条件权衡说，`.admissibleOpen`）：质量目标、排放特征、可接受风险与科学合理为独立要求，经济技术条件作为根据须纳入权衡而非独立否决。

二者在同一事实上可得出相反结论（`standard_basis_candidates_disagree` 提供具体见证：质量标准及其他要求成立、经济技术基础条件未单独成立但已纳入权衡时，并列根据说成立违反，权衡说不成立违反），故本模块并列保留两种候选解释，不单方择一；最终采纳与适用顺位待法学复核或有权解释。除此之外未发现其他必须并列保留的竞争性读法。

**公权力条款处理**　第 153 条第 1、2 款、第 155 条第 2 款前句与第 3 款、第 156 条、第 158 条涉及标准制定主体、地方标准权限与备案、总量指标批准下达程序、具体办法制定权限、省级政府裁量权及省级以上主管部门暂停审批义务，属于公权力运行与制度安排；模块只核对原文授权/义务边界，不将标准制定机关职责、总量指标批准职责或暂停审批职责建成私人义务。第 49 条第 1、2 款的淘汰制度与目录确定属制度及公权力安排，作为第 3、4 款背景法源，不在此转换为私人义务。

**待法学复核事项**　（1）第 154 条两种读法的关系、优先顺序及原文“根据”的规范性质，是否应由有权机关进一步明确；（2）第 153 条第 2 款国家标准“已作规定/未作规定”的逐项判断边界、“严于”在不同污染物项目、单位及标准形态下的比较口径，以及地方标准备案期限、程序与未备案后果；（3）第 155 条第 2 款“报国务院批准并下达实施”的主体与程序顺位（本模块按报国务院批准后下达理解）、“控制或者削减”是否仅需控制即可满足，以及区域总量核算口径与期间；（4）第 156 条“其他重点污染物”范围及“生态环境质量状况和污染防治工作需要”两项根据是否可为择一；（5）第 158 条“地区”边界、“新增重点污染物排放总量”核算口径、生态环境影响报告书与报告表的区分、是否存在其他法律特别规定，以及条款未规定例外的解释后果；（6）第 49 条“被淘汰”的时点认定、目录范围、“规定期限”与“转让给他人使用”的目的认定，是否及如何衔接其他法律；（7）上述条款的行政责任、民事责任、刑事责任、执法管辖与处罚竞合，本模块均未评价。

**本地核验**　已在本地核对 11 处 `SourceText` 引文与只读原文锚点逐字一致，`lake build` 通过且无禁用构造，63 条公开定理公理依赖限于 `{propext, Classical.choice, Quot.sound}`，语义架构审计 `ARCHITECTURE PASS` 0 问题，语义变异检查 `killed=22/22`（均为法源条号锚点回归控制）。本结果不构成独立法学复核，也不宣称全仓 CI 已通过。
