## 关税法进出口货物完税价格（计税价格）确定

《中华人民共和国关税法》 · cn_05_066 · 2024-12-01 施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.CustomsDuty.DutiableValue` · 命名空间 `CnLaw.Semantics.Economic.CustomsDuty.DutiableValue`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 24.1 | 进口计税价格以成交价格、运抵输入地点起卸前的运输及相关费用、保险费三要素合取为基础（negated 主导），不臆算数额。 | `importDutyBase_established_iff`, `importDutyBase_negated_dominates` |
| 24.2 | 成交价格为买方实付应付、并按第25、26条调整后的价款总额，含直接与间接支付；实付应付与依法调整两项合取。 | `transactionValueAdjusted_established_iff`, `transactionValueAdjusted_negated_dominates` |
| 24.3（一） | 处置使用不受限制即满足；有限制但落入法律行政法规规定、转售地域、对价格无实质影响三类除外之一仍满足（除外择一，established 主导），但书不得静默抹去。 | `conditionNoRestriction_established_iff`, `conditionNoRestriction_exception_cures` |
| 24.3（四） | 无特殊关系，或有特殊关系但未影响成交价格即满足（择一）；有特殊关系且影响价格时不满足。 | `conditionNoSpecialRelation_established_iff`, `conditionNoSpecialRelation_influence_negates` |
| 24.3 | 四项条件整体合取，任一项否定即不得采用该成交价格（negated 主导）；各项但书由外部核定后传入。 | `transactionValueConditions_established_iff`, `transactionValueConditions_negated_dominates` |
| 25 | 计入费用须由买方负担、落入六类列举、且非购货佣金三项合取；购货佣金一律不计入（fail-closed 排除）。 | `includibleFee_established_iff`, `includibleFee_purchase_commission_excluded` |
| 26 | 不计入须落入三类列举且非保修费用；第（一）项保修费用除外——保修费用仍应计入，单列定理锁定。 | `nonIncludibleFee_established_iff`, `nonIncludibleFee_warranty_still_included` |
| 27.1 | 成交价格不符合第24条第3款条件或不能确定时启动估定（择一，established 主导）；均否定则不启动；「依次」为顺位门控，后位方法须前序不可得且本方法可得（fail-closed）。 | `appraisalTriggered_established_iff`, `appraisalTriggered_negated_only_both`, `methodAvailable_established_iff` |
| 27.2 | 纳税人申请调整第三、四项次序是裁量授权，申请与海关准许两项合取方生效；未核定准许时保持未定，不推定已调整。 | `reorderEffective_established_iff`, `reorderEffective_not_auto` |
| 28 | 三项目扣除仅在按第27条第1款第三项估定时适用（必要条件 fail-closed），非第三项估定时不扣除。 | `deductibleItem_established_iff`, `deductibleItem_not_method3` |
| 29.1/29.3 | 出口计税价格以成交价格、装载前运输及相关费用、保险费三要素合取为基础（与进口起卸前术语相对性分列）；出口关税不计入计税价格（对计入判断取反）。 | `exportDutyBase_established_iff`, `exportDutyBase_negated_dominates`, `exportTariffIncluded_iff_negated`, `exportTariffIncluded_default_excluded` |
| 30 | 出口估定触发仅「成交价格不能确定」（与第27条进口触发不同，术语相对性）；四种方法顺位复用第27条通用顺位计算。 | `exportAppraisalTriggered_identity`, `exportAppraisalTriggered_negated_no_appraisal` |

所引原文逐字核对财政部官网现行全文与仓库固定镜像逐条规范层（CnLawNational.N.Economic.S066，施行日 2024-12-01），全法72条。2024-04-26 第十四届全国人大常委会第九次会议通过，2024-12-01 施行。既有登记第11—14、19—23、44、50、51、66条（税率选择、措施货物税率、强制与退税期限、复议顺序）不重证，本专题条款区间与之不重叠。引文截断披露：第24条第3款、第25、26、27条第1款、第28、30条的镜像 quotation 止于引导句，法定列举项存入 externalFacts/scopeNote 而不伪造引文字句。事实未定时按强克莱尼三值语义传播，范围外返回未定而非义务否定；裁量授权（可以/可以申请）与羁束义务（应当/不得）分列，必要条件一律 fail-closed。待法学复核：三要素数额、四项条件但书的具体认定、六类/三类列举的归类、购货佣金与保修费用的界定、顺位中前序方法可得性、海关是否准许调整次序、第三项估定与否、出口关税是否已含入价款。
