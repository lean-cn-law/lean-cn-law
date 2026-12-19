## 企业所得税法税收优惠（第29—36条）

《中华人民共和国企业所得税法》 · cn_05_040 · 2018-12-29 施行 · 核对 2026-12-19

模块 `CnLaw/Semantics/Economic/CorporateIncomeTax/TaxIncentives.lean` · 命名空间 `CnLaw.Semantics.Economic.CorporateIncomeTax.TaxIncentives`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 29.1 | 本条减征免征授权只及于属于地方分享的企业所得税部分（「可以决定」裁量许可，非必须批准）；中央分享部分不在本条范围——本条不适用，非禁止减免；归属未核定保持未定。 | `localShareScope_established_iff, localShareScope_negated_out_of_scope, localShareScope_undetermined_stays` |
| 29.2 | 自治州、自治县层级决定的报批义务适用当且仅当由该层级作出；自治区本级为省级不在列举内，其是否另需报批属范围外未定。 | `subprovincialApprovalDuty_established_iff, subprovincialApprovalDuty_negated_not_applicable, subprovincialApprovalDuty_undetermined_stays` |
| 29 | 自治州、自治县减征免征生效 = 已作出决定 且 已获省级政府批准（合取，批准为必要条 fail-closed）；任一未定则整体未定。 | `countyReductionEffective_established_iff, countyReductionEffective_negated_dominates, countyReductionEffective_undetermined_stays` |
| 30 | 研发费用或安置残疾人员及国家鼓励安置的其他就业人员工资两类支出择一（established 主导 or），可加计扣除（裁量许可）；第（二）项开放列举外部核定。 | `superDeductionEligible_established_if_either, superDeductionEligible_negated_only_both, superDeductionEligible_undetermined_if_any` |
| 31 | 创投抵扣资格 = 适格创业投资企业主体 且 从事国家重点扶持鼓励的创业投资（合取）；「一定比例」外置不臆算。 | `ventureCapitalCreditEligible_established_iff, ventureCapitalCreditEligible_negated_dominates, ventureCapitalCreditEligible_undetermined_stays` |
| 32.1 | 「确需加速折旧」是适用本条的必要条件（fail-closed）；「技术进步等原因」的「等」为开放列举外部核定。 | `acceleratedDepreciationEligible_established_iff, acceleratedDepreciationEligible_negated_blocks, acceleratedDepreciationEligible_undetermined_stays` |
| 32.2 | 缩短折旧年限或采取加速折旧方法择一（established 主导 or）；不判断加速后具体年限或方法合规性。 | `acceleratedMethodChoice_established_if_either, acceleratedMethodChoice_negated_only_both, acceleratedMethodChoice_undetermined_if_any` |
| 33 | 减计收入资格 = 综合利用资源 且 产品符合国家产业政策规定（合取，negated 主导 and）；产业政策符合作外部核定。 | `resourceIncomeReduction_established_iff, resourceIncomeReduction_negated_dominates, resourceIncomeReduction_undetermined_stays` |
| 34 | 所购设备落入环保、节能节水、安全生产等专用设备（「等」开放列举外部核定）方可按一定比例税额抵免；比例外置不臆算。 | `equipmentTaxCreditEligible_established_iff, equipmentTaxCreditEligible_negated_blocks, equipmentTaxCreditEligible_undetermined_stays` |
| 35 | 授权转致条款：具体办法由国务院规定，本法文本不含可直接适用的优惠内容，对其查询恒为未定，严禁臆造具体优惠。 | `specificMeasuresByStateCouncil_always_undetermined` |
| 36.1 | 触发条件二择一：国民经济和社会发展的需要 或 突发事件等对企业经营重大影响（established 主导 or，「等」开放列举）。 | `specialPolicyTrigger_established_if_either, specialPolicyTrigger_negated_only_both, specialPolicyTrigger_undetermined_if_any` |
| 36.2 | 国务院制定专项优惠政策须报全国人大常委会备案（程序要件）；制定属「可以」裁量，不臆断必然制定。 | `specialPolicyFilingDuty_established_iff, specialPolicyFilingDuty_negated_not_applicable, specialPolicyFilingDuty_undetermined_stays` |

所引原文逐字核对国家税务总局政策法规库与 12366 平台现行全文，并与仓库固定逐条规范层镜像（CnLawNational.N.Economic.S040 / S.Economic.S040，s_29—s_36 均 .inForce，施行日 2018-12-29）双向一致，全法 60 条。2007-03-16 通过（主席令第六十三号），2018-12-29 第二次修正（主席令第二十三号）。镜像元数据：第29—34、36条标注 .discretionaryMay（「可以」裁量授权），第35条无标注（「由国务院规定」羁束授权）。既有登记第2、3、9、10、18、28、37、54、55条与在审 feat PR（第4、5、6、7、8、11—16、19、22条）均不触及本区间。第30条第（二）项「国家鼓励安置的其他就业人员」、第32条「技术进步等原因」、第34条「……等专用设备」、第36条「突发事件等原因」的「等」均为开放列举，是否落入由外部核定，不臆断穷尽；第31、34条「一定比例」为外置参数，不臆算。第29条中央分享部分不在本条减征免征授权范围——编码为「本条授权不及于」而非「禁止减免」，其减免须依其他条款判断。第35条为授权转致条款，本法文本不含具体优惠内容，查询恒为未定。事实未定按强克莱尼三值语义传播；「可以」（裁量许可）与「须/由……规定」（羁束义务/授权）分列，减征免征、加计扣除、抵扣应纳税所得额、减计收入、税额抵免、专项优惠政策等优惠方式按术语相对性分列。待法学复核：开放列举项的具体归入、减免与优惠的裁量行使标准、抵扣/抵免比例、自治区本级是否另需报批、国务院专项优惠的备案认定。
