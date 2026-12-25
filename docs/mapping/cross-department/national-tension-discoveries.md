# 法条与 Lean 4 声明映射：全国 300 部现行法律规范张力跨部门新发现

> 本分片由 `python scripts/sync_registry.py --sync-mapping` 自动汇总至 [`docs/legal-mapping.md`](../../legal-mapping.md)。
> 模块 `CnLaw.Findings.NationalTensionDiscoveries`，命名空间 `CnLaw.Findings.NationalTensionDiscoveries`。

## 全国 300 部现行法律 2,079 组同主体规范张力全量筛查的四项跨部门典型发现

对全国 300 部现行法律逐条原文规范库导出的全部 2,079 组同法同主体规范张力候选完成逐组复核去重后，从仓库既有 770 项复核总清单尚未收录的新线索中，选取横跨民法商法、社会法与诉讼程序法且官方逐字全文均已锁定于仓内 `corpus/` 语料的四项典型跨条文张力，在纯 Lean 4.36.0 内核中建立精确算术与逻辑模型，并统一通过 `CnLaw.Kernel.Interpretation` 并列字面冲突读法与体系目的消解读法（全部结论作为待法学专家复核的张力对照，不替代人工法学定性）。[Lean 模型](../../../CnLaw/Findings/NationalTensionDiscoveries.lean)

| 涉及法律、版本与官方语料 | 规范张力、正常对照与多解释边界 | Lean 公开定理（`CnLaw.Findings.NationalTensionDiscoveries.*`） |
|---|---|---|
| 《公司法》（2023 修订，2024-07-01 施行）第 224 条第 3 款、第 225 条第 1 款（[`corpus/company_law.md`](../../../corpus/company_law.md)） | 简易减资弥补亏损中，“同比例减少出资额”与“不得免除股东缴纳出资义务”在实缴比例不对称且亏损超过较低实缴比对应总额时形成纯算术死锁（如甲实缴 50 万元、乙实缴 0 元、亏损 40 万元无自然数解）；同步证成同比例实缴时的正常有解对照、全体股东另有约定突破同比例的恒有解定理，以及默认同比例与学理定向核减实缴读法的精确分歧。 | `company_art224_art225_asymmetric_paid_deadlock`、`company_art224_art225_witness_valid_and_deadlocked`、`company_art224_art225_symmetric_control_solvable`、`company_art224_unanimous_override_always_solvable`、`company_art224_art225_interpretations_disagree` |
| 《劳动合同法》（2012 修正，2013-07-01 施行）第 21 条、第 40 条第（三）项（[`corpus/labor_contract_law.md`](../../../corpus/labor_contract_law.md)） | 第 21 条试用期解雇封闭列举仅含第 39 条和第 40 条第（一）（二）项，字面遗漏第 40 条第（三）项客观情势重大变化，导致同一裁撤情形下正式员工可解除、试用期员工按字面反不得解除；同步证成第 40 条第（二）项无倒挂对照、补齐第 40 条第（三）项后的无倒挂性质，以及字面闭合列举与举重以明轻体系读法的分歧。 | `labor_art21_art40_item3_reverse_protection_inversion`、`labor_art21_art40_item2_no_inversion`、`labor_art21_patched_no_reverse_protection`、`labor_art21_art40_interpretations_disagree` |
| 《刑事诉讼法》（2018 修正，2018-10-26 施行）第 236 条第 2 款、第 238 条、第 239 条（[`corpus/national/cn_09_001/articles/第236条.md`](../../../corpus/national/cn_09_001/articles/第236条.md)、[`第238条.md`](../../../corpus/national/cn_09_001/articles/第238条.md)） | 依第 236 条第 1 款第（三）项发回重审后再次上诉，若原审重审时触犯第 238 条严重违反法定诉讼程序（如未依第 239 条另行组成合议庭），第 238 条强制“应当发回重审”与第 236 条第 2 款刚性“不得再发回重审”无合法裁判出口；同步证成首次上诉与重审程序合法两组正常对照，并精确刻画程序正义优位与审限终局优位两种读法的唯一分歧条件。 | `crimProc_art236_art238_literal_deadlock`、`crimProc_first_appeal_procedural_defect_consistent`、`crimProc_post_remand_clean_procedure_consistent`、`crimProc_art236_art238_priorities_disagree_exactly_on_deadlock` |
| 《民法典》（2020 通过，2021-01-01 施行）第 409 条第 1 款、第 422 条（[`corpus/civil_code_property.md`](../../../corpus/civil_code_property.md)） | 同章普通抵押权变更（第 409 条第 1 款）允许经其他抵押权人书面同意后对其他抵押权人产生不利影响，而最高额抵押权变更（第 422 条）字面漏列“未经其他抵押权人书面同意的”但书；同步证成无不利影响或未获同意时的完全一致对照、字面与体系解释分歧，以及单一字面禁令不具跨解释稳健性的元定理。 | `civilCode_art409_art422_written_consent_asymmetry`、`civilCode_art409_art422_agree_without_consent_or_adverse`、`civilCode_art409_art422_interpretations_disagree`、`civilCode_art422_literal_ban_not_robust_across_interpretations` |
