## 企业所得税法资产税务处理的税前扣除（第11—16条）

《中华人民共和国企业所得税法》 · cn_05_040 · 2018-12-29 施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.CorporateIncomeTax.AssetTaxDeduction` · 命名空间 `CnLaw.Semantics.Economic.CorporateIncomeTax.AssetTaxDeduction`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 11.1 | 固定资产折旧按规定计算确立方准予扣除（羁束许可的必要条件，fail-closed）；未按规定计算或合规性未核定分别阻断/保持未定。 | `depreciationDeduction_established_iff, depreciationDeduction_negated_blocks, depreciationDeduction_undetermined_stays` |
| 11.2 | 七类不得折旧情形：前六类具体列举与第（七）项开放兜底择一（or 主导），全部否定才不落入禁止清单，任一未定则整体未定（开放列举不臆断穷尽）。 | `fixedAssetExcluded_established_if_specific, fixedAssetExcluded_established_if_catchall, fixedAssetExcluded_negated_only_all, fixedAssetExcluded_undetermined_if_any_open` |
| 11 | 折旧准予扣除 = 按规定计算 且 未落入禁止清单（negated 主导 and）；开放兜底未核定时保持未定、fail-closed。 | `depreciationAllowed_established_iff, depreciationAllowed_negated_dominates, depreciationAllowed_open_exclusion_undetermined` |
| 12.1 | 无形资产摊销按规定计算确立方准予扣除（必要条件下羁束许可，fail-closed）。 | `amortizationDeduction_established_iff, amortizationDeduction_negated_blocks, amortizationDeduction_undetermined_stays` |
| 12.2 | 四类不得摊销情形：前三类具体列举与第（四）项开放兜底择一（or 主导），全部否定才不落入禁止清单，任一未定则整体未定。 | `intangibleExcluded_established_if_specific, intangibleExcluded_established_if_catchall, intangibleExcluded_negated_only_all, intangibleExcluded_undetermined_if_any_open` |
| 12 | 摊销准予扣除 = 按规定计算 且 未落入禁止清单（negated 主导 and）；开放兜底未核定时保持未定。 | `amortizationAllowed_established_iff, amortizationAllowed_negated_dominates, amortizationAllowed_open_exclusion_undetermined` |
| 13 | 长期待摊费用准予扣除 = 属于法定四类支出 且 按规定摊销（合取）；第（四）项『其他应当作为长期待摊费用的支出』为开放列举，是否属于法定范围未核定时保持未定，不臆断。 | `longTermDeferred_established_iff, longTermDeferred_negated_dominates, longTermDeferred_open_item_undetermined` |
| 14 | 对外投资期间投资资产成本不得扣除；非投资期间本条不适用，能否扣除保持未定——不编码为禁止，也不编码为准予（范围外未定铁律）。 | `investmentCost_negated_during_investment, investmentCost_undetermined_outside_investment, investmentCost_undetermined_when_unknown` |
| 15 | 存货成本准予扣除 =（使用或销售）且 按规定计算成本；『或者』择一（established 主导 or），两要件合取（negated 主导 and），任一未定则整体未定。 | `inventoryUseOrSale_established_if_either, inventoryUseOrSale_negated_only_both, inventoryUseOrSale_undetermined_if_any_open, inventoryCostDeduction_established_iff, inventoryCostDeduction_negated_dominates, inventoryCostDeduction_undetermined_stays` |
| 16 | 转让资产时净值准予扣除，转让事实为必要条件（fail-closed）；未转让或未核定不适用/保持未定。 | `transferDeduction_established_iff, transferDeduction_negated_blocks, transferDeduction_undetermined_stays` |

所引原文逐字核对中国人大网现行全文与仓库固定镜像逐条规范层（CnLawNational.N.Economic.S040 / S.Economic.S040，施行日 2018-12-29，锚点 lexifina/china-law@8cfb75cfc5），全法 60 条。2007-03-16 通过（主席令第六十三号），2018-12-29 第二次修正（主席令第二十三号）。既有登记第2、3、9、10、18、28、37、54、55条（应纳税所得额主线、税率、不征税收入、扣除要件、应纳税额、源泉扣缴与汇缴期限）及在审 feat PR（第4、5、6、7、8、22条）与本专题条款区间不重叠。第11/12条禁止清单的开放兜底项（第（七）/第（四）项）、第13条第（四）项开放列举均由外部核定，未核定时保持未定、fail-closed。事实未定时按强克莱尼三值语义传播，范围外（第14条非投资期间）保持未定而非编码为禁止或准予；羁束许可（准予扣除）与禁止（不得扣除）分列，必要条件一律 fail-closed。待法学复核：『按照规定计算』的具体合规标准、开放兜底项的具体归入、是否处于对外投资期间的认定、长期待摊费用第（四）项的法定范围、资产净值的计算口径。
