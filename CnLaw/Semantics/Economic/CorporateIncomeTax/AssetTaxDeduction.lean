import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国企业所得税法》第11条至第16条 ·
资产税务处理的税前扣除：固定资产折旧、无形资产摊销、长期待摊费用、
对外投资期间投资资产成本、存货成本与转让资产净值

2007-03-16 第十届全国人民代表大会第五次会议通过（主席令第六十三号），
2018-12-29 第十三届全国人大常委会第七次会议第二次修正（主席令第二十三号），
全法共60条。现行文本施行日 2018-12-29。
原文逐字核对中国人大网现行全文与仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S040 / CnLawNational.S.Economic.S040，
S040 版本标注 .inForce，施行日 2018-12-29，锚点 lexifina/china-law@8cfb75cfc5）。

本专题属第二章应纳税所得额第一节收入总额之外的「扣除与资产税务处理」
相关条款，只核第11—16条六条：
第11条固定资产折旧准予扣除与七类不得折旧情形（第（七）项开放兜底）；
第12条无形资产摊销准予扣除与四类不得摊销情形（第（四）项开放兜底）；
第13条长期待摊费用四类支出按规定摊销准予扣除（第（四）项开放列举）；
第14条对外投资期间投资资产成本不得扣除；
第15条使用或销售存货按规定计算成本准予扣除；
第16条转让资产净值准予扣除。

既有登记第2、3、9、10、18、28、37、54、55条（应纳税所得额主线、税率、
不征税收入、扣除要件、应纳税额、源泉扣缴与汇缴期限）与本专题条款区间不重叠。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第11条一款「按照规定计算的固定资产折旧，准予扣除」——准予是羁束许可，
   但「按规定计算」是必要条件（fail-closed）：未核定合规时保持未定，
   不臆断准予，也不臆断不准予。
2. 第11条二款七类不得折旧情形中，第（七）项「其他不得计算折旧扣除的固定资产」
   是开放兜底列举，不是穷尽清单；各具体类与兜底项以 or 主导合并，
   只有全部否定才判定不落入禁止清单；任一未定则整体未定，
   严禁收窄输入域把开放列举偷偷当作封闭枚举。
3. 第12条同构处理：摊销准予的「按规定计算」必要条件，以及四类不得摊销
   中第（四）项开放兜底，均按上述 fail-closed 与开放列举口径建模。
4. 第13条「按照规定摊销的，准予扣除」以「属于法定四类」与「按规定摊销」
   两项合取建模；第（四）项「其他应当作为长期待摊费用的支出」为开放列举，
   是否属于法定范围由外部核定，未核定时保持未定，不臆断。
5. 第14条「企业对外投资期间，投资资产的成本……不得扣除」——严格按
   术语相对性/范围外未定铁律：仅投资期间内禁止扣除成立；
   非投资期间本条不适用，能否扣除保持未定（undetermined），
   绝不把范围外编码为「禁止」，也不编码为「准予」（那需其他条款另行判断）。
6. 第15条「使用或者销售存货」中「或者」为择一关系（established 主导 or），
   「按照规定计算成本」为必要条件，二者合取。
7. 第16条「转让资产，该项资产的净值准予扣除」以转让事实为必要条件
   （fail-closed）：未转让或非转让事实未核定时不适用或保持未定。
8. 「准予扣除」与「不得扣除」是许可/禁止两类不同法律效果，分列建模；
   「固定资产折旧」「无形资产摊销」「存货成本」「投资资产成本」「资产净值」
   是不同扣除客体的独立概念，按术语相对性不归并为单一共享谓词。

事实一律按 Organization.FactStatus 强克莱尼三值语义：
negated 主导 and、established 主导 or、not 保持 undetermined；
范围外主体/期间返回未定（undetermined），不得编码为禁止或许可否定。
金额、折旧年限、摊销期间与净值具体数额均由外部核定，本模型不臆算。
-/

namespace CnLaw.Semantics.Economic.CorporateIncomeTax.AssetTaxDeduction
open CnLaw CnLaw.Organization

-- ==================== 第11条 固定资产折旧 ====================

/-- 第11条第1款：按规定计算的固定资产折旧准予扣除。 -/
@[legal_source] def srcArt11a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 11, "1"⟩
  quotation := "在计算应纳税所得额时，企业按照规定计算的固定资产折旧，准予扣除。"

/-- 第11条第2款：七类不得计算折旧扣除的固定资产（第（七）项开放兜底）。 -/
@[legal_source] def srcArt11b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 11, "2"⟩
  quotation := "下列固定资产不得计算折旧扣除：（一）房屋、建筑物以外未投入使用的固定资产；（二）以经营租赁方式租入的固定资产；（三）以融资租赁方式租出的固定资产；（四）已足额提取折旧仍继续使用的固定资产；（五）与经营活动无关的固定资产；（六）单独估价作为固定资产入账的土地；（七）其他不得计算折旧扣除的固定资产。"

/-- 折旧扣除的必要条件：按规定计算。未核定保持未定（fail-closed）。 -/
@[legal_model] def depreciationDeduction : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt11a
     methods := [.literal]
     conclusion := "企业按照规定计算的固定资产折旧准予在计算应纳税所得额时扣除；按规定计算是准予的必要条件。"
     scopeNote := "只判第11条一款的折旧扣除许可要件；不判断折旧年限、净残值等具体计算，不认定现实是否已按规定计算（外部事实）。未核定时保持未定，不臆断准予或不准予。" },
   fun computedProperly => computedProperly⟩

theorem depreciationDeduction_established_iff (a : FactStatus) :
    depreciationDeduction.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem depreciationDeduction_negated_blocks :
    depreciationDeduction.expected .negated = .negated := by decide

theorem depreciationDeduction_undetermined_stays :
    depreciationDeduction.expected .undetermined = .undetermined := by decide

/-- 落入禁止清单：前六类具体情形（specific）与第（七）项开放兜底（catchAll）择一。 -/
@[legal_model] def fixedAssetExcluded : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt11b
     methods := [.literal, .systematic]
     conclusion := "落入七类中任一类即不得计算折旧扣除；第（七）项为开放兜底，非穷尽列举。"
     scopeNote := "specific 表示是否落入前六类具体情形；catchAll 表示外部核定是否落入第（七）项开放兜底。二者择一（or 主导），不能把开放列举当作封闭枚举；任一未定则整体未定。" },
   fun specific catchAll => specific.or catchAll⟩

theorem fixedAssetExcluded_established_if_specific (c : FactStatus) :
    fixedAssetExcluded.expected .established c = .established := by
  cases c <;> decide

theorem fixedAssetExcluded_established_if_catchall (s : FactStatus) :
    fixedAssetExcluded.expected s .established = .established := by
  cases s <;> decide

theorem fixedAssetExcluded_negated_only_all :
    fixedAssetExcluded.expected .negated .negated = .negated := by decide

theorem fixedAssetExcluded_undetermined_if_any_open :
    fixedAssetExcluded.expected .negated .undetermined = .undetermined ∧
      fixedAssetExcluded.expected .undetermined .negated = .undetermined ∧
        fixedAssetExcluded.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 折旧准予扣除 = 按规定计算 且 未落入禁止清单。 -/
@[legal_model] def depreciationAllowed : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt11a
     methods := [.literal, .systematic]
     supporting := [⟨srcArt11b, .relatedProvision,
       "第11条第2款禁止清单是第1款准予扣除的例外，不得隐去。"⟩]
     conclusion := "固定资产折旧准予扣除须同时满足按规定计算且未落入七类禁止清单。"
     scopeNote := "两要件合取；开放兜底未核定导致整体未定时保持未定（fail-closed），不得臆断可扣除。" },
   fun computed excluded => computed.and excluded.not⟩

theorem depreciationAllowed_established_iff (c e : FactStatus) :
    depreciationAllowed.expected c e = .established ↔ c = .established ∧ e = .negated := by
  cases c <;> cases e <;> decide

theorem depreciationAllowed_negated_dominates (c e : FactStatus) :
    depreciationAllowed.expected .negated e = .negated ∧
      depreciationAllowed.expected c .established = .negated := by
  cases c <;> cases e <;> decide

theorem depreciationAllowed_open_exclusion_undetermined :
    depreciationAllowed.expected .established .undetermined = .undetermined := by decide

-- ==================== 第12条 无形资产摊销 ====================

/-- 第12条第1款：按规定计算的无形资产摊销费用准予扣除。 -/
@[legal_source] def srcArt12a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 12, "1"⟩
  quotation := "在计算应纳税所得额时，企业按照规定计算的无形资产摊销费用，准予扣除。"

/-- 第12条第2款：四类不得计算摊销费用扣除的无形资产（第（四）项开放兜底）。 -/
@[legal_source] def srcArt12b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 12, "2"⟩
  quotation := "下列无形资产不得计算摊销费用扣除：（一）自行开发的支出已在计算应纳税所得额时扣除的无形资产；（二）自创商誉；（三）与经营活动无关的无形资产；（四）其他不得计算摊销费用扣除的无形资产。"

/-- 摊销扣除的必要条件：按规定计算。 -/
@[legal_model] def amortizationDeduction : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt12a
     methods := [.literal]
     conclusion := "企业按照规定计算的无形资产摊销费用准予扣除；按规定计算是必要条件。"
     scopeNote := "只判第12条一款摊销扣除许可要件；摊销年限、具体数额由外部核定；未核定时保持未定。" },
   fun computedProperly => computedProperly⟩

theorem amortizationDeduction_established_iff (a : FactStatus) :
    amortizationDeduction.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem amortizationDeduction_negated_blocks :
    amortizationDeduction.expected .negated = .negated := by decide

theorem amortizationDeduction_undetermined_stays :
    amortizationDeduction.expected .undetermined = .undetermined := by decide

/-- 落入摊销禁止清单：前三类具体情形与第（四）项开放兜底择一。 -/
@[legal_model] def intangibleExcluded : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt12b
     methods := [.literal, .systematic]
     conclusion := "落入四类中任一类即不得计算摊销费用扣除；第（四）项为开放兜底。"
     scopeNote := "specific 为前三类具体情形，catchAll 为第（四）项开放兜底的外部核定结果；or 主导，任一未定则整体未定。" },
   fun specific catchAll => specific.or catchAll⟩

theorem intangibleExcluded_established_if_specific (c : FactStatus) :
    intangibleExcluded.expected .established c = .established := by
  cases c <;> decide

theorem intangibleExcluded_established_if_catchall (s : FactStatus) :
    intangibleExcluded.expected s .established = .established := by
  cases s <;> decide

theorem intangibleExcluded_negated_only_all :
    intangibleExcluded.expected .negated .negated = .negated := by decide

theorem intangibleExcluded_undetermined_if_any_open :
    intangibleExcluded.expected .negated .undetermined = .undetermined ∧
      intangibleExcluded.expected .undetermined .negated = .undetermined ∧
        intangibleExcluded.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 摊销准予扣除 = 按规定计算 且 未落入禁止清单。 -/
@[legal_model] def amortizationAllowed : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt12a
     methods := [.literal, .systematic]
     supporting := [⟨srcArt12b, .relatedProvision,
       "第12条第2款禁止清单是第1款准予扣除的例外。"⟩]
     conclusion := "无形资产摊销准予扣除须同时满足按规定计算且未落入四类禁止清单。"
     scopeNote := "两要件合取；开放兜底未核定导致整体未定时保持未定（fail-closed）。" },
   fun computed excluded => computed.and excluded.not⟩

theorem amortizationAllowed_established_iff (c e : FactStatus) :
    amortizationAllowed.expected c e = .established ↔ c = .established ∧ e = .negated := by
  cases c <;> cases e <;> decide

theorem amortizationAllowed_negated_dominates (c e : FactStatus) :
    amortizationAllowed.expected .negated e = .negated ∧
      amortizationAllowed.expected c .established = .negated := by
  cases c <;> cases e <;> decide

theorem amortizationAllowed_open_exclusion_undetermined :
    amortizationAllowed.expected .established .undetermined = .undetermined := by decide

-- ==================== 第13条 长期待摊费用 ====================

/-- 第13条：四类支出作为长期待摊费用按规定摊销准予扣除。镜像引文为引导句，
    四类列举见 externalFacts/scopeNote（镜像 quotation 到冒号为止）。 -/
@[legal_source] def srcArt13 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 13, "1"⟩
  quotation := "在计算应纳税所得额时，企业发生的下列支出作为长期待摊费用，按照规定摊销的，准予扣除："

/-- 长期待摊费用准予扣除 = 属于法定四类 且 按规定摊销。 -/
@[legal_model] def longTermDeferred : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt13
     methods := [.literal, .systematic]
     conclusion := "长期待摊费用按规定摊销准予扣除，须同时属于法定四类支出并按规定摊销。"
     scopeNote := "qualified 表示是否属于法定四类支出（含第（四）项开放兜底『其他应当作为长期待摊费用的支出』）的外部核定；amortized 表示是否按规定摊销。二者合取。第（四）项为开放列举，是否属于法定范围未核定时保持未定，不臆断。"
     externalFacts := [
       "第13条四项：已足额提取折旧的固定资产的改建支出；租入固定资产的改建支出；固定资产的大修理支出；其他应当作为长期待摊费用的支出。",
       "具体摊销年限与数额由行政法规和外部核定，" ] },
   fun qualified amortized => qualified.and amortized⟩

theorem longTermDeferred_established_iff (q a : FactStatus) :
    longTermDeferred.expected q a = .established ↔ q = .established ∧ a = .established := by
  cases q <;> cases a <;> decide

theorem longTermDeferred_negated_dominates (q a : FactStatus) :
    longTermDeferred.expected .negated a = .negated ∧
      longTermDeferred.expected q .negated = .negated := by
  cases q <;> cases a <;> decide

theorem longTermDeferred_open_item_undetermined :
    longTermDeferred.expected .undetermined .undetermined = .undetermined ∧
      longTermDeferred.expected .undetermined .established = .undetermined := by
  decide

-- ==================== 第14条 投资资产成本 ====================

/-- 第14条：对外投资期间投资资产成本不得扣除。 -/
@[legal_source] def srcArt14 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 14, "1"⟩
  quotation := "企业对外投资期间，投资资产的成本在计算应纳税所得额时不得扣除。"

/-- 投资资产成本扣除状态：仅投资期间内禁止成立，范围外保持未定。
    输出表示"本条下能否扣除"：投资期间内为 negated（不得扣除），
    非投资期间与未核定均为 undetermined（本条不适用/未核，绝不编码为禁止或准予）。 -/
@[legal_model] def investmentCostNotDeductible : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt14
     methods := [.literal, .systematic]
     conclusion := "企业对外投资期间，投资资产的成本不得在计算应纳税所得额时扣除；非投资期间本条不适用。"
     scopeNote := "输入为是否处于对外投资期间。投资期间内输出 negated 表示本条禁止扣除成立；非投资期间输出 undetermined 表示本条不适用、能否扣除需其他条款另行判断，不得编码为禁止也不得编码为准予（范围外未定铁律）。是否处于投资期间由外部核定。" },
   fun duringInvestment =>
     match duringInvestment with
     | .established => .negated
     | .negated => .undetermined
     | .undetermined => .undetermined⟩

theorem investmentCost_negated_during_investment :
    investmentCostNotDeductible.expected .established = .negated := by decide

theorem investmentCost_undetermined_outside_investment :
    investmentCostNotDeductible.expected .negated = .undetermined := by decide

theorem investmentCost_undetermined_when_unknown :
    investmentCostNotDeductible.expected .undetermined = .undetermined := by decide

-- ==================== 第15条 存货成本 ====================

/-- 第15条：使用或者销售存货，按规定计算的存货成本准予扣除。 -/
@[legal_source] def srcArt15 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 15, "1"⟩
  quotation := "企业使用或者销售存货，按照规定计算的存货成本，准予在计算应纳税所得额时扣除。"

/-- "使用或者销售"择一关系。 -/
@[legal_model] def inventoryUseOrSale : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt15
     methods := [.literal]
     conclusion := "存货使用或者销售为择一关系，任一成立即满足条件。"
     scopeNote := "used 表示已使用，sold 表示已销售；二者择一（or 主导）。仅二者均否定才不满足；任一未定则整体未定。" },
   fun used sold => used.or sold⟩

theorem inventoryUseOrSale_established_if_either (u s : FactStatus) :
    inventoryUseOrSale.expected .established s = .established ∧
      inventoryUseOrSale.expected u .established = .established := by
  cases u <;> cases s <;> decide

theorem inventoryUseOrSale_negated_only_both :
    inventoryUseOrSale.expected .negated .negated = .negated := by decide

theorem inventoryUseOrSale_undetermined_if_any_open :
    inventoryUseOrSale.expected .negated .undetermined = .undetermined ∧
      inventoryUseOrSale.expected .undetermined .negated = .undetermined ∧
        inventoryUseOrSale.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 存货成本准予扣除 = （使用或销售）且 按规定计算成本。 -/
@[legal_model] def inventoryCostDeduction : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt15
     methods := [.literal, .systematic]
     supporting := [⟨inventoryUseOrSale.reading.source, .relatedProvision,
       "使用或销售择一关系是存货成本扣除的前提。"⟩]
     conclusion := "存货成本准予扣除须同时满足使用或销售存货、并按规定计算成本。"
     scopeNote := "两要件合取；任一未定则整体未定（fail-closed）。不判断存货成本具体数额。" },
   fun useOrSale computedProperly => useOrSale.and computedProperly⟩

theorem inventoryCostDeduction_established_iff (u c : FactStatus) :
    inventoryCostDeduction.expected u c = .established ↔
      u = .established ∧ c = .established := by
  cases u <;> cases c <;> decide

theorem inventoryCostDeduction_negated_dominates (u c : FactStatus) :
    inventoryCostDeduction.expected .negated c = .negated ∧
      inventoryCostDeduction.expected u .negated = .negated := by
  cases u <;> cases c <;> decide

theorem inventoryCostDeduction_undetermined_stays :
    inventoryCostDeduction.expected .established .undetermined = .undetermined ∧
      inventoryCostDeduction.expected .undetermined .undetermined = .undetermined := by
  decide

-- ==================== 第16条 转让资产净值 ====================

/-- 第16条：企业转让资产，该项资产的净值准予扣除。 -/
@[legal_source] def srcArt16 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 16, "1"⟩
  quotation := "企业转让资产，该项资产的净值，准予在计算应纳税所得额时扣除。"

/-- 转让资产净值扣除：转让事实为必要条件（fail-closed）。 -/
@[legal_model] def transferDeduction : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt16
     methods := [.literal]
     conclusion := "企业转让资产时该项资产的净值准予扣除；转让事实是必要条件。"
     scopeNote := "只判第16条转让情形下的净值扣除许可；净值具体数额由外部核定；未发生转让则本条不适用，转让事实未核定时保持未定。" },
   fun transferred => transferred⟩

theorem transferDeduction_established_iff (a : FactStatus) :
    transferDeduction.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem transferDeduction_negated_blocks :
    transferDeduction.expected .negated = .negated := by decide

theorem transferDeduction_undetermined_stays :
    transferDeduction.expected .undetermined = .undetermined := by decide

end CnLaw.Semantics.Economic.CorporateIncomeTax.AssetTaxDeduction
