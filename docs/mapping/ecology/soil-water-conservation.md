## 《水土保持法》：生产建设项目义务与法律责任（第25–28、32、48、49、52–57条）

**核对日期**：2026-12-29 · **固定镜像版本**：`lexifina/china-law@8cfb75cfc5`（`cn_07_009` 2010-12-25 修订，2011-03-01 施行）

模块：
- [`CnLaw/Semantics/Ecology/SoilAndWaterConservation/ProductionProjects.lean`](../../../CnLaw/Semantics/Ecology/SoilAndWaterConservation/ProductionProjects.lean)（命名空间 `CnLaw.Semantics.Ecology.SoilAndWaterConservation.ProductionProjects`）
- [`CnLaw/Semantics/Ecology/SoilAndWaterConservation/Liability.lean`](../../../CnLaw/Semantics/Ecology/SoilAndWaterConservation/Liability.lean)（命名空间 `CnLaw.Semantics.Ecology.SoilAndWaterConservation.Liability`）

全国覆盖登记分片：[`data/semantic_coverage/soil-water-conservation.json`](../../../data/semantic_coverage/soil-water-conservation.json)（登记 13 条、38 条定理；第 51 条已由 `data/semantic_coverage/findings.json` 登记至 `CnLaw.Findings.NationalAudit.Ecological`，本专题不重复登记；第 20、23、37 条已由同目录下 `SlopeCultivation` 模块与 `data/semantic_coverage/slope-cultivation.json` 登记，条号零重叠）。

### 一、生产建设项目义务（第三、四章）

| 条款 | 前提、后果与边界 | 证明 |
| --- | --- | --- |
| 第 25 条第 1 款 | 位于山区、丘陵区、风沙区或水土保持规划确定的易发生水土流失的其他区域，且可能造成水土流失时，触发水土保持方案编制与报批义务；任一明确否定时排除，无明确否定且存在待核要件时返回待核。 | `schemeRequired_established_iff`、`schemeRequired_negated_iff` |
| 第 25 条第 3 款 | 方案经批准后，地点规模发生重大变化或措施需要作出重大变更时，均须报原审批机关批准；两项变更均明确否定或方案未获批时排除。 | `majorChangeReapproval_established_iff`、`majorChangeReapproval_negated_iff` |
| 第 26 条 | 依法应当编制水土保持方案，且未编制或未经水行政主管部门批准的，不得开工建设。 | `commencementBar_established_iff`、`commencementBar_negated_iff` |
| 第 27 条 | 依法应当编制方案的项目，水土保持设施未经验收或验收不合格的，不得投产使用。 | `commissioningBar_established_iff`、`commissioningBar_negated_iff` |
| 第 28 条 | 两分量分别输出：（1）依法应编方案且有排弃物即须综合利用；（2）另须同时具备不能综合利用且确需废弃，才触发专门存放地堆放义务。 | `wasteDisposal_utilize_iff`、`wasteDisposal_designatedSite_iff`、`wasteDisposal_components_separate` |
| 第 32 条第 1、2 款 | 两分量分别输出：（1）造成水土流失即触发治理义务；（2）位于易发生区域、损坏设施地貌植被且不能恢复原有水土保持功能时，另行触发水土保持补偿费缴纳义务。 | `restorationAndFee_restore_iff`、`restorationAndFee_fee_iff`、`restorationAndFee_mixed_witness` |

### 二、法律责任（第六章，不含已登记的第 51 条）

全部金额以精确整数“分”计（1 元 = 100 分），面积以非负整数平方米计，体积以非负整数立方米计，滞纳日数以非负整数日计。任一计量参数缺失时返回待核，不补零。

| 条款 | 法定区间、程序条件与跨条对比 | 证明 |
| --- | --- | --- |
| 第 48 条 | 危险区或易发区取土、挖砂、采石：个人 1,000–10,000 元，单位 20,000–200,000 元（含端点，单位为个人的 20 倍）。 | `art48FineAdmissible_iff`、`art48_unit_is_twenty_times_individual`、`art48_tight_boundaries` |
| 第 49 条 | 陡坡地或植物保护带违规开垦开发：按面积对个人处每平方米 2 元以下、对单位处每平方米 10 元以下罚款（含端点，条文为“可以”处罚）。 | `art49FineAdmissible_iff`、`art49_tight_boundaries` |
| 第 52 条 | 林区采伐未依法采取防流失措施即责令限期改正；造成水土流失的，按流失面积处每平方米 2–10 元罚款（含端点）。 | `art52Sanction_order_iff`、`art52Sanction_fine_iff`、`art52_witnesses` |
| 第 53 条 | 命中三项方案报批违法情形之一即责令停止并限期补办；逾期不补办手续方处 50,000–500,000 元罚款（含端点）。 | `art53Sanction_order_iff`、`art53Sanction_fine_iff`、`art53_vs_art54_overdue_asymmetry` |
| 第 54 条 | 水土保持设施未经验收或验收不合格投产使用的，无逾期前置，直接责令停产使用并处 50,000–500,000 元罚款（含端点）。 | `art54Sanction_order_iff`、`art54Sanction_fine_iff`、`art53_vs_art54_overdue_asymmetry` |
| 第 55 条 | 专门存放地外倾倒弃渣：按倾倒数量处每立方米 10–20 元罚款（含端点）；逾期仍不清理方可指定代为清理。 | `art55Sanction_fine_iff`、`art55Sanction_substitute_iff`、`art55_witnesses` |
| 第 56 条 | 造成水土流失不进行治理即责令限期治理；逾期仍不治理方可指定代为治理。 | `art56Sanction_order_iff`、`art56Sanction_substitute_iff`、`art56_witnesses` |
| 第 57 条 | 拒缴补偿费即责令限期缴纳；逾期不缴时按字面每日加收滞纳部分万分之五滞纳金（精确交叉相乘），可处应缴费 3 倍以下罚款。当滞纳日数超过 2,000 日时字面滞纳金超出本金（2,000 日恰好等于本金）。 | `art57Sanction_order_iff`、`art57Sanction_lateFee_iff`、`art57Sanction_fine_iff`、`art57_witnesses`、`art57_literal_late_fee_exceeds_principal_iff` |

### 三、边界说明与待法学复核事项

- **未纳入范围**：第 25 条第 1 款无力编制时的委托义务与第 4 款部门规章授权；第 32 条第 3 款财务会计处理；第 48 条没收违法所得；第 53 条责任人员处分；第 55、56 条代履行费用承担核算；各省具体实施办法与裁量基准。
- **跨条与跨法提示（不预设为立法技术瑕疵，待法学复核）**：
  1. 第 53 条与第 54 条同为 50,000–500,000 元罚款区间，但前者须“逾期不补办手续”，后者无逾期前置即可并罚，属于现行文本明确差异；
  2. 第 57 条字面日万分之五滞纳金在逾期超过 2,000 日后超出本金，与晚于本法施行的《行政强制法》（2012-01-01 施行）第 45 条第 2 款“加处罚款或者滞纳金的数额不得超出金钱给付义务的数额”的衔接口径，留待法学专家复核。
- **逐条规范核验投影与深层判定模型的分工**：为满足 `cn_07_009` 全文登记（`scripts/norm_verify_registrations/cn_07_009.json`）的整条覆盖核验，两个模块末尾补充了 25 组与同目录 `SlopeCultivation` 同构的 `@[norm_projection]` 逐句对照投影（`ProductionProjects` 17 组、`Liability` 8 组）及 8 组前句条件/分项覆盖锚点（`ProductionProjects` 5 组、`Liability` 3 组），用于将第 25–28、32、48、49、52–57 条各款全部规范句锚定至 `CnLaw/Generated/Ecology/S009/NormVerify.lean`；其中第 25 条第 1 款后句、第 25 条第 2/4 款、第 32 条第 3 款、第 48 条没收违法所得、第 53 条处分及第 55/56 条代履行费用承担仅作规范文本投影覆盖，未建立深层判定/算术模型。
- **强克莱尼三值口径**：模块内全部逻辑合取与析取均遵循强克莱尼语义——合取中任一项明确否定时整体直接返回否定，无明确否定且存在待核要件时返回待核；析取中任一项明确成立时整体直接返回成立，无明确成立且存在待核要件时返回待核。

### 四、核验命令

```sh
lake build CnLaw.Semantics.Ecology.SoilAndWaterConservation.ProductionProjects CnLaw.Semantics.Ecology.SoilAndWaterConservation.Liability CnLaw.Generated.Ecology.S009.NormVerify
python scripts/check_semantics_conformance.py --base origin/main
python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/SoilAndWaterConservation/ProductionProjects.lean --max-mutants-per-module 0 --fail-on-survived
python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/SoilAndWaterConservation/Liability.lean --max-mutants-per-module 0 --fail-on-survived
```
