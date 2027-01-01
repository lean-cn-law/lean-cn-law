## 《环境保护税法》第九条：按污染当量数排序征收及项目数调整

《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）第九条分三款：第1款规定大气污染物按污染当量数从大到小排序对前三项征税；第2款规定水污染物区分第一类与其他类，分别对前五项、前三项征税；第3款规定省级人民政府根据特殊需要可增加同一排放口应税污染物项目数，报同级人大常委会决定并报全国人大常委会和国务院备案。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutantSelection`，命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutantSelection`。与既有 `EnvironmentalTaxDischarge` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第9条第1款 | 排序成立 ∧ 实际征税项数 = `Nat.min 3 可征项数` → 第1款要求成立。 | `art9_paragraph1_iff`, `art9_paragraph1_negated_iff`, `art9_paragraph1_edges` |
| 第9条第2款 | 排序成立 ∧ 第一类项数 = `Nat.min 5 可征项数` ∧ 其他类项数 = `Nat.min 3 可征项数` → 第2款要求成立。 | `art9_paragraph2_iff`, `art9_paragraph2_negated_iff`, `art9_paragraph2_edges` |
| 第9条第3款 | 增加同一排放口项目数时，须具备特殊需要 ∧ 报同级人大常委会决定 ∧ 报全国人大常委会和国务院备案；未增加视为未触发。 | `art9_paragraph3_iff`, `art9_paragraph3_negated_iff`, `art9_paragraph3_edges` |

**未纳入本模块。** 污染物排序、当量数、可征项数、第一类与其他类区分及决定、备案事实，由外部事实或有权解释核定；不足法定项数时按可征项数征收，精确 Nat 刻画临界值 3 与 5。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutantSelection`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPollutantSelection.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_049/articles/第009条.md`；全国覆盖登记见 [`data/semantic_coverage/environmental-tax-pollutant-selection.json`](../../../data/semantic_coverage/environmental-tax-pollutant-selection.json)。
