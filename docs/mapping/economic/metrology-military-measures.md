## 《计量法》第三十二条：军队与国防科技工业系统计量工作监督管理办法

《中华人民共和国计量法》（cn_05_005，2018-10-26 第五次修正施行）第三十二条：中国人民解放军和国防科技工业系统计量工作的监督管理办法，由国务院、中央军事委员会依据本法另行制定。

模块 `CnLaw.Semantics.Economic.Metrology.MilitaryAndDefenseMetrologyMeasures`，命名空间 `CnLaw.Semantics.Economic.Metrology.MilitaryAndDefenseMetrologyMeasures`。与既有 `Metrology` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第32条（军队计量办法） | 中国人民解放军和国防科技工业系统计量工作 ∧ 监督管理办法由国务院、中央军委依据本法另行制定 → 第32条要求成立。 | `art32_military_defense_metrology_measures_iff`, `art32_military_defense_metrology_measures_negated_iff`, `art32_military_defense_metrology_measures_edges` |

**未纳入本模块。** 军队与国防科技工业系统计量工作及制定办法的具体认定，均由外部规范或事实核定。

**适用说明。** 第32条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Metrology.MilitaryAndDefenseMetrologyMeasures`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.MilitaryAndDefenseMetrologyMeasures.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_005/articles/第032条.md`；全国覆盖登记见 [`data/semantic_coverage/metrology-military-measures.json`](../../../data/semantic_coverage/metrology-military-measures.json)。
