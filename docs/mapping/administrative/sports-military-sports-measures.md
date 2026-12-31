## 《体育法》第一百二十一条：军队开展体育活动的具体办法

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第一百二十一条：中国人民解放军和中国人民武装警察部队开展体育活动的具体办法，由中央军事委员会依照本法制定。

模块 `CnLaw.Semantics.Administrative.Sports.MilitarySportsMeasures`，命名空间 `CnLaw.Semantics.Administrative.Sports.MilitarySportsMeasures`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第121条（军队体育活动办法） | 中国人民解放军和武警部队开展体育活动 ∧ 具体办法由中央军事委员会依照本法制定 → 第121条要求成立。 | `art121_military_sports_measures_iff`, `art121_military_sports_measures_negated_iff`, `art121_military_sports_measures_edges` |

**未纳入本模块。** 军队开展体育活动与具体办法制定的具体认定，均由外部规范或事实核定。

**适用说明。** 第121条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.MilitarySportsMeasures`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.MilitarySportsMeasures.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第121条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-military-sports-measures.json`](../../../data/semantic_coverage/sports-military-sports-measures.json)。
