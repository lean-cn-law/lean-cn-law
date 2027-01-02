## 《环境保护税法》第二十七条：挥发性有机物环境保护税试点

《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）第二十七条分三款规定挥发性有机物环境保护税试点开展与办法制定备案、试点四项任务、以及五年内报告并提出修法建议。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVOCPilot`，命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVOCPilot`。与既有 `EnvironmentalTaxDischarge` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第27条第1款 | 国务院开展试点 ∧ 办法由国务院制定 ∧ 报全国人大常委会备案 三项全部成立 → 第1款要求成立。 | `art27_paragraph1_iff`, `art27_paragraph1_negated_iff`, `art27_paragraph1_edges` |
| 第27条第2款 | 合理设定征税范围和税额幅度 ∧ 完善监测技术和排放量计算方法 ∧ 加强工作协同 ∧ 加快推进试点 四项全部成立 → 第2款要求成立。 | `art27_paragraph2_iff`, `art27_paragraph2_negated_iff`, `art27_paragraph2_edges` |
| 第27条第3款 | 自施行之日起年数 ≤ 5（精确 Nat，临界值 5）∧ 向全国人大常委会报告 ∧ 提出修法建议 → 第3款要求成立。 | `art27_paragraph3_iff`, `art27_paragraph3_negated_iff`, `art27_paragraph3_edges` |

**未纳入本模块。** 挥发性有机物范围、试点开展、报告内容与法律修改建议，由外部事实或有权解释核定；“施行之日起五年内”按 `yearsSincePilotImplementationMeasuresEffective ≤ 5` 精确刻画（0–5 成立、6 及以上不成立），起算日与期间计算留待法学复核。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVOCPilot`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxVOCPilot.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_049/articles/第027条.md`；全国覆盖登记见 [`data/semantic_coverage/environmental-tax-voc-pilot.json`](../../../data/semantic_coverage/environmental-tax-voc-pilot.json)。
