## 《乡村振兴促进法》第五十九条：脱贫地区帮扶与防止返贫机制

《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）第五十九条分两款：第1款规定各级人民政府采取措施增强脱贫地区内生发展能力、建立农村低收入人口和欠发达地区帮扶长效机制、持续推进脱贫地区发展、建立健全易返贫致贫人口动态监测预警和帮扶机制、实现巩固拓展脱贫攻坚成果同乡村振兴有效衔接；第2款规定国家加大对革命老区、民族地区、边疆地区实施乡村振兴战略的支持力度。

模块 `CnLaw.Semantics.Economic.RuralRevitalization.PovertyAlleviation`，命名空间 `CnLaw.Semantics.Economic.RuralRevitalization.PovertyAlleviation`。与既有 `RuralRevitalization` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第59条第1款 | 五项脱贫攻坚成果巩固与帮扶任务全部成立 → 第1款要求成立。 | `art59_paragraph1_iff`, `art59_paragraph1_negated_iff`, `art59_paragraph1_edges` |
| 第59条第2款 | 革命老区 ∧ 民族地区 ∧ 边疆地区支持力度均加大 → 第2款要求成立。 | `art59_paragraph2_iff`, `art59_paragraph2_negated_iff`, `art59_paragraph2_edges` |

**未纳入本模块。** 各项任务是否履行，以及脱贫地区、农村低收入人口、欠发达地区、易返贫致贫人口、革命老区、民族地区、边疆地区的认定，均由外部事实或有权解释核定；第2款按三类地区并列要求处理，不排除国家差异化支持政策。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.RuralRevitalization.PovertyAlleviation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/PovertyAlleviation.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_060/articles/第059条.md`；全国覆盖登记见 [`data/semantic_coverage/rural-revitalization-poverty-alleviation.json`](../../../data/semantic_coverage/rural-revitalization-poverty-alleviation.json)。
