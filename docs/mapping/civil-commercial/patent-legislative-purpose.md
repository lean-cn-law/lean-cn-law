## 《专利法》第一条：立法目的

《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）第一条：为了保护专利权人的合法权益，鼓励发明创造，推动发明创造的应用，提高创新能力，促进科学技术进步和经济社会发展，制定本法。

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentLegislativePurpose`，命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentLegislativePurpose`。与既有 `Patent*` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条 | 保护专利权人合法权益 ∧ 鼓励发明创造 ∧ 推动应用 ∧ 提高创新能力 ∧ 促进科技进步 ∧ 促进经济社会发展 六项全部成立 → 第1条立法目的要求成立。 | `art1_iff`, `art1_negated_iff`, `art1_edges` |

**未纳入本模块。** 六项立法目的实现情况的认定，均由外部事实或有权解释核定；本条规定立法目的，不直接设定具体权利义务。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentLegislativePurpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentLegislativePurpose.lean --check-downstream`（生成 21 个候选：21 有效、0 无效；拦截 21/21，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_003/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/patent-legislative-purpose.json`](../../../data/semantic_coverage/patent-legislative-purpose.json)。
