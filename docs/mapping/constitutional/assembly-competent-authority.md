## 《集会游行示威法》第六条：主管机关的确定

《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）第六条规定集会、游行、示威的主管机关及跨区县时的共同上一级公安机关管辖。

模块 `CnLaw.Semantics.Constitutional.Assembly.CompetentAuthority`，命名空间 `CnLaw.Semantics.Constitutional.Assembly.CompetentAuthority`。与既有 `Assembly` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第6条一般情形（举行地机关） | 举行地属市、县公安局或者城市公安分局 ∧ 该机关为主管机关 → 一般情形要求成立。 | `art6_local_authority_iff`, `art6_local_authority_negated_iff`, `art6_local_authority_edges` |
| 第6条跨区县情形（共同上一级） | 游行、示威路线经过两个以上区、县 ∧ 主管机关为共同上一级公安机关 → 跨区县情形要求成立。 | `art6_superior_authority_iff`, `art6_superior_authority_negated_iff`, `art6_superior_authority_edges` |

**未纳入本模块。** 举行地辖区、路线经过区县及共同上一级公安机关的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分句建模，共用第6条完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Assembly.CompetentAuthority`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/CompetentAuthority.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_015/articles/第006条.md`；全国覆盖登记见 [`data/semantic_coverage/assembly-competent-authority.json`](../../../data/semantic_coverage/assembly-competent-authority.json)。
