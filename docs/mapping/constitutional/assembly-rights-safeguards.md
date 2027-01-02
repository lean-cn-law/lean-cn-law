## 《集会游行示威法》第三条：各级人民政府对行使权利的保障

《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）第三条：公民行使集会、游行、示威的权利，各级人民政府应当依照本法规定，予以保障。

模块 `CnLaw.Semantics.Constitutional.Assembly.RightsSafeguards`，命名空间 `CnLaw.Semantics.Constitutional.Assembly.RightsSafeguards`。与既有 `Assembly` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第3条（权利保障） | 公民行使集会、游行、示威权利 ∧ 各级人民政府依照本法规定予以保障 → 第3条要求成立。 | `art3_rights_safeguards_iff`, `art3_rights_safeguards_negated_iff`, `art3_rights_safeguards_edges` |

**未纳入本模块。** 公民行使权利与政府依法保障的具体履行及认定，均由外部事实或有权解释核定。

**适用说明。** 第3条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Assembly.RightsSafeguards`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/RightsSafeguards.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_015/articles/第003条.md`；全国覆盖登记见 [`data/semantic_coverage/assembly-rights-safeguards.json`](../../../data/semantic_coverage/assembly-rights-safeguards.json)。
