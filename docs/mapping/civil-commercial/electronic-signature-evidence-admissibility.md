## 《电子签名法》第七条：数据电文不得仅因电子形式被拒绝作为证据

《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）第七条规定数据电文不得仅因为其是以电子、光学、磁或者类似手段生成、发送、接收或者储存的而被拒绝作为证据使用。

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.EvidenceAdmissibility`，命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.EvidenceAdmissibility`。与既有 `ElectronicSignature` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第7条（证据准入） | 非以电子光学磁或类似手段生成发送接收储存 ∨ 不因其电子手段而被拒绝作为证据 → 第7条要求成立。 | `art7_evidence_admissibility_iff`, `art7_evidence_admissibility_negated_iff`, `art7_evidence_admissibility_edges` |

**未纳入本模块。** 生成发送接收储存手段及拒绝作为证据的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第7条为条件式。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.EvidenceAdmissibility`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/EvidenceAdmissibility.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_019/articles/第007条.md`；全国覆盖登记见 [`data/semantic_coverage/electronic-signature-evidence-admissibility.json`](../../../data/semantic_coverage/electronic-signature-evidence-admissibility.json)。
