## 《献血法》第一条：立法目的

《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）第一条：为保证医疗临床用血需要和安全，保障献血者和用血者身体健康，发扬人道主义精神，促进社会主义物质文明和精神文明建设，制定本法。

模块 `CnLaw.Semantics.Administrative.BloodDonation.Purpose`，命名空间 `CnLaw.Semantics.Administrative.BloodDonation.Purpose`。与既有 `BloodDonation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条（立法目的） | 保证医疗临床用血需要和安全 ∧ 保障献血者和用血者身体健康 ∧ 发扬人道主义精神 ∧ 促进社会主义物质文明和精神文明建设 → 第1条要求成立。 | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**未纳入本模块。** 四项目的实现及具体认定，均由外部事实或有权解释核定。

**适用说明。** 第1条为四项目的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.BloodDonation.Purpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/Purpose.lean --check-downstream`（生成 13 个候选：13 有效、0 无效；拦截 13/13，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_032/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/blood-donation-purpose.json`](../../../data/semantic_coverage/blood-donation-purpose.json)。
