## 《律师法》第一条：立法目的

《中华人民共和国律师法》（cn_04_027，2026-08-28 第四次修正，2026-09-01 施行）第一条：为了完善律师制度，规范律师执业行为，保障律师依法执业，发挥律师在社会主义法治建设中的作用，根据宪法，制定本法。

模块 `CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPurpose`，命名空间 `CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPurpose`。与既有 `LawyersAndNotarization` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条（立法目的） | 完善律师制度 ∧ 规范律师执业行为 ∧ 保障律师依法执业 ∧ 发挥律师在社会主义法治建设中的作用 ∧ 根据宪法 → 第1条目的成立。 | `art1_lawyer_purpose_iff`, `art1_lawyer_purpose_negated_iff`, `art1_lawyer_purpose_edges` |

**未纳入本模块。** 五项目的的具体认定，均由外部规范或事实核定。

**适用说明。** 第1条为五项目的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPurpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPurpose.lean --check-downstream`（生成 17 个候选：17 有效、0 无效；拦截 17/17，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_027/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/lawyer-purpose.json`](../../../data/semantic_coverage/lawyer-purpose.json)。
