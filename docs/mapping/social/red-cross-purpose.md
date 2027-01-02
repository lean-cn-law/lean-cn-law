## 《红十字会法》第一条：立法目的

《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）第一条：为了保护人的生命和健康，维护人的尊严，发扬人道主义精神，促进和平进步事业，保障和规范红十字会依法履行职责，制定本法。

模块 `CnLaw.Semantics.Social.RedCrossSociety.Purpose`，命名空间 `CnLaw.Semantics.Social.RedCrossSociety.Purpose`。与既有 `RedCrossSociety` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条（立法目的） | 保护人的生命和健康 ∧ 维护人的尊严 ∧ 发扬人道主义精神 ∧ 促进和平进步事业 ∧ 保障和规范红十字会依法履行职责 → 第1条要求成立。 | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**未纳入本模块。** 五项目的实现及具体认定，均由外部事实或有权解释核定。

**适用说明。** 第1条为五项目的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Social.RedCrossSociety.Purpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/Purpose.lean --check-downstream`（生成 17 个候选：17 有效、0 无效；拦截 17/17，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_009/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/red-cross-purpose.json`](../../../data/semantic_coverage/red-cross-purpose.json)。
