## 《公证法》第一条：立法目的

《中华人民共和国公证法》（cn_04_047，2017-09-01 修正，2018-01-01 施行）第一条：为规范公证活动，保障公证机构和公证员依法履行职责，预防纠纷，保障自然人、法人或者其他组织的合法权益，制定本法。

模块 `CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationPurpose`，命名空间 `CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationPurpose`。与既有 `LawyersAndNotarization` / `Notarization` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条（立法目的） | 规范公证活动 ∧ 保障公证机构和公证员依法履职 ∧ 预防纠纷 ∧ 保障合法权益 → 第1条目的成立。 | `art1_notarization_purpose_iff`, `art1_notarization_purpose_negated_iff`, `art1_notarization_purpose_edges` |

**未纳入本模块。** 四项目的的具体认定，均由外部规范或事实核定。

**适用说明。** 第1条为四项目的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationPurpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationPurpose.lean --check-downstream`（生成 13 个候选：13 有效、0 无效；拦截 13/13，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_047/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/notarization-purpose.json`](../../../data/semantic_coverage/notarization-purpose.json)。
