## 《体育法》第九十九条：体育仲裁裁决的履行与申请执行

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第九十九条：当事人应当履行体育仲裁裁决。一方当事人不履行的，另一方当事人可以依照《中华人民共和国民事诉讼法》的有关规定向人民法院申请执行。

模块 `CnLaw.Semantics.Administrative.Sports.ArbitralAwardEnforcement`，命名空间 `CnLaw.Semantics.Administrative.Sports.ArbitralAwardEnforcement`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第99条（裁决履行与执行） | 当事人应当履行体育仲裁裁决 ∧ 一方不履行时另一方可以依照民事诉讼法规定向人民法院申请执行 → 第99条要求成立。 | `art99_arbitral_award_enforcement_iff`, `art99_arbitral_award_enforcement_negated_iff`, `art99_arbitral_award_enforcement_edges` |

**未纳入本模块。** 裁决履行义务与申请执行权的具体认定，均由外部规范或事实核定。

**适用说明。** 第99条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.ArbitralAwardEnforcement`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ArbitralAwardEnforcement.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第099条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-arbitral-award-enforcement.json`](../../../data/semantic_coverage/sports-arbitral-award-enforcement.json)。
