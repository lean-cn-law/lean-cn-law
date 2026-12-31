## 《反电信网络诈骗法》第四条：反电信网络诈骗工作的基本原则

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：反电信网络诈骗工作坚持以人民为中心，统筹发展和安全；坚持系统观念、法治思维，注重源头治理、综合治理；坚持齐抓共管、群防群治，全面落实打防管控各项措施，加强社会宣传教育防范；坚持精准防治，保障正常生产经营活动和群众生活便利。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.Principles`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.Principles`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第4条（基本原则） | 以人民为中心、统筹发展和安全 ∧ 系统观念、法治思维、源头治理、综合治理 ∧ 齐抓共管、群防群治、落实打防管控措施、加强社会宣传教育防范 ∧ 精准防治、保障正常生产经营活动和群众生活便利 → 第4条原则组合成立。 | `art4_principles_iff`, `art4_principles_negated_iff`, `art4_principles_edges` |

**未纳入本模块。** 上述原则的具体内涵与衡量标准，均由外部规范或事实核定。

**适用说明。** 第4条为四要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Principles`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Principles.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第004条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-principles.json`](../../../data/semantic_coverage/anti-telecom-fraud-principles.json)。
