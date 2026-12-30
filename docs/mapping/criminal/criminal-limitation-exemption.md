## 《刑法》第八十八条：不受追诉期限限制的情形

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第八十八条：在人民检察院、公安机关、国家安全机关立案侦查或者在人民法院受理案件以后，逃避侦查或者审判的，不受追诉期限的限制。被害人在追诉期限内提出控告，人民法院、人民检察院、公安机关应当立案而不予立案的，不受追诉期限的限制。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.LimitationExemptionCrime` · 命名空间 `CnLaw.Semantics.CriminalLimitationExemption`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第88条第一款（逃避侦查或者审判） | （立案侦查或者受理案件以后） ∧ 逃避侦查或者审判 → 不受追诉期限的限制。 | `art88_evasion_exemption_iff`, `art88_evasion_exemption_negated_iff`, `art88_evasion_exemption_edges` |
| 第88条第二款（被害人控告而不予立案） | 被害人在追诉期限内提出控告 ∧ 应当立案而不予立案 → 不受追诉期限的限制。 | `art88_complaint_exemption_iff`, `art88_complaint_exemption_negated_iff`, `art88_complaint_exemption_edges` |

**未纳入本模块。** “立案侦查”“受理案件”“逃避侦查或者审判”“追诉期限内”“应当立案而不予立案”的认定，第87条追诉期限本身、第89条追诉期限起算与中断，均由外部规范或事实核定。

**适用说明。** 第88条第一款为“（立案侦查或者受理案件以后） ∧ 逃避侦查或者审判”；第二款为“被害人在追诉期限内提出控告 ∧ 应当立案而不予立案”；两款均导致“不受追诉期限的限制”。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LimitationExemptionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LimitationExemptionCrime.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第088条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-limitation-exemption.json`](../../../data/semantic_coverage/criminal-limitation-exemption.json)。
