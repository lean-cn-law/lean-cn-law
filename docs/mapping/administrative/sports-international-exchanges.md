## 《体育法》第十四条：对外体育交往

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第十四条：国家鼓励开展对外体育交往，弘扬奥林匹克精神，支持参与国际体育运动。对外体育交往坚持独立自主、平等互利、相互尊重的原则，维护国家主权、安全、发展利益和尊严，遵守中华人民共和国缔结或者参加的国际条约。

模块 `CnLaw.Semantics.Administrative.Sports.InternationalExchanges`，命名空间 `CnLaw.Semantics.Administrative.Sports.InternationalExchanges`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第14条第1款 | 鼓励开展对外体育交往 ∧ 弘扬奥林匹克精神 ∧ 支持参与国际体育运动 → 第14条要求成立。 | `art14_international_exchanges_iff`, `art14_international_exchanges_negated_iff`, `art14_international_exchanges_edges` |
| 第14条第2款（supporting） | 坚持独立自主、平等互利、相互尊重的原则 ∧ 维护国家主权、安全、发展利益和尊严 ∧ 遵守中华人民共和国缔结或者参加的国际条约；条号款号由定理固定。 | `art14_international_exchanges_iff`, `art14_supporting_provision` |

**未纳入本模块。** 各项原则及国际条约义务的具体认定，均由外部规范或事实核定。

**适用说明。** 第14条为六要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.InternationalExchanges`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.InternationalExchanges.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第014条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-international-exchanges.json`](../../../data/semantic_coverage/sports-international-exchanges.json)。
