## 《反电信网络诈骗法》第三条：地域与主体适用范围

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：打击治理在中华人民共和国境内实施的电信网络诈骗活动或者中华人民共和国公民在境外实施的电信网络诈骗活动，适用本法。境外的组织、个人针对中华人民共和国境内实施电信网络诈骗活动的，或者为他人针对境内实施电信网络诈骗活动提供产品、服务等帮助的，依照本法有关规定处理和追究责任。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.Scope`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.Scope`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第3条第一款（适用范围） | 在中华人民共和国境内实施的电信网络诈骗活动 ∨ 中华人民共和国公民在境外实施的电信网络诈骗活动 → 第3条第一款适用本法。 | `art3_scope_iff`, `art3_scope_negated_iff`, `art3_scope_edges` |
| 第3条第二款（境外主体责任） | 境外的组织、个人 ∧ 针对境内实施或者为他人针对境内实施提供产品、服务等帮助 → 第3条第二款依照本法有关规定处理和追究责任。 | `art3_foreign_party_liability_iff`, `art3_foreign_party_liability_negated_iff`, `art3_foreign_party_liability_edges` |

**未纳入本模块。** “在中华人民共和国境内实施”“中华人民共和国公民在境外实施”“境外的组织、个人”“提供产品、服务等帮助”的认定，均由外部规范或事实核定。

**适用说明。** 第3条第一款为两类活动择一，第二款为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Scope`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Scope.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第003条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-scope.json`](../../../data/semantic_coverage/anti-telecom-fraud-scope.json)。
