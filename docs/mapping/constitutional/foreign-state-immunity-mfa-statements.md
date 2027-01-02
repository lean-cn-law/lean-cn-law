## 《外国国家豁免法》第十九条：外交部证明文件与意见

《中华人民共和国外国国家豁免法》（cn_02_052，2023-09-01 通过，2024-01-01 施行）第十九条：中华人民共和国外交部就以下有关国家行为的事实问题出具的证明文件，中华人民共和国的法院应当采信：（一）案件中的相关国家是否构成本法第二条第一项中的外国主权国家；（二）本法第十七条规定的外交照会是否送达以及何时送达；（三）其他有关国家行为的事实问题。对于前款以外其他涉及外交事务等重大国家利益的问题，中华人民共和国外交部可以向中华人民共和国的法院出具意见。

模块 `CnLaw.Semantics.Constitutional.Immunity.ForeignMinistryStatements`，命名空间 `CnLaw.Semantics.Constitutional.Immunity.ForeignMinistryStatements`。与既有 `Immunity` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第19条第1款 | 外交部就列举国家行为事实问题出具证明文件 ∧ 中国法院应当采信 → 第19条第1款要求成立。 | `art19_mfa_certificate_iff`, `art19_mfa_certificate_negated_iff`, `art19_mfa_certificate_edges` |
| 第19条第2款 | 前款以外其他涉及外交事务等重大国家利益问题 ∧ 外交部可以向法院出具意见 → 第19条第2款要求成立。 | `art19_mfa_opinion_iff`, `art19_mfa_opinion_negated_iff`, `art19_mfa_opinion_edges` |

**未纳入本模块。** 外交部证明文件、采信义务、重大国家利益问题与意见的具体认定，均由外部规范或事实核定。

**适用说明。** 第19条分两款核验，均为两要件合取。两处模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Immunity.ForeignMinistryStatements`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.ForeignMinistryStatements.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_052/articles/第019条.md`；全国覆盖登记见 [`data/semantic_coverage/foreign-state-immunity-mfa-statements.json`](../../../data/semantic_coverage/foreign-state-immunity-mfa-statements.json)。
