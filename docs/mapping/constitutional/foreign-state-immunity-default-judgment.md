## 《外国国家豁免法》第十八条：缺席判决与上诉期限

《中华人民共和国外国国家豁免法》（cn_02_052，2023-09-01 通过，2024-01-01 施行）第十八条：经送达完成，外国国家未在中华人民共和国的法院指定期限内出庭的，法院应当主动查明该外国国家是否享有管辖豁免。对于外国国家在中华人民共和国的法院不享有管辖豁免的案件，法院可以缺席判决，但应当在诉讼文书送达之日的六个月以后。中华人民共和国的法院对外国国家作出的缺席判决，应当按照本法第十七条的规定送达。外国国家对中华人民共和国的法院缺席判决提起上诉的期限为六个月，从判决书送达之日起计算。

模块 `CnLaw.Semantics.Constitutional.Immunity.DefaultJudgmentAndAppeal`，命名空间 `CnLaw.Semantics.Constitutional.Immunity.DefaultJudgmentAndAppeal`。与既有 `Immunity` 模块不重复。

模型以精确 Nat 月数刻画两处“六个月”：缺席判决须 `monthsAfterService ≥ 6`；上诉期限须 `monthsSinceJudgmentService ≤ 6`。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第18条第1款 | 送达完成 ∧ 未指定期限出庭 ∧ 主动查明豁免 ∧ 不享有豁免 ∧ 可以缺席判决 ∧ 送达之日六个月以后 → 第18条第1款要求成立。 | `art18_default_judgment_iff`, `art18_default_judgment_negated_iff`, `art18_default_judgment_edges` |
| 第18条第2款 | 作出缺席判决 ∧ 按照第17条规定送达 → 第18条第2款要求成立。 | `art18_default_judgment_service_iff`, `art18_default_judgment_service_negated_iff`, `art18_default_judgment_service_edges` |
| 第18条第3款 | 外国国家对缺席判决提起上诉 ∧ 自判决书送达之日起六个月内 → 第18条第3款要求成立。 | `art18_default_judgment_appeal_iff`, `art18_default_judgment_appeal_negated_iff`, `art18_default_judgment_appeal_edges` |

**未纳入本模块。** 送达、出庭、豁免查明、缺席判决条件与上诉期限的具体认定，均由外部规范或事实核定。

**适用说明。** 第18条分三款核验，均为合取要件。三处模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Immunity.DefaultJudgmentAndAppeal`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.DefaultJudgmentAndAppeal.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_052/articles/第018条.md`；全国覆盖登记见 [`data/semantic_coverage/foreign-state-immunity-default-judgment.json`](../../../data/semantic_coverage/foreign-state-immunity-default-judgment.json)。
