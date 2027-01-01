## 《人民调解法》第三十三条：司法确认、强制执行申请与确认无效后的救济

《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）第三十三条规定司法确认申请（自协议生效之日起三十日内共同申请）、法院及时审查依法确认效力、确认有效后一方拒绝或未全部履行时对方可申请强制执行，以及确认无效后通过人民调解变更或达成新协议或提起诉讼。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.JudicialConfirmation`，命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.JudicialConfirmation`。与既有 `PeopleMediation` 模块不重复。采用集中版本族 `mediationFamily`（`.enacted2010`）。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第33条第1款前段（司法确认申请） | 双方认为必要 ∧ 自协议生效之日起三十日内（`daysSinceAgreementEffective ≤ 30`）∧ 共同申请 → 申请要求成立。 | `art33_confirmation_application_iff`, `art33_confirmation_application_negated_iff`, `art33_confirmation_application_edges` |
| 第33条第1款后段（法院审查确认） | 法院及时审查并依法确认效力 → 要求成立。 | `art33_court_review_iff`, `art33_court_review_negated_iff`, `art33_court_review_edges` |
| 第33条第2款（强制执行申请） | 未确认有效 ∨ 无拒绝或未全部履行情形 ∨ 对方可申请强制执行 → 第2款要求成立。 | `art33_enforcement_application_iff`, `art33_enforcement_application_negated_iff`, `art33_enforcement_application_edges` |
| 第33条第3款（确认无效救济） | 未确认无效 ∨ 可通过人民调解变更或达成新协议或起诉 → 第3款要求成立。 | `art33_invalidity_remedies_iff`, `art33_invalidity_remedies_negated_iff`, `art33_invalidity_remedies_edges` |

**未纳入本模块。** 必要判断、共同申请、审查确认、拒绝履行或未全部履行及救济途径的具体认定，均由外部事实或有权解释核定；“可以”为授权性规范。三十日以精确 `Nat` 日数（≤ 30）建模，边界第30日成立、第31日不成立。

**适用说明。** 分款及分句建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.PeopleMediation.JudicialConfirmation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/JudicialConfirmation.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第033条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-judicial-confirmation.json`](../../../data/semantic_coverage/people-mediation-judicial-confirmation.json)。
