## 《人民调解法》第二十一条：调解原则与及时就地调解

《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）第二十一条规定调解员调解民间纠纷应当坚持原则、明法析理、主持公道，调解应及时、就地进行并防止矛盾激化。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.MediationPrinciplesAndTimeliness`，命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.MediationPrinciplesAndTimeliness`。与既有 `PeopleMediation` 模块不重复。采用集中版本族 `mediationFamily`（`.enacted2010`）。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第21条第1款（原则要求） | 坚持原则 ∧ 明法析理 ∧ 主持公道 → 第1款要求成立。 | `art21_principles_iff`, `art21_principles_negated_iff`, `art21_principles_edges` |
| 第21条第2款（及时就地） | 及时 ∧ 就地 ∧ 防止矛盾激化 → 第2款要求成立。 | `art21_timeliness_iff`, `art21_timeliness_negated_iff`, `art21_timeliness_edges` |

**未纳入本模块。** 原则、明法析理、公道、及时就地及防止矛盾激化的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.PeopleMediation.MediationPrinciplesAndTimeliness`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/MediationPrinciplesAndTimeliness.lean --check-downstream`（生成 20 个候选：20 有效、0 无效；拦截 20/20，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第021条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-principles-timeliness.json`](../../../data/semantic_coverage/people-mediation-principles-timeliness.json)。
