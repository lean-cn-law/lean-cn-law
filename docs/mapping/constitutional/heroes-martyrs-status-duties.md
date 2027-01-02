## 《英雄烈士保护法》第三条：英雄烈士事迹精神地位、国家职责与社会崇尚

《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）第三条规定英雄烈士事迹和精神是中华民族共同历史记忆和社会主义核心价值观重要体现；国家保护、褒扬、纪念、宣传、教育、维护尊严权益；全社会崇尚、学习、捍卫。

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.LegalStatusAndStateDuties`，命名空间 `CnLaw.Semantics.Constitutional.HeroesMartyrs.LegalStatusAndStateDuties`。与既有 `HeroesMartyrs` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第3条第1款（历史记忆与价值观体现） | 共同历史记忆 ∧ 社会主义核心价值观重要体现 → 第1款要求成立。 | `art3_status_iff`, `art3_status_negated_iff`, `art3_status_edges` |
| 第3条第2款（国家职责） | 保护 ∧ 褒扬纪念 ∧ 宣传教育 ∧ 维护尊严权益 → 第2款要求成立。 | `art3_state_duties_iff`, `art3_state_duties_negated_iff`, `art3_state_duties_edges` |
| 第3条第3款（社会崇尚） | 崇尚 ∧ 学习 ∧ 捍卫 → 第3款要求成立。 | `art3_societal_reverence_iff`, `art3_societal_reverence_negated_iff`, `art3_societal_reverence_edges` |

**未纳入本模块。** 历史记忆、核心价值观体现、国家职责及社会崇尚的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.LegalStatusAndStateDuties`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/LegalStatusAndStateDuties.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_045/articles/第003条.md`；全国覆盖登记见 [`data/semantic_coverage/heroes-martyrs-status-duties.json`](../../../data/semantic_coverage/heroes-martyrs-status-duties.json)。
