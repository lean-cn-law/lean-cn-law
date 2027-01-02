## 《英雄烈士保护法》第二条：尊崇铭记与历史功勋

《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）第二条规定国家和人民永远尊崇铭记英雄烈士的牺牲和贡献，以及近代以来为民族独立、人民解放、国家富强、人民幸福、世界和平和人类进步而奋斗献身的英雄烈士功勋彪炳史册、精神永垂不朽。

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.ReverenceAndHistoricalMemory`，命名空间 `CnLaw.Semantics.Constitutional.HeroesMartyrs.ReverenceAndHistoricalMemory`。与既有 `HeroesMartyrs` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第2条第1款（尊崇铭记） | 国家和人民尊崇铭记牺牲贡献 → 第1款要求成立。 | `art2_reverence_iff`, `art2_reverence_negated_iff`, `art2_reverence_edges` |
| 第2条第2款（历史功勋） | 属于所定英雄烈士 ∧ 功勋彪炳史册精神永垂不朽 → 第2款要求成立。 | `art2_historical_merit_iff`, `art2_historical_merit_negated_iff`, `art2_historical_merit_edges` |

**未纳入本模块。** 尊崇铭记、英雄烈士范围及功勋精神的认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.ReverenceAndHistoricalMemory`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/ReverenceAndHistoricalMemory.lean --check-downstream`（生成 8 个候选：8 有效、0 无效；拦截 8/8，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_045/articles/第002条.md`；全国覆盖登记见 [`data/semantic_coverage/heroes-martyrs-reverence-memory.json`](../../../data/semantic_coverage/heroes-martyrs-reverence-memory.json)。
