## 《非物质文化遗产法》第四条：保护原则与导向

《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）第四条规定保护非物质文化遗产应注重真实性、整体性和传承性，并有利于文化认同、国家统一民族团结及社会和谐可持续发展。

模块 `CnLaw.Semantics.Administrative.IntangibleHeritage.ProtectionPrinciples`，命名空间 `CnLaw.Semantics.Administrative.IntangibleHeritage.ProtectionPrinciples`。与既有 `IntangibleHeritage` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第4条（保护原则） | 注重真实性、整体性和传承性 ∧ 有利于增强中华民族文化认同 ∧ 有利于维护国家统一和民族团结 ∧ 有利于促进社会和谐和可持续发展 → 第4条要求成立。 | `art4_protection_principles_iff`, `art4_protection_principles_negated_iff`, `art4_protection_principles_edges` |

**未纳入本模块。** 各项原则与导向的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第4条为四要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.ProtectionPrinciples`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/ProtectionPrinciples.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_056/articles/第004条.md`；全国覆盖登记见 [`data/semantic_coverage/intangible-heritage-protection-principles.json`](../../../data/semantic_coverage/intangible-heritage-protection-principles.json)。
