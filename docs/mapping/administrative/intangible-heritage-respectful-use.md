## 《非物质文化遗产法》第五条：尊重形式与内涵、禁止歪曲贬损使用

《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）第五条分两款规定使用非物质文化遗产应尊重其形式和内涵，并禁止以歪曲、贬损等方式使用。

模块 `CnLaw.Semantics.Administrative.IntangibleHeritage.RespectfulUseAndProhibition`，命名空间 `CnLaw.Semantics.Administrative.IntangibleHeritage.RespectfulUseAndProhibition`。与既有 `IntangibleHeritage` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第5条第1款（尊重使用） | 使用非物质文化遗产 ∧ 尊重其形式和内涵 → 第1款要求成立。 | `art5_respectful_use_iff`, `art5_respectful_use_negated_iff`, `art5_respectful_use_edges` |
| 第5条第2款（禁止歪曲贬损） | 不存在以歪曲或者贬损等方式使用 → 第2款要求成立。 | `art5_prohibited_use_iff`, `art5_prohibited_use_negated_iff`, `art5_prohibited_use_edges` |

**未纳入本模块。** 使用行为、尊重形式与内涵及歪曲贬损方式的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.RespectfulUseAndProhibition`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/RespectfulUseAndProhibition.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_056/articles/第005条.md`；全国覆盖登记见 [`data/semantic_coverage/intangible-heritage-respectful-use.json`](../../../data/semantic_coverage/intangible-heritage-respectful-use.json)。
