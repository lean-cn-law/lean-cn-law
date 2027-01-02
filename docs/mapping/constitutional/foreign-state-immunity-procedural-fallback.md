## 《外国国家豁免法》第十六条：程序法律适用补充

《中华人民共和国外国国家豁免法》（cn_02_052，2023-09-01 通过，2024-01-01 施行）第十六条：对于外国国家及其财产民事案件的审判和执行程序，本法没有规定的，适用中华人民共和国的民事诉讼法律以及其他相关法律的规定。

模块 `CnLaw.Semantics.Constitutional.Immunity.ProceduralFallback`，命名空间 `CnLaw.Semantics.Constitutional.Immunity.ProceduralFallback`。与既有 `Immunity` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第16条（补充适用） | 涉外国家及其财产民事案件审执程序 ∧ 本法没有规定 ∧ 适用中国民事诉讼法律及其他相关法律 → 第16条要求成立。 | `art16_procedural_fallback_iff`, `art16_procedural_fallback_negated_iff`, `art16_procedural_fallback_edges` |

**未纳入本模块。** 涉外审执程序、本法无规定与补充适用的具体认定，均由外部规范或事实核定。

**适用说明。** 第16条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Immunity.ProceduralFallback`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.ProceduralFallback.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_052/articles/第016条.md`；全国覆盖登记见 [`data/semantic_coverage/foreign-state-immunity-procedural-fallback.json`](../../../data/semantic_coverage/foreign-state-immunity-procedural-fallback.json)。
