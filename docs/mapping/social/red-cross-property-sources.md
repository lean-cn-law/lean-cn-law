## 《红十字会法》第十七条：红十字会财产的主要来源

《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）第十七条列举红十字会财产的五项主要来源：会员会费、境内外捐赠款物、动产和不动产收入、政府拨款及其他合法收入。

模块 `CnLaw.Semantics.Social.RedCrossSociety.PropertySources`，命名空间 `CnLaw.Semantics.Social.RedCrossSociety.PropertySources`。与既有 `RedCrossSociety` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第17条（财产主要来源） | 属于第(一)至(五)项所列来源之一 → 第17条要求成立。 | `art17_property_sources_iff`, `art17_property_sources_negated_iff`, `art17_property_sources_edges` |

**未纳入本模块。** 各项收入性质和来源的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第17条采用五项析取刻画。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Social.RedCrossSociety.PropertySources`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题，引文含完整列举项）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/PropertySources.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_009/articles/第017条.md`；全国覆盖登记见 [`data/semantic_coverage/red-cross-property-sources.json`](../../../data/semantic_coverage/red-cross-property-sources.json)。
