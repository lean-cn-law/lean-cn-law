## 《黑土地保护法》第十八条：农业投入品包装物与废弃物的回收利用

《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）第十八条分两款规定农业投入品生产者、经营者和使用者对农药、肥料、农用薄膜等农业投入品包装物、废弃物的回收利用与无害化义务，以及县级人民政府采取措施支持回收处理。

模块 `CnLaw.Semantics.Ecology.BlackSoil.AgriculturalInputWaste`，命名空间 `CnLaw.Semantics.BlackSoil.AgriculturalInputWaste`。与既有 `BlackSoil` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第18条第1款 | 依法回收 ∧ 资源化利用或无害化处理 ∧ 不得随意丢弃 ∧ 防止黑土地污染 四项全部成立 → 第1款要求成立。 | `art18_paragraph1_iff`, `art18_paragraph1_negated_iff`, `art18_paragraph1_edges` |
| 第18条第2款 | 县级人民政府采取措施 ∧ 支持回收及资源化利用或无害化处理 → 第2款要求成立。 | `art18_paragraph2_iff`, `art18_paragraph2_negated_iff`, `art18_paragraph2_edges` |

**未纳入本模块。** 回收、利用处理及污染防止的具体认定，由外部事实或有权解释核定；“等农业投入品”为不穷尽列举。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Ecology.BlackSoil.AgriculturalInputWaste`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/AgriculturalInputWaste.lean --check-downstream`（生成 20 个候选：20 有效、0 无效；拦截 20/20，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_07_021/articles/第018条.md`；全国覆盖登记见 [`data/semantic_coverage/black-soil-agricultural-input-waste.json`](../../../data/semantic_coverage/black-soil-agricultural-input-waste.json)。
