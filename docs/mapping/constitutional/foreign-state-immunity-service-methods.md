## 《外国国家豁免法》第十七条：向外国国家送达方式

《中华人民共和国外国国家豁免法》（cn_02_052，2023-09-01 通过，2024-01-01 施行）第十七条：中华人民共和国的法院向外国国家送达传票或者其他诉讼文书，应当按照下列方式进行：（一）该外国国家与中华人民共和国缔结或者共同参加的国际条约规定的方式；（二）该外国国家接受且中华人民共和国法律不禁止的其他方式。

模块 `CnLaw.Semantics.Constitutional.Immunity.ServiceOfProcessMethods`，命名空间 `CnLaw.Semantics.Constitutional.Immunity.ServiceOfProcessMethods`。与既有 `Immunity` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第17条（送达方式） | 条约规定方式 ∨ 外国接受且中国法律不禁止的其他方式 → 第17条送达方式要求成立。 | `art17_service_methods_iff`, `art17_service_methods_negated_iff`, `art17_service_methods_edges` |

**未纳入本模块。** 各送达方式的具体认定，均由外部规范或事实核定。

**适用说明。** 第17条为两项择一析取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Immunity.ServiceOfProcessMethods`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.ServiceOfProcessMethods.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_052/articles/第017条.md`；全国覆盖登记见 [`data/semantic_coverage/foreign-state-immunity-service-methods.json`](../../../data/semantic_coverage/foreign-state-immunity-service-methods.json)。
