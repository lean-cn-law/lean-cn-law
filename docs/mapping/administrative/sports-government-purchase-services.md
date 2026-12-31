## 《体育法》第八十条：政府购买公共体育服务

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第八十条：国家支持通过政府购买服务的方式提供公共体育服务，提高公共体育服务水平。

模块 `CnLaw.Semantics.Administrative.Sports.GovernmentPurchaseServices`，命名空间 `CnLaw.Semantics.Administrative.Sports.GovernmentPurchaseServices`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第80条（政府购买服务） | 国家支持通过政府购买服务的方式提供公共体育服务 ∧ 提高公共体育服务水平 → 第80条要求成立。 | `art80_government_purchase_services_iff`, `art80_government_purchase_services_negated_iff`, `art80_government_purchase_services_edges` |

**未纳入本模块。** 政府购买服务方式与公共体育服务水平的具体认定，均由外部规范或事实核定。

**适用说明。** 第80条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.GovernmentPurchaseServices`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.GovernmentPurchaseServices.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第080条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-government-purchase-services.json`](../../../data/semantic_coverage/sports-government-purchase-services.json)。
