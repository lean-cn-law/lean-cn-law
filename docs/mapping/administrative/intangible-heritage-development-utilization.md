## 《非物质文化遗产法》第三十七条：合理利用与扶持、税收优惠

《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）第三十七条分款规定发挥非遗资源特殊优势合理开发利用、开发利用中的支持保护义务，以及地方政府扶持和单位税收优惠。

模块 `CnLaw.Semantics.Administrative.IntangibleHeritage.DevelopmentAndUtilization`，命名空间 `CnLaw.Semantics.Administrative.IntangibleHeritage.DevelopmentAndUtilization`。与既有 `IntangibleHeritage` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第37条第1款（合理利用） | 发挥资源特殊优势 ∧ 在有效保护的基础上 ∧ 合理利用代表性项目开发文化产品和文化服务 → 第1款要求成立。 | `art37_rational_utilization_iff`, `art37_rational_utilization_negated_iff`, `art37_rational_utilization_edges` |
| 第37条第2款（支持与保护义务） | 开发利用代表性项目 ∧ 支持代表性传承人开展传承活动 ∧ 保护项目组成部分的实物和场所 → 第2款要求成立。 | `art37_utilization_obligations_iff`, `art37_utilization_obligations_negated_iff`, `art37_utilization_obligations_edges` |
| 第37条第3款前句（地方政府扶持） | 县级以上地方人民政府 ∧ 对合理利用代表性项目的单位予以扶持 → 前句要求成立。 | `art37_local_government_support_iff`, `art37_local_government_support_negated_iff`, `art37_local_government_support_edges` |
| 第37条第3款后句（税收优惠） | 单位合理利用代表性项目 ∧ 依法享受国家规定的税收优惠 → 后句要求成立。 | `art37_tax_preference_iff`, `art37_tax_preference_negated_iff`, `art37_tax_preference_edges` |

**未纳入本模块。** 资源特殊优势、有效保护、合理利用、扶持及税收优惠的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款及分句建模，第3款两个模型共用第3款完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.DevelopmentAndUtilization`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/DevelopmentAndUtilization.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_056/articles/第037条.md`；全国覆盖登记见 [`data/semantic_coverage/intangible-heritage-development-utilization.json`](../../../data/semantic_coverage/intangible-heritage-development-utilization.json)。
