## 《计量法》第二条：适用范围与遵守义务

《中华人民共和国计量法》（cn_05_005，2018-10-26 第五次修正施行）第二条：在中华人民共和国境内，建立计量基准器具、计量标准器具，进行计量检定，制造、修理、销售、使用计量器具，必须遵守本法。

模块 `CnLaw.Semantics.Economic.Metrology.ApplicationScopeAndCompliance`，命名空间 `CnLaw.Semantics.Economic.Metrology.ApplicationScopeAndCompliance`。与既有 `Metrology` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第2条（适用范围） | 在境内 ∧ 建立基准器具 ∧ 建立标准器具 ∧ 进行检定 ∧ 制造修理销售使用器具 ∧ 必须遵守本法 → 第2条要求成立。 | `art2_application_scope_compliance_iff`, `art2_application_scope_compliance_negated_iff`, `art2_application_scope_compliance_edges` |

**未纳入本模块。** 适用地域、各类计量活动与遵守本法义务的具体认定，均由外部规范或事实核定。

**适用说明。** 第2条为五要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Metrology.ApplicationScopeAndCompliance`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.ApplicationScopeAndCompliance.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_005/articles/第002条.md`；全国覆盖登记见 [`data/semantic_coverage/metrology-scope-compliance.json`](../../../data/semantic_coverage/metrology-scope-compliance.json)。
