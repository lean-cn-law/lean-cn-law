## 《领事特权与豁免条例》第十八条：劳务军事义务免除与外国人登记居留许可义务免除

《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）第十八条规定领馆成员免除一切个人和公共劳务以及军事义务；领事官员和领馆行政技术人员免除中国法律法规关于外国人登记和居留许可所规定的义务。

模块 `CnLaw.Semantics.Constitutional.ConsularPrivileges.ServiceAndRegistrationExemptions`，命名空间 `CnLaw.Semantics.Constitutional.ConsularPrivileges.ServiceAndRegistrationExemptions`。与既有 `ConsularPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第18条第1款（劳务军事义务免除） | 领馆成员免除一切个人和公共劳务以及军事义务 → 第1款要求成立。 | `art18_service_military_exemption_iff`, `art18_service_military_exemption_negated_iff`, `art18_service_military_exemption_edges` |
| 第18条第2款（登记居留许可义务免除） | 领事官员和领馆行政技术人员免除外国人登记和居留许可义务 → 第2款要求成立。 | `art18_registration_exemption_iff`, `art18_registration_exemption_negated_iff`, `art18_registration_exemption_edges` |

**未纳入本模块。** 领馆成员与领事官员范围、劳务军事义务及外国人登记居留许可义务的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.ServiceAndRegistrationExemptions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/ServiceAndRegistrationExemptions.lean --check-downstream`（生成 4 个候选：4 有效、0 无效；拦截 4/4，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_019/articles/第018条.md`；全国覆盖登记见 [`data/semantic_coverage/consular-privileges-service-registration-exemptions.json`](../../../data/semantic_coverage/consular-privileges-service-registration-exemptions.json)。
