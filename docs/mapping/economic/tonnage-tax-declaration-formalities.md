## 《船舶吨税法》第七条：申报纳税、执照交验与不可抗力停泊

《中华人民共和国船舶吨税法》（cn_05_051，2017-12-27 通过，2018-07-01 施行）第七条：应税船舶在进入港口办理入境手续时，应当向海关申报纳税领取吨税执照，或者交验吨税执照（或者申请核验吨税执照电子信息）。应税船舶在离开港口办理出境手续时，应当交验吨税执照（或者申请核验吨税执照电子信息）。应税船舶负责人申领吨税执照时，应当向海关提供下列文件：（一）船舶国籍证书或者海事部门签发的船舶国籍证书收存证明；（二）船舶吨位证明。应税船舶因不可抗力在未设立海关地点停泊的，船舶负责人应当立即向附近海关报告，并在不可抗力原因消除后，依照本法规定向海关申报纳税。

模块 `CnLaw.Semantics.Economic.TonnageTax.DeclarationAndLicenseFormalities`，命名空间 `CnLaw.Semantics.Economic.TonnageTax.DeclarationAndLicenseFormalities`。与既有 `TonnageTax` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第7条第1款 | 入境手续申报纳税并领证或交验核验 ∧ 出境手续交验执照或核验电子信息 → 第7条第1款要求成立。 | `art7_entry_exit_formalities_iff`, `art7_entry_exit_formalities_negated_iff`, `art7_entry_exit_formalities_edges` |
| 第7条第2款 | 申领执照提供国籍证书或收存证明 ∧ 船舶吨位证明 → 第7条第2款要求成立。 | `art7_license_application_documents_iff`, `art7_license_application_documents_negated_iff`, `art7_license_application_documents_edges` |
| 第7条第3款 | 不可抗力在未设海关地点停泊 ∧ 立即报告附近海关 ∧ 不可抗力消除后依法申报纳税 → 第7条第3款要求成立。 | `art7_force_majeure_anchorage_iff`, `art7_force_majeure_anchorage_negated_iff`, `art7_force_majeure_anchorage_edges` |

**未纳入本模块。** 出入境手续、申领文件类型、不可抗力及报告申报的具体认定，均由外部规范或事实核定。

**适用说明。** 第7条分三款核验，均为合取要件。三处模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.TonnageTax.DeclarationAndLicenseFormalities`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.DeclarationAndLicenseFormalities.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_051/articles/第007条.md`；全国覆盖登记见 [`data/semantic_coverage/tonnage-tax-declaration-formalities.json`](../../../data/semantic_coverage/tonnage-tax-declaration-formalities.json)。
