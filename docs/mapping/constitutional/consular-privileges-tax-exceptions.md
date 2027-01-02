## 《领事特权与豁免条例》第十七条：领事官员及行政技术人员免纳捐税、例外与服务人员工资

《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）第十七条规定领事官员和领馆行政技术人员免纳捐税并列举五项例外，以及领馆服务人员在领馆服务所得工资免纳捐税。

模块 `CnLaw.Semantics.Constitutional.ConsularPrivileges.TaxExemptionsAndExceptions`，命名空间 `CnLaw.Semantics.Constitutional.ConsularPrivileges.TaxExemptionsAndExceptions`。与既有 `ConsularPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第17条第1款免税原则 | 领事官员和领馆行政技术人员免纳捐税 → 免税原则要求成立。 | `art17_exemption_principle_iff`, `art17_exemption_principle_negated_iff`, `art17_exemption_principle_edges` |
| 第17条第(一)项 | 通常计入商品或服务价格内的捐税属于除外范围。 | `art17_item1_iff`, `art17_item1_negated_iff`, `art17_item1_edges` |
| 第17条第(二)项 | 对境内私有不动产所征捐税属于除外范围（用作领馆馆舍不在此限）。 | `art17_item2_iff`, `art17_item2_negated_iff`, `art17_item2_edges` |
| 第17条第(三)项 | 遗产捐税属于除外范围（领事官员亡故时境内动产遗产捐税免纳）。 | `art17_item3_iff`, `art17_item3_negated_iff`, `art17_item3_edges` |
| 第17条第(四)项 | 对来源于中国境内私人收入所征捐税属于除外范围。 | `art17_item4_iff`, `art17_item4_negated_iff`, `art17_item4_edges` |
| 第17条第(五)项 | 为其提供特定服务所收费用属于除外范围。 | `art17_item5_iff`, `art17_item5_negated_iff`, `art17_item5_edges` |
| 第17条第2款 | 领馆服务人员在领馆服务所得工资免纳捐税。 | `art17_service_staff_wages_iff`, `art17_service_staff_wages_negated_iff`, `art17_service_staff_wages_edges` |

**未纳入本模块。** 人员类别、各项捐税性质、特定服务与工资范围的认定，均由外部事实或有权解释核定。

**适用说明。** 第17条原则与五项例外及第2款分别建模，第1款引文含完整列举项。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.TaxExemptionsAndExceptions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/TaxExemptionsAndExceptions.lean --check-downstream`（生成 4 个候选：4 有效、0 无效；拦截 4/4，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_019/articles/第017条.md`；全国覆盖登记见 [`data/semantic_coverage/consular-privileges-tax-exceptions.json`](../../../data/semantic_coverage/consular-privileges-tax-exceptions.json)。
