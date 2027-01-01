## 《外交特权与豁免条例》第十六条：外交代表免纳捐税及其例外

《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）第十六条规定外交代表免纳捐税，并列举四项除外情形：商品服务价格内含捐税、遗产捐税（亡故时境内动产除外）、境内私人收入捐税及特定服务收费。

模块 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticAgentTaxExceptions`，命名空间 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticAgentTaxExceptions`。与既有 `DiplomaticPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第16条免税原则 | 外交代表免纳捐税 → 免税原则要求成立。 | `art16_exemption_principle_iff`, `art16_exemption_principle_negated_iff`, `art16_exemption_principle_edges` |
| 第16条第(一)项 | 通常计入商品或者服务价格内的捐税属于除外范围。 | `art16_goods_services_tax_exception_iff`, `art16_goods_services_tax_exception_negated_iff`, `art16_goods_services_tax_exception_edges` |
| 第16条第(二)项 | 有关遗产的各种捐税属于除外范围（亡故时中国境内动产不在此限）。 | `art16_estate_tax_exception_iff`, `art16_estate_tax_exception_negated_iff`, `art16_estate_tax_exception_edges` |
| 第16条第(三)项 | 对来源于中国境内私人收入所征捐税属于除外范围。 | `art16_private_income_tax_exception_iff`, `art16_private_income_tax_exception_negated_iff`, `art16_private_income_tax_exception_edges` |
| 第16条第(四)项 | 为其提供特定服务所收费用属于除外范围。 | `art16_specific_service_fee_exception_iff`, `art16_specific_service_fee_exception_negated_iff`, `art16_specific_service_fee_exception_edges` |

**未纳入本模块。** 外交代表身份、各项捐税性质及特定服务范围的认定，均由外部事实或有权解释核定。

**适用说明。** 第16条原则与四项例外分别建模，引文含完整列举项。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticAgentTaxExceptions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticAgentTaxExceptions.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_011/articles/第016条.md`；全国覆盖登记见 [`data/semantic_coverage/diplomatic-privileges-agent-tax-exceptions.json`](../../../data/semantic_coverage/diplomatic-privileges-agent-tax-exceptions.json)。
