## 《外交特权与豁免条例》第十六条：外交代表免纳捐税及其例外

[《中华人民共和国外交特权与豁免条例》第十六条](https://www.mfa.gov.cn/web/lbfw_673061/fgzl_673083/202201/t20220114_10495611.shtml)（`cn_02_011`，1986-09-05 通过并施行）。

模块 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticAgentTaxExceptions` · 命名空间 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticAgentTaxExceptions`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 第（一）项 | 商品、服务任一价格通常包含该捐税即可。 | `art16_goods_services_tax_exception_iff`, `art16_goods_services_tax_exception_negated_iff`, `art16_goods_services_tax_exception_edges` |
| 第（二）项 | 遗产捐税。外交代表亡故且财产归其所有、位于中国境内并属动产时排除本项。 | `art16_estate_tax_exception_iff`, `art16_estate_tax_exception_negated_iff`, `art16_estate_tax_exception_edges` |
| 第（三）项 | 对私人收入征税且同一收入来源于中国境内。 | `art16_private_income_tax_exception_iff`, `art16_private_income_tax_exception_negated_iff`, `art16_private_income_tax_exception_edges` |
| 第（四）项 | 特定服务收费和该代表受领服务须同时查明。 | `art16_specific_service_fee_exception_iff`, `art16_specific_service_fee_exception_negated_iff`, `art16_specific_service_fee_exception_edges` |
| 第十六条总判定 | 主体在适用范围内、项目为捐税、四项例外均不适用。 | `art16_exemption_principle_iff`, `art16_exemption_principle_negated_iff`, `art16_exemption_principle_edges` |

要核对的是同一笔款项能否直接按第十六条免纳。先确认相关时点的外交代表身份及本条适用范围，查明款项属于捐税，再逐项检查四种例外。四项均被排除才能适用本条免税。查明任一例外即可排除本条免税，其他例外可以并存或待核。若已知事实尚不足以决定结果，则保留待核。

通常计入商品或服务价格的捐税适用第一项。第二项原则上涵盖遗产捐税，但外交代表亡故且财产是其在中国境内的动产时，该项不适用。第三项要求捐税针对私人收入，且收入来源于中国境内。第四项要求为该代表提供特定服务，并就该服务收取费用。

身份、期间、财产归属、收入来源地和收费事实须由外部核实。第二十条等涉及的其他享受主体、第二十一条的限制、条约和其他税收依据另核。排除第十六条免税仍不能单独确定纳税义务和金额。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_011/articles/第016条.md`；全国覆盖登记见 [`data/semantic_coverage/diplomatic-privileges-agent-tax-exceptions.json`](../../../data/semantic_coverage/diplomatic-privileges-agent-tax-exceptions.json)。
