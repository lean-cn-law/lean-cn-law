## Diplomatic Privileges Regulations Art. 16: Tax Exemptions of Diplomatic Agents and Exceptions

[PRC Regulations on Diplomatic Privileges and Immunities, Article 16](https://www.mfa.gov.cn/web/lbfw_673061/fgzl_673083/202201/t20220114_10495611.shtml) (`cn_02_011`, adopted and effective 1986-09-05).

Module `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticAgentTaxExceptions` · namespace `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticAgentTaxExceptions`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Item 1 | Normal inclusion in either price suffices. | `art16_goods_services_tax_exception_iff`, `art16_goods_services_tax_exception_negated_iff`, `art16_goods_services_tax_exception_edges` |
| Item 2 | Estate taxes except on the deceased agent’s own movable property in China. | `art16_estate_tax_exception_iff`, `art16_estate_tax_exception_negated_iff`, `art16_estate_tax_exception_edges` |
| Item 3 | Tax on private income with a source in China. | `art16_private_income_tax_exception_iff`, `art16_private_income_tax_exception_negated_iff`, `art16_private_income_tax_exception_edges` |
| Item 4 | A specific service fee and provision of that service to the agent. | `art16_specific_service_fee_exception_iff`, `art16_specific_service_fee_exception_negated_iff`, `art16_specific_service_fee_exception_edges` |
| Article 16 | Agent in scope, a duty or tax and no applicable exception. | `art16_exemption_principle_iff`, `art16_exemption_principle_negated_iff`, `art16_exemption_principle_edges` |

Evaluate one charge at a time. Direct exemption under Article 16 requires a diplomatic agent within scope at the relevant time, a duty or tax and the exclusion of all four exceptions. A single applicable exception defeats the exemption even if another is pending or also applies. Keep the answer open when the known facts do not settle it.

Item 1 covers taxes normally included in goods or service prices. Item 2 covers estate taxes unless the agent has died and the asset is the agent’s own movable property situated in China. Item 3 requires a tax on private income sourced in China. Item 4 requires a fee for a specific service provided to the agent.

Status, timing, ownership, source and billing facts require independent evidence. Other beneficiaries under Article 20, limits under Article 21, treaties and other tax rules require separate review. A negative result alone does not establish tax liability or the amount due.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_011/articles/第016条.md`; national coverage registration is in [`data/semantic_coverage/diplomatic-privileges-agent-tax-exceptions.json`](../../../../data/semantic_coverage/diplomatic-privileges-agent-tax-exceptions.json).
