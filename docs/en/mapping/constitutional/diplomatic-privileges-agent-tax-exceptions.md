## Diplomatic Privileges Regulations Art. 16: Tax Exemptions of Diplomatic Agents and Exceptions

Article 16 of the PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05) provides that diplomatic agents are exempt from duties and taxes, with four exceptions: taxes included in prices of goods or services, estate taxes (except movable property in China at death), taxes on private income sourced in China, and fees for specific services.

Module `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticAgentTaxExceptions`, namespace `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticAgentTaxExceptions`. It does not duplicate existing `DiplomaticPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 16 exemption principle | Diplomatic agents exempt from duties and taxes → principle holds. | `art16_exemption_principle_iff`, `art16_exemption_principle_negated_iff`, `art16_exemption_principle_edges` |
| Art. 16 item (1) | Taxes normally included in goods or services prices are excluded. | `art16_goods_services_tax_exception_iff`, `art16_goods_services_tax_exception_negated_iff`, `art16_goods_services_tax_exception_edges` |
| Art. 16 item (2) | Estate taxes are excluded (movable property in China at death is not excluded). | `art16_estate_tax_exception_iff`, `art16_estate_tax_exception_negated_iff`, `art16_estate_tax_exception_edges` |
| Art. 16 item (3) | Taxes on private income sourced in China are excluded. | `art16_private_income_tax_exception_iff`, `art16_private_income_tax_exception_negated_iff`, `art16_private_income_tax_exception_edges` |
| Art. 16 item (4) | Fees for specific services are excluded. | `art16_specific_service_fee_exception_iff`, `art16_specific_service_fee_exception_negated_iff`, `art16_specific_service_fee_exception_edges` |

**Not included.** Specific findings on diplomatic agent status, nature of each tax and scope of specific services are left to external facts or authoritative interpretation.

**Usage note.** The principle and four exceptions are modeled separately; the quotation includes the complete list. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticAgentTaxExceptions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticAgentTaxExceptions.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_011/articles/第016条.md`; national coverage registration is in [`data/semantic_coverage/diplomatic-privileges-agent-tax-exceptions.json`](../../../../data/semantic_coverage/diplomatic-privileges-agent-tax-exceptions.json).
