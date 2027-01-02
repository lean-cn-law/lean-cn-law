## Consular Privileges Regulations Art. 17: Tax Exemptions of Consular Officers and Administrative/Technical Staff, Exceptions and Service Staff Wages

Article 17 of the PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30) provides that consular officers and consular administrative and technical staff are exempt from duties and taxes with five exceptions, and that wages received by consular service staff for services are exempt.

Module `CnLaw.Semantics.Constitutional.ConsularPrivileges.TaxExemptionsAndExceptions`, namespace `CnLaw.Semantics.Constitutional.ConsularPrivileges.TaxExemptionsAndExceptions`. It does not duplicate existing `ConsularPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 17(1) exemption principle | Officers and admin/technical staff exempt → principle holds. | `art17_exemption_principle_iff`, `art17_exemption_principle_negated_iff`, `art17_exemption_principle_edges` |
| Art. 17 item (1) | Taxes included in goods or services prices are excluded. | `art17_item1_iff`, `art17_item1_negated_iff`, `art17_item1_edges` |
| Art. 17 item (2) | Taxes on private immovable property in China excluded (except used as consular premises). | `art17_item2_iff`, `art17_item2_negated_iff`, `art17_item2_edges` |
| Art. 17 item (3) | Estate taxes excluded (movable property in China at consular officer's death exempt). | `art17_item3_iff`, `art17_item3_negated_iff`, `art17_item3_edges` |
| Art. 17 item (4) | Taxes on private income sourced in China excluded. | `art17_item4_iff`, `art17_item4_negated_iff`, `art17_item4_edges` |
| Art. 17 item (5) | Fees for specific services excluded. | `art17_item5_iff`, `art17_item5_negated_iff`, `art17_item5_edges` |
| Art. 17(2) | Wages of consular service staff for services are exempt. | `art17_service_staff_wages_iff`, `art17_service_staff_wages_negated_iff`, `art17_service_staff_wages_edges` |

**Not included.** Specific findings on personnel categories, nature of each tax, specific services and wages are left to external facts or authoritative interpretation.

**Usage note.** The principle, five exceptions and paragraph 2 are modeled separately; the paragraph 1 quotation includes the complete list. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.TaxExemptionsAndExceptions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/TaxExemptionsAndExceptions.lean --check-downstream` (4 candidates: 4 valid, 0 invalid; 4/4 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_019/articles/第017条.md`; national coverage registration is in [`data/semantic_coverage/consular-privileges-tax-exceptions.json`](../../../../data/semantic_coverage/consular-privileges-tax-exceptions.json).
