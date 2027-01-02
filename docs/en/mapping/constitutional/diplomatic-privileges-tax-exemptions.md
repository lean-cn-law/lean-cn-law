## Diplomatic Privileges Regulations Art. 5: Tax Exemptions for Embassy Premises and Official Fees

Article 5 of the PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05) provides that embassy premises are exempt from duties and taxes (except fees charged for specific services), and that fees and charges collected by the embassy for official business are exempt.

Module `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TaxExemptions`, namespace `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TaxExemptions`. It does not duplicate existing `DiplomaticPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 5(1) exemption principle | Embassy premises exempt from duties and taxes → exemption principle holds. | `art5_premises_exemption_iff`, `art5_premises_exemption_negated_iff`, `art5_premises_exemption_edges` |
| Art. 5(1) proviso | Fees charged for specific services are outside the exemption → proviso holds. | `art5_service_fee_exception_iff`, `art5_service_fee_exception_negated_iff`, `art5_service_fee_exception_edges` |
| Art. 5(2) | Fees and charges collected for official business are exempt → paragraph 2 holds. | `art5_official_fees_exemption_iff`, `art5_official_fees_exemption_negated_iff`, `art5_official_fees_exemption_edges` |

**Not included.** Specific findings on premises, specific services, fees/charges and tax types are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs and clauses are modeled separately; the two models of paragraph 1 share its complete quotation. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TaxExemptions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/TaxExemptions.lean --check-downstream` (4 candidates: 4 valid, 0 invalid; 4/4 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_011/articles/第005条.md`; national coverage registration is in [`data/semantic_coverage/diplomatic-privileges-tax-exemptions.json`](../../../../data/semantic_coverage/diplomatic-privileges-tax-exemptions.json).
