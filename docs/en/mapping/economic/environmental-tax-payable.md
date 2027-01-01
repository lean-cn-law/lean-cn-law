## Environmental Protection Tax Law Art. 11: Calculation of Payable Tax Amount

Article 11 of the PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28) provides four calculation rules for payable environmental protection tax: air and water pollutants by pollution equivalent quantity multiplied by the applicable tax amount, solid waste by discharge amount multiplied by the applicable tax amount, and noise by the applicable tax amount corresponding to excess decibels.

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPayable`, namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPayable`. It does not duplicate existing `EnvironmentalTaxDischarge` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 11 | Air equivalent quantity × tax amount ∧ water equivalent quantity × tax amount ∧ solid waste discharge × tax amount ∧ noise excess decibels corresponding tax amount all hold → Art. 11 holds. | `art11_iff`, `art11_negated_iff`, `art11_edges` |

**Not included.** Numerical determination of pollution equivalent quantities, solid waste discharge, excess decibels and applicable tax amounts is left to external facts or authoritative interpretation; numerical calculations are checked separately against such data.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPayable`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPayable.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_049/articles/第011条.md`; national coverage registration is in [`data/semantic_coverage/environmental-tax-payable.json`](../../../../data/semantic_coverage/environmental-tax-payable.json).
