## Environmental Protection Tax Law Art. 10: Calculation Methods and Order for Emission Amounts and Decibels

Article 10 of the PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28) provides four methods and their order for calculating emission amounts of taxable air pollutants, water pollutants and solid waste and decibels of noise: automatic monitoring data, monitoring agency data, discharge coefficient and material balance method, and provincial sampling estimation verification.

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCalculationMethods`, namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCalculationMethods`. It does not duplicate existing `EnvironmentalTaxDischarge` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 10 | Automatic monitoring equipment installed → automatic monitoring data ∧ not installed → monitoring agency data ∧ no monitoring conditions → discharge coefficient and material balance ∧ cannot use items 1–3 → provincial sampling estimation; all four conditional norms hold → Art. 10 holds. | `art10_iff`, `art10_negated_iff`, `art10_edges` |

**Not included.** Applicable conditions, monitoring data, discharge coefficients, material balance and sampling results are left to external facts or authoritative interpretation; the four items follow the statutory order and no extra mutual-exclusion inequality is imposed.

**Usage note.** Uses the strong Kleene conditional norm model `condition.not.or consequence`; the model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCalculationMethods`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxCalculationMethods.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_049/articles/第010条.md`; national coverage registration is in [`data/semantic_coverage/environmental-tax-calculation-methods.json`](../../../../data/semantic_coverage/environmental-tax-calculation-methods.json).
