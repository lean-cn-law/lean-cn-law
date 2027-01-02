## Environmental Protection Tax Law Art. 3: Definition of Taxable Pollutants

Article 3 of the PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28) defines taxable pollutants as air pollutants, water pollutants, solid waste and noise specified in the attached Environmental Protection Tax Items and Amounts Table and Taxable Pollutants and Equivalent Values Table.

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutants`, namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutants`. It does not duplicate existing `EnvironmentalTaxDischarge` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 3 | Air pollutants ∧ water pollutants ∧ solid waste ∧ noise all fall within the taxable pollutants specified in the two attached tables → Art. 3 definition holds. | `art3_iff`, `art3_negated_iff`, `art3_edges` |

**Not included.** Whether a specific pollutant falls within the items and equivalent values in the attached tables is left to external facts or authoritative interpretation; the provision lists four categories and does not expand taxable pollutant categories.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutants`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPollutants.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_049/articles/第003条.md`; national coverage registration is in [`data/semantic_coverage/environmental-tax-pollutants.json`](../../../../data/semantic_coverage/environmental-tax-pollutants.json).
