## Environmental Protection Tax Law Art. 7: Tax Basis

Article 7 of the PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28) determines the tax basis for four categories of taxable pollutants: air and water pollutants by pollution equivalent quantity converted from emission amounts, solid waste by discharge amount, and noise by decibels exceeding the national standard.

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTaxBasis`, namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTaxBasis`. It does not duplicate existing `EnvironmentalTaxDischarge` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 7 | Air pollutants by pollution equivalent quantity ∧ water pollutants by pollution equivalent quantity ∧ solid waste by discharge amount ∧ noise by excess decibels → Art. 7 holds. | `art7_iff`, `art7_negated_iff`, `art7_edges` |

**Not included.** Specific determination and calculation of emission amounts, pollution equivalent quantities, solid waste discharge and excess decibels are left to external facts or authoritative interpretation.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTaxBasis`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxTaxBasis.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_049/articles/第007条.md`; national coverage registration is in [`data/semantic_coverage/environmental-tax-tax-basis.json`](../../../../data/semantic_coverage/environmental-tax-tax-basis.json).
