## Environmental Protection Tax Law Art. 8: Pollution Equivalent Quantity and Equivalent Values

Article 8 of the PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28) provides that the pollution equivalent quantity of taxable air and water pollutants is calculated by dividing the pollutant's emission amount by its pollution equivalent value, and that specific pollution equivalent values are implemented according to the attached Taxable Pollutants and Equivalent Values Table.

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxEquivalentValue`, namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxEquivalentValue`. It does not duplicate existing `EnvironmentalTaxDischarge` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 8 | Air pollutants calculated by emission divided by equivalent value ∧ water pollutants calculated by emission divided by equivalent value ∧ specific equivalent values implemented according to the attached table → Art. 8 holds. | `art8_iff`, `art8_negated_iff`, `art8_edges` |

**Not included.** Emission amounts, pollution equivalent values, calculation results and entries in the attached table are left to external facts or authoritative interpretation; this module does not transcribe numerical computations.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxEquivalentValue`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxEquivalentValue.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_049/articles/第008条.md`; national coverage registration is in [`data/semantic_coverage/environmental-tax-equivalent-value.json`](../../../../data/semantic_coverage/environmental-tax-equivalent-value.json).
