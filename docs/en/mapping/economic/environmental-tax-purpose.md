## Environmental Protection Tax Law Art. 1: Legislative Purpose

Article 1 of the PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28) states that the Law is enacted to protect and improve the environment, reduce pollutant emissions, and promote ecological civilization construction.

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPurpose`, namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPurpose`. It does not duplicate existing `EnvironmentalTaxDischarge`, `EnvironmentalTaxDischargeEvidence`, `EnvironmentalTaxReduction` or `EnvironmentalTaxFiling` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 1 | Protect and improve the environment ∧ reduce pollutant emissions ∧ promote ecological civilization construction → Art. 1 purpose holds. | `art1_iff`, `art1_negated_iff`, `art1_edges` |

**Not included.** Specific findings on realisation of the three purposes are left to external facts or authoritative interpretation; this provision states legislative purpose and does not directly create specific rights or obligations.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPurpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPurpose.lean --check-downstream` (9 candidates: 9 valid, 0 invalid; 9/9 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_049/articles/第001条.md`; national coverage registration is in [`data/semantic_coverage/environmental-tax-purpose.json`](../../../../data/semantic_coverage/environmental-tax-purpose.json).
