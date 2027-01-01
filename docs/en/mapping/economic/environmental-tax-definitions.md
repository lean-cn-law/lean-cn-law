## Environmental Protection Tax Law Art. 25: Statutory Definitions

Article 25 of the PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28) defines pollution equivalent, pollutant discharge coefficient and material balance, and states that different pollutants with the same pollution equivalent in the same medium have basically equivalent pollution degrees.

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDefinitions`, namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDefinitions`. It does not duplicate existing `EnvironmentalTaxDischarge` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 25 | Pollution equivalent definition ∧ same-equivalent pollutants in same medium basically equivalent ∧ discharge coefficient definition ∧ material balance definition all hold → Art. 25 definitions hold. | `art25_iff`, `art25_negated_iff`, `art25_edges` |

**Not included.** Application of judgments such as "harmfulness to the environment", "technical and economic feasibility", "normal technical, economic and management conditions" and "conservation of mass" to individual cases is left to external facts or authoritative interpretation.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDefinitions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxDefinitions.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_049/articles/第025条.md`; national coverage registration is in [`data/semantic_coverage/environmental-tax-definitions.json`](../../../../data/semantic_coverage/environmental-tax-definitions.json).
