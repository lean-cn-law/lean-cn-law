## Environmental Protection Tax Law Art. 24: Encouraging Environmental Investment and Supporting Automatic Monitoring Equipment

Article 24 of the PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28) requires people's governments at all levels to encourage taxpayers to increase investment in environmental protection construction and to provide financial and policy support for taxpayer investment in pollutant automatic monitoring equipment.

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxSupport`, namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxSupport`. It does not duplicate existing `EnvironmentalTaxDischarge` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 24 | Encouraging taxpayer investment ∧ financial support for automatic monitoring equipment investment ∧ policy support for the same investment → Art. 24 holds. | `art24_iff`, `art24_negated_iff`, `art24_edges` |

**Not included.** Encouragement, construction investment and financial/policy support are left to external facts or authoritative interpretation; people's governments at all levels are treated as responsible subjects without separate subject-type gating.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxSupport`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxSupport.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_049/articles/第024条.md`; national coverage registration is in [`data/semantic_coverage/environmental-tax-support.json`](../../../../data/semantic_coverage/environmental-tax-support.json).
