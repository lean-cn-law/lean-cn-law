## Environmental Protection Tax Law Art. 28: Collecting Environmental Protection Tax and Ceasing Sewage Fees

Article 28 of the PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28) provides that from the commencement date, environmental protection tax is collected under this Law and sewage fees are no longer collected.

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTransition`, namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTransition`. It does not duplicate existing `EnvironmentalTaxDischarge` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 28 | Collection of environmental protection tax under this Law from commencement ∧ no longer collecting sewage fees → Art. 28 holds. | `art28_iff`, `art28_negated_iff`, `art28_edges` |

**Not included.** The commencement date, collection of environmental protection tax and cessation of sewage fees are left to external facts or authoritative interpretation; the specific commencement date is in Art. 29.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTransition`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxTransition.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_049/articles/第028条.md`; national coverage registration is in [`data/semantic_coverage/environmental-tax-transition.json`](../../../../data/semantic_coverage/environmental-tax-transition.json).
