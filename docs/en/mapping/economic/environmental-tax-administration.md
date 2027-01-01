## Environmental Protection Tax Law Art. 14: Collection and Administration System

Article 14 of the PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28) has three paragraphs: tax authorities collect and administer the tax under the Tax Collection and Administration Law and this Law; ecology and environment departments are responsible for pollutant monitoring management under this Law and environmental protection laws and regulations; local people's governments at or above county level establish a division-of-labor cooperation mechanism, strengthen collection administration and ensure timely full remittance to the treasury.

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxAdministration`, namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxAdministration`. It does not duplicate existing `EnvironmentalTaxDischarge` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 14 para. 1 | Tax authority collection and administration ∧ under the Tax Collection and Administration Law ∧ under this Law → para. 1 holds. | `art14_paragraph1_iff`, `art14_paragraph1_negated_iff`, `art14_paragraph1_edges` |
| Art. 14 para. 2 | Ecology and environment department responsible for monitoring management ∧ under this Law and environmental protection laws and regulations → para. 2 holds. | `art14_paragraph2_iff`, `art14_paragraph2_negated_iff`, `art14_paragraph2_edges` |
| Art. 14 para. 3 | Division-of-labor cooperation mechanism ∧ strengthened collection administration ∧ timely full remittance to treasury → para. 3 holds. | `art14_paragraph3_iff`, `art14_paragraph3_negated_iff`, `art14_paragraph3_edges` |

**Not included.** Specific findings on collection administration, monitoring management, cooperation mechanisms and the scope of "relevant provisions" and "relevant environmental protection laws and regulations" are left to external facts or authoritative interpretation; tax authorities, ecology and environment departments and county-level and above local governments are treated as responsible subjects without separate subject-type gating.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxAdministration`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxAdministration.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_049/articles/第014条.md`; national coverage registration is in [`data/semantic_coverage/environmental-tax-administration.json`](../../../../data/semantic_coverage/environmental-tax-administration.json).
