## Environmental Protection Tax Law Art. 15: Tax-Related Information Sharing and Work Cooperation

Article 15 of the PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28) has three paragraphs: the ecology and environment departments and tax authorities establish a tax-related information sharing platform and work cooperation mechanism; ecology and environment departments regularly transfer pollutant discharge permits, emission data, environmental violations and administrative punishments to tax authorities; tax authorities regularly transfer tax declarations, tax remittance, reductions/exemptions, unpaid tax and risk points to ecology and environment departments.

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxInformationSharing`, namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxInformationSharing`. It does not duplicate existing `EnvironmentalTaxDischarge` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 15 para. 1 | Sharing platform ∧ work cooperation mechanism → para. 1 holds. | `art15_paragraph1_iff`, `art15_paragraph1_negated_iff`, `art15_paragraph1_edges` |
| Art. 15 para. 2 | Discharge permits ∧ emission data ∧ violation information ∧ administrative punishment information all regularly transferred → para. 2 holds. | `art15_paragraph2_iff`, `art15_paragraph2_negated_iff`, `art15_paragraph2_edges` |
| Art. 15 para. 3 | Tax declarations ∧ tax remittance ∧ reductions/exemptions ∧ unpaid tax ∧ risk points all regularly transferred → para. 3 holds. | `art15_paragraph3_iff`, `art15_paragraph3_negated_iff`, `art15_paragraph3_edges` |

**Not included.** Findings on the sharing platform, cooperation mechanism, information scope and frequency of "regular" transfer are left to external facts or authoritative interpretation; "other environmental protection information" and "other environmental protection tax-related information" are non-exhaustive.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxInformationSharing`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxInformationSharing.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_049/articles/第015条.md`; national coverage registration is in [`data/semantic_coverage/environmental-tax-information-sharing.json`](../../../../data/semantic_coverage/environmental-tax-information-sharing.json).
