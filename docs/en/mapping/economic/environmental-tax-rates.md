## Environmental Protection Tax Law Art. 6: Tax Items, Amounts and Local Applicable Tax Amounts

Article 6 of the PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28) has two paragraphs: paragraph 1 requires tax items and amounts to be implemented according to the attached Environmental Protection Tax Items and Amounts Table; paragraph 2 sets out the procedure for determining and adjusting specific applicable tax amounts for taxable air and water pollutants, including provincial government proposal after considering three factors within the statutory range, decision by the same-level people's congress standing committee, and filing with the NPC Standing Committee and the State Council.

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxRates`, namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxRates`. It does not duplicate existing `EnvironmentalTaxDischarge` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 6 para. 1 | Tax items ∧ tax amounts both implemented according to the attached table → para. 1 holds. | `art6_paragraph1_iff`, `art6_paragraph1_negated_iff`, `art6_paragraph1_edges` |
| Art. 6 para. 2 | Provincial government proposal ∧ three consideration factors ∧ within tax amount range ∧ decision by same-level people's congress standing committee ∧ filing with NPC Standing Committee and State Council → para. 2 holds. | `art6_paragraph2_iff`, `art6_paragraph2_negated_iff`, `art6_paragraph2_edges` |

**Not included.** The tax amount range, three factors and filing procedure are left to external facts or authoritative interpretation; provincial-level people's governments are treated as proposing subjects without separate subject-type gating.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxRates`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxRates.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_049/articles/第006条.md`; national coverage registration is in [`data/semantic_coverage/environmental-tax-rates.json`](../../../../data/semantic_coverage/environmental-tax-rates.json).
