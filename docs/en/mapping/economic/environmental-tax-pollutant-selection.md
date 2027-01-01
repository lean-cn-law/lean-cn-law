## Environmental Protection Tax Law Art. 9: Ranking by Pollution Equivalent Quantity and Adjustment of Taxed Item Count

Article 9 of the PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28) has three paragraphs: paragraph 1 ranks taxable air pollutants by pollution equivalent quantity descending and taxes the top three; paragraph 2 distinguishes Class I and other water pollutants and taxes the top five and top three respectively; paragraph 3 allows provincial governments, based on special needs, to increase the number of taxable pollutant items at the same outlet, subject to decision by the same-level people's congress standing committee and filing with the NPC Standing Committee and the State Council.

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutantSelection`, namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutantSelection`. It does not duplicate existing `EnvironmentalTaxDischarge` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 9 para. 1 | Ranking holds ∧ taxed count = `Nat.min 3 available count` → para. 1 holds. | `art9_paragraph1_iff`, `art9_paragraph1_negated_iff`, `art9_paragraph1_edges` |
| Art. 9 para. 2 | Ranking holds ∧ Class I count = `Nat.min 5 available` ∧ other class count = `Nat.min 3 available` → para. 2 holds. | `art9_paragraph2_iff`, `art9_paragraph2_negated_iff`, `art9_paragraph2_edges` |
| Art. 9 para. 3 | Where the item count is increased, special need ∧ decision by same-level people's congress standing committee ∧ filing with NPC Standing Committee and State Council are required; no increase is treated as not triggered. | `art9_paragraph3_iff`, `art9_paragraph3_negated_iff`, `art9_paragraph3_edges` |

**Not included.** Pollutant ranking, equivalent quantities, available counts, Class I/other class distinction and decision/filing facts are left to external facts or authoritative interpretation; where fewer than the statutory number exist, all available items are taxed; exact `Nat` captures the thresholds 3 and 5.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutantSelection`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPollutantSelection.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_049/articles/第009条.md`; national coverage registration is in [`data/semantic_coverage/environmental-tax-pollutant-selection.json`](../../../../data/semantic_coverage/environmental-tax-pollutant-selection.json).
