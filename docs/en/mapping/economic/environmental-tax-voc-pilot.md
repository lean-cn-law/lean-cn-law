## Environmental Protection Tax Law Art. 27: Volatile Organic Compounds Pilot

Article 27 of the PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28) has three paragraphs covering the State Council's VOC pilot and measures formulation/filing, four pilot tasks, and reporting plus law amendment suggestions within five years.

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVOCPilot`, namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVOCPilot`. It does not duplicate existing `EnvironmentalTaxDischarge` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 27 para. 1 | State Council conducts pilot ∧ measures formulated by State Council ∧ filed with NPC Standing Committee → para. 1 holds. | `art27_paragraph1_iff`, `art27_paragraph1_negated_iff`, `art27_paragraph1_edges` |
| Art. 27 para. 2 | Reasonable tax scope and amount range ∧ improved monitoring and emission calculation methods ∧ strengthened coordination ∧ accelerated pilot → para. 2 holds. | `art27_paragraph2_iff`, `art27_paragraph2_negated_iff`, `art27_paragraph2_edges` |
| Art. 27 para. 3 | Years since measures effective ≤ 5 (exact Nat, threshold 5) ∧ report to NPC Standing Committee ∧ propose law amendment suggestions → para. 3 holds. | `art27_paragraph3_iff`, `art27_paragraph3_negated_iff`, `art27_paragraph3_edges` |

**Not included.** VOC scope, pilot implementation, report content and amendment suggestions are left to external facts or authoritative interpretation; "within five years from the date of effect" is captured by `yearsSincePilotImplementationMeasuresEffective ≤ 5` (0–5 holds, 6 and above fails), with the starting date and period calculation left to legal review.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVOCPilot`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxVOCPilot.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_049/articles/第027条.md`; national coverage registration is in [`data/semantic_coverage/environmental-tax-voc-pilot.json`](../../../../data/semantic_coverage/environmental-tax-voc-pilot.json).
