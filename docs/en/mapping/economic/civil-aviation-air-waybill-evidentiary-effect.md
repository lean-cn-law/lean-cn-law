## Civil Aviation Law Art. 122: Prima Facie Evidentiary Effect of the Air Waybill

Article 122 of the PRC Civil Aviation Law (`cn_05_024`, revised 2025-12-27, effective 2026-07-01) provides:

The air waybill is prima facie evidence of the conclusion of the air cargo transport contract, the conditions of carriage and the carrier's acceptance of the cargo.

Statements on the air waybill relating to the weight, dimensions, packing and number of packages of the cargo have the effect of prima facie evidence. Except where the carrier and consignor have checked the cargo in person and the air waybill notes the check or contains a statement of the external condition of the cargo, statements on the air waybill relating to the quantity, volume and condition of the cargo cannot constitute evidence against the carrier.

Module `CnLaw.Semantics.Economic.CivilAviation.AirWaybillEvidentiaryEffect`, namespace `CnLaw.Semantics.Economic.CivilAviation.AirWaybillEvidentiaryEffect`. It does not duplicate the existing `CivilAviation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 122(1) (prima facie evidence of contract and acceptance) | The air waybill is prima facie evidence of the conclusion of the air cargo transport contract, the conditions of carriage and the carrier's acceptance of the cargo → the Art. 122(1) requirement holds. | `art122_air_waybill_prima_facie_iff`, `art122_air_waybill_prima_facie_negated_iff`, `art122_air_waybill_prima_facie_edges` |
| Art. 122(2) first sentence (weight, dimensions, packing and package count) | Statements on the air waybill relating to weight, dimensions, packing and number of packages have the effect of prima facie evidence → this sentence's requirement holds. | `art122_weight_packing_prima_facie_iff`, `art122_weight_packing_prima_facie_negated_iff`, `art122_weight_packing_prima_facie_edges` |
| Art. 122(2) second sentence (exclusion of quantity, volume and condition statements) | Statements on quantity, volume and condition are present ∧ not (checked in person by carrier and consignor ∧ noted on the air waybill or described external condition) → cannot constitute evidence against the carrier; this sentence's requirement holds. | `art122_quantity_volume_condition_evidence_iff`, `art122_quantity_volume_condition_evidence_negated_iff`, `art122_quantity_volume_condition_evidence_edges` |

**Not included.** Determining prima facie evidence, in-person checking, notation or description of external condition, and what is favorable or unfavorable to the carrier is left to external facts or authoritative interpretation.

**Usage note.** Paragraph 1 is modeled independently; the two sentences of paragraph 2 are modeled separately and share the full quote of Art. 122(2). The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.CivilAviation.AirWaybillEvidentiaryEffect`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/AirWaybillEvidentiaryEffect.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; 12/12 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_024/articles/第122条.md`; national coverage registration is in [`data/semantic_coverage/civil-aviation-air-waybill-evidentiary-effect.json`](../../../../data/semantic_coverage/civil-aviation-air-waybill-evidentiary-effect.json).
