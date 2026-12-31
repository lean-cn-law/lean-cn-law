## Civil Aviation Law Art. 121: Liability for Particulars and Statements on the Air Waybill

Article 121 of the PRC Civil Aviation Law (`cn_05_024`, revised 2025-12-27, effective 2026-07-01) provides:

The consignor shall be responsible for the accuracy of the particulars and statements on the air waybill relating to the cargo.

Where the particulars and statements on the air waybill are non-compliant, incorrect or incomplete and cause loss to the carrier or others for whom the carrier is responsible, the consignor shall bear liability for compensation.

Where the particulars and statements filled in on the air waybill by the carrier are non-compliant, incorrect or incomplete and cause loss to the consignor or others for whom the consignor is responsible, the carrier shall bear liability for compensation.

Module `CnLaw.Semantics.Economic.CivilAviation.AirWaybillParticularsLiability`, namespace `CnLaw.Semantics.Economic.CivilAviation.AirWaybillParticularsLiability`. It does not duplicate the existing `CivilAviation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 121(1) (accuracy responsibility) | Consignor is responsible for the accuracy of particulars and statements on the air waybill relating to the cargo → the Art. 121(1) requirement holds. | `art121_consignor_accuracy_iff`, `art121_consignor_accuracy_negated_iff`, `art121_consignor_accuracy_edges` |
| Art. 121(2) (consignor's compensation liability) | Particulars and statements on the air waybill are non-compliant, incorrect or incomplete ∧ cause loss to the carrier or others for whom the carrier is responsible → consignor bears compensation liability; the Art. 121(2) requirement holds. | `art121_consignor_liability_iff`, `art121_consignor_liability_negated_iff`, `art121_consignor_liability_edges` |
| Art. 121(3) (carrier's compensation liability) | Particulars and statements filled in by the carrier on the air waybill are non-compliant, incorrect or incomplete ∧ cause loss to the consignor or others for whom the consignor is responsible → carrier bears compensation liability; the Art. 121(3) requirement holds. | `art121_carrier_liability_iff`, `art121_carrier_liability_negated_iff`, `art121_carrier_liability_edges` |

**Not included.** Determining compliance, accuracy and completeness of particulars and statements, loss and causation, and the responsible parties and third parties is left to external facts or authoritative interpretation.

**Usage note.** The three paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.CivilAviation.AirWaybillParticularsLiability`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/AirWaybillParticularsLiability.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_024/articles/第121条.md`; national coverage registration is in [`data/semantic_coverage/civil-aviation-air-waybill-particulars-liability.json`](../../../../data/semantic_coverage/civil-aviation-air-waybill-particulars-liability.json).
