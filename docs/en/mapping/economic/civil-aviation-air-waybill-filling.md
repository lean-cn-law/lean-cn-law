## Civil Aviation Law Art. 119: Filling in the Air Waybill

Article 119 of the PRC Civil Aviation Law (`cn_05_024`, revised 2025-12-27, effective 2026-07-01) provides:

The consignor shall fill in the air waybill and deliver it together with the cargo to the carrier.

Where the carrier fills in the air waybill at the consignor's request, it shall, in the absence of contrary evidence, be deemed to have filled it in on behalf of the consignor.

Module `CnLaw.Semantics.Economic.CivilAviation.AirWaybillFilling`, namespace `CnLaw.Semantics.Economic.CivilAviation.AirWaybillFilling`. It does not duplicate the existing `CivilAviation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 119(1) (consignor fills in and delivers) | Consignor fills in the air waybill ∧ delivers it together with the cargo to the carrier → the Art. 119(1) requirement holds. | `art119_consignor_filling_iff`, `art119_consignor_filling_negated_iff`, `art119_consignor_filling_edges` |
| Art. 119(2) (carrier fills in for the consignor) | Carrier fills in the air waybill at the consignor's request ∧ no contrary evidence → deemed filling in on behalf of the consignor; the Art. 119(2) requirement holds. | `art119_carrier_filling_iff`, `art119_carrier_filling_negated_iff`, `art119_carrier_filling_edges` |

**Not included.** Determining the filling in of the air waybill, delivery together with the cargo to the carrier, filling in at the consignor's request, and the absence of contrary evidence is left to external facts or authoritative interpretation.

**Usage note.** The two paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.CivilAviation.AirWaybillFilling`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/AirWaybillFilling.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; 12/12 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_024/articles/第119条.md`; national coverage registration is in [`data/semantic_coverage/civil-aviation-air-waybill-filling.json`](../../../../data/semantic_coverage/civil-aviation-air-waybill-filling.json).
