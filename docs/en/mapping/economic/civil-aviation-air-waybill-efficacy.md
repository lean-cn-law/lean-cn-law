## Civil Aviation Law Art. 118: Issuance and Effect of the Air Waybill

Article 118 of the PRC Civil Aviation Law (`cn_05_024`, revised 2025-12-27, effective 2026-07-01) provides:

Cargo transport shall produce an air waybill, which takes effect after signature or seal by both parties.

The consignor's failure to present the air waybill, non-compliance of the air waybill, or its loss does not affect the existence or validity of the transport contract.

Module `CnLaw.Semantics.Economic.CivilAviation.AirWaybillEfficacy`, namespace `CnLaw.Semantics.Economic.CivilAviation.AirWaybillEfficacy`. It does not duplicate the existing `CivilAviation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 118(1) (issuance and effect) | Cargo transport ∧ air waybill issued ∧ signed or sealed by both parties → the Art. 118(1) requirement holds. | `art118_air_waybill_issuance_iff`, `art118_air_waybill_issuance_negated_iff`, `art118_air_waybill_issuance_edges` |
| Art. 118(2) (three circumstances do not affect the contract) | Consignor cannot present the air waybill, air waybill non-compliant, or air waybill lost does not affect the existence or validity of the transport contract → Article 118(2) outputs the contract existence/validity status itself, independent of the three circumstances. | `art118_air_waybill_effect_iff`, `art118_air_waybill_effect_negated_iff`, `art118_air_waybill_effect_edges` |

**Not included.** Determining cargo transport, issuance and signature or seal of the air waybill, the three circumstances, and the existence or validity of the transport contract is left to external facts or authoritative interpretation. Paragraph 2 only excludes the effect of those three circumstances on the existence or validity of the contract and does not decide other rules on contractual validity.

**Usage note.** The two paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.CivilAviation.AirWaybillEfficacy`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/AirWaybillEfficacy.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_024/articles/第118条.md`; national coverage registration is in [`data/semantic_coverage/civil-aviation-air-waybill-efficacy.json`](../../../../data/semantic_coverage/civil-aviation-air-waybill-efficacy.json).
