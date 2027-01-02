# Issuance and effect of the air waybill: Civil Aviation Law Art. 118

[中文](../../../topics/economic/civil-aviation-air-waybill-efficacy.md) · [Lean model](../../../../CnLaw/Semantics/Economic/CivilAviation/AirWaybillEfficacy.lean) · [Mapping shard](../../mapping/economic/civil-aviation-air-waybill-efficacy.md)

Article 118 of the Civil Aviation Law provides that cargo transport shall produce an air waybill, effective after signature or seal by both parties, and that the consignor's failure to present the air waybill, non-compliance of the air waybill, or its loss does not affect the existence or validity of the transport contract.

## Source and scope

- PRC Civil Aviation Law (`cn_05_024`, revised 2025-12-27, effective 2026-07-01).
- The two paragraphs are modeled separately without duplication.
- Not included: specific findings on cargo transport, issuance and signature or seal, the three circumstances, and the existence or validity of the transport contract; paragraph 2 does not decide other rules on contractual validity.

## Boundary checked by the model

- **Art. 118(1)**: cargo transport ∧ air waybill issued ∧ signed or sealed by both parties.
- **Art. 118(2)**: failure to present, non-compliance or loss does not affect the existence or validity of the transport contract; the model outputs the contract existence/validity status itself, independent of the three circumstances.

## Examples and boundaries

- Paragraph 1 holds when all three requirements hold; it is negated when any is negated; it is undetermined when the rest hold and some condition is undetermined.
- Paragraph 2 outputs the transport contract existence/validity status: established when the contract exists or is valid, negated when it is negated, undetermined when it is undetermined; established, negated or undetermined status of the three circumstances does not change the output.

## Questions for legal review

1. **"Does not affect the existence or validity of the transport contract"**: relationship with general rules on contractual validity.
2. **"Signature or seal by both parties"**: specific form requirements for signature or seal.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 118 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.CivilAviation.AirWaybillEfficacy`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/AirWaybillEfficacy.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
