# Filling in the air waybill: Civil Aviation Law Art. 119

[中文](../../../topics/economic/civil-aviation-air-waybill-filling.md) · [Lean model](../../../../CnLaw/Semantics/Economic/CivilAviation/AirWaybillFilling.lean) · [Mapping shard](../../mapping/economic/civil-aviation-air-waybill-filling.md)

Article 119 of the Civil Aviation Law provides that the consignor shall fill in the air waybill and deliver it together with the cargo to the carrier, and that where the carrier fills it in at the consignor's request it shall, absent contrary evidence, be deemed to have filled it in on behalf of the consignor.

## Source and scope

- PRC Civil Aviation Law (`cn_05_024`, revised 2025-12-27, effective 2026-07-01).
- The two paragraphs are modeled separately without duplication.
- Not included: specific findings on filling in the air waybill, delivery to the carrier, filling in at the consignor's request, and absence of contrary evidence.

## Boundary checked by the model

- **Art. 119(1)**: consignor fills in the air waybill ∧ delivers it together with the cargo to the carrier.
- **Art. 119(2)**: carrier fills in the air waybill at the consignor's request ∧ no contrary evidence → deemed filling in on behalf of the consignor.

## Examples and boundaries

- Paragraph 1 holds when both requirements hold; it is negated when either is negated; it is undetermined when the rest hold and some condition is undetermined.
- Paragraph 2 holds when both requirements hold; it is negated when either is negated; it is undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Deemed to have filled it in on behalf of the consignor"**: legal effect and rebuttability.
2. **"Contrary evidence"**: types of evidence and standard of proof.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 119 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.CivilAviation.AirWaybillFilling`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/AirWaybillFilling.lean --check-downstream`: 12 candidates (12 valid, 0 invalid), 12/12 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
