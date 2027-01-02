# Liability for particulars and statements on the air waybill: Civil Aviation Law Art. 121

[中文](../../../topics/economic/civil-aviation-air-waybill-particulars-liability.md) · [Lean model](../../../../CnLaw/Semantics/Economic/CivilAviation/AirWaybillParticularsLiability.lean) · [Mapping shard](../../mapping/economic/civil-aviation-air-waybill-particulars-liability.md)

Article 121 of the Civil Aviation Law makes the consignor responsible for the accuracy of particulars and statements on the air waybill relating to the cargo, and separately provides for the compensation liability of the consignor and the carrier for loss caused by defective particulars and statements.

## Source and scope

- PRC Civil Aviation Law (`cn_05_024`, revised 2025-12-27, effective 2026-07-01).
- The three paragraphs are modeled separately without duplication.
- Not included: specific findings on compliance, accuracy and completeness, loss and causation, and third parties.

## Boundary checked by the model

- **Art. 121(1)**: the consignor is responsible for the accuracy of particulars and statements on the air waybill relating to the cargo.
- **Art. 121(2)**: particulars and statements are non-compliant, incorrect or incomplete ∧ loss to the carrier or others for whom the carrier is responsible.
- **Art. 121(3)**: particulars and statements filled in by the carrier are non-compliant, incorrect or incomplete ∧ loss to the consignor or others for whom the consignor is responsible.

## Examples and boundaries

- Paragraph 1 has a single requirement: established / negated / undetermined.
- Paragraphs 2 and 3 hold when both requirements hold; they are negated when either is negated; they are undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Others for whom the carrier is responsible"**: scope.
2. **Loss and causation**: burden of proof and scope of compensation.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 121 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.CivilAviation.AirWaybillParticularsLiability`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/AirWaybillParticularsLiability.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
