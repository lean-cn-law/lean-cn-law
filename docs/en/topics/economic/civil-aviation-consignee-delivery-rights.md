# Consignee's rights and duties to take delivery: Civil Aviation Law Art. 124

[中文](../../../topics/economic/civil-aviation-consignee-delivery-rights.md) · [Lean model](../../../../CnLaw/Semantics/Economic/CivilAviation/ConsigneeDeliveryRights.lean) · [Mapping shard](../../mapping/economic/civil-aviation-consignee-delivery-rights.md)

Article 124 of the Civil Aviation Law provides for the consignee's right to take delivery, notice on arrival and timely pickup, overdue-pickup fees, claims where cargo is admitted lost or has not arrived seven days after the due date, and the preservation of relationships between consignor and consignee and third parties.

## Source and scope

- PRC Civil Aviation Law (`cn_05_024`, revised 2025-12-27, effective 2026-07-01).
- The four paragraphs and their clauses are modeled separately; models sharing the complete quotation of one paragraph are noted.
- Not included: specific findings on facts and legal concepts; "seven days" in paragraph 3 is expressed as an exact integer number of days.

## Boundary checked by the model

- **Art. 124(1)**: not among Art. 123 situations ∧ cargo arrived at destination ∧ due amounts paid ∧ transport conditions performed.
- **Art. 124(2) first sentence**: no other agreement ∧ cargo arrived ∧ immediate notice; timely pickup by the consignee is modeled separately.
- **Art. 124(2) second sentence**: overdue pickup ∧ pays storage and other costs.
- **Art. 124(3)**: admits loss ∨ (seven days elapsed since due arrival ∧ still not arrived).
- **Art. 124(4)**: consignor-consignee relationship and third-party relationships are both unaffected.

## Examples and boundaries

- Conjunctive models: hold when all requirements hold; negated when any is negated.
- Paragraph 3: 6 days does not satisfy; 7 and 8 days satisfy; admission of loss satisfies alone; without admission and with no seven days or cargo arrived, negated; undetermined when partly undetermined.

## Questions for legal review

1. **"Seven days after the due arrival date"**: starting point and nature of the period (calendar or working days).
2. **"Other agreement"**: scope of variation of the notice duty.
3. **"Relationships of third parties"**: scope of third parties and succession of rights.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 124 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.CivilAviation.ConsigneeDeliveryRights`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/ConsigneeDeliveryRights.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
