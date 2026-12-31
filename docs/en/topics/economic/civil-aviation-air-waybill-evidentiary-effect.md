# Prima facie evidentiary effect of the air waybill: Civil Aviation Law Art. 122

[中文](../../../topics/economic/civil-aviation-air-waybill-evidentiary-effect.md) · [Lean model](../../../../CnLaw/Semantics/Economic/CivilAviation/AirWaybillEvidentiaryEffect.lean) · [Mapping shard](../../mapping/economic/civil-aviation-air-waybill-evidentiary-effect.md)

Article 122 of the Civil Aviation Law provides that the air waybill is prima facie evidence of contract formation, conditions of carriage and the carrier's acceptance of the cargo, and distinguishes the evidentiary effect of statements on weight, dimensions, packing and number of packages from statements on quantity, volume and condition.

## Source and scope

- PRC Civil Aviation Law (`cn_05_024`, revised 2025-12-27, effective 2026-07-01).
- Paragraph 1 is modeled independently; the two sentences of paragraph 2 are modeled separately and share the complete text.
- Not included: specific findings on prima facie evidence, in-person checking, notation or description of external condition, and what is favorable or unfavorable to the carrier.

## Boundary checked by the model

- **Art. 122(1)**: the air waybill is prima facie evidence of the conclusion of the air cargo transport contract, the conditions of carriage and the carrier's acceptance of the cargo.
- **Art. 122(2) first sentence**: statements on weight, dimensions, packing and number of packages have the effect of prima facie evidence.
- **Art. 122(2) second sentence**: quantity, volume and condition statements are present ∧ not (in-person check ∧ notation or description of external condition) → cannot constitute evidence against the carrier.

## Examples and boundaries

- Paragraph 1 and the first sentence of paragraph 2 have a single requirement: established / negated / undetermined.
- Second sentence of paragraph 2: holds where no in-person check or no notation/description of external condition; negated where both in-person check and notation/description are met.

## Questions for legal review

1. **"Prima facie evidence"**: relationship with allocation of the burden of proof.
2. **"In-person check" and "statement of external condition"**: form and record requirements.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 122 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.CivilAviation.AirWaybillEvidentiaryEffect`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/AirWaybillEvidentiaryEffect.lean --check-downstream`: 12 candidates (12 valid, 0 invalid), 12/12 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
