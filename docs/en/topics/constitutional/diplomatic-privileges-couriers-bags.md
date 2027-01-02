# Diplomatic couriers, temporary couriers and captain transmission of diplomatic bags: Diplomatic Privileges Regulations Art. 11

[中文](../../../topics/constitutional/diplomatic-privileges-couriers-bags.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticCouriersAndBags.lean) · [Mapping shard](../../mapping/constitutional/diplomatic-privileges-couriers-bags.md)

Article 11 of the Regulations provides for courier certificates and inviolability, equivalent immunity for temporary couriers, and transmission of diplomatic bags by commercial aircraft captains.

## Source and scope

- PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05).
- The paragraphs and clauses are modeled separately, sharing the complete quotation of each paragraph.
- Not included: specific findings on certificates, inviolability, temporary immunity, captain transmission and receipt.

## Boundary checked by the model

- **Art. 11(1)**: courier certificate; inviolable and not subject to arrest or detention.
- **Art. 11(2)**: temporary courier certificate ∧ while carrying bag ∧ same immunity.
- **Art. 11(3)**: captain entrusted to transmit ∧ certificate stating bag count; not regarded as courier; embassy sends personnel to receive bag.

## Examples and boundaries

- Single-requirement models: established/negated/undetermined; conjunctive models hold when all requirements hold, negated when any is negated, undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Courier certificate"**: form and verification.
2. **"Same immunity"**: scope of temporary courier immunity.
3. **"Not regarded as diplomatic courier"**: legal status of the captain.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 11 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticCouriersAndBags`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticCouriersAndBags.lean --check-downstream`: 18 candidates (18 valid, 0 invalid), 18/18 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
