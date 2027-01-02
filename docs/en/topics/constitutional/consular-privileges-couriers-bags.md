# Consular couriers, temporary couriers and captain/master transmission of consular bags: Consular Privileges Regulations Art. 11

[中文](../../../topics/constitutional/consular-privileges-couriers-bags.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/ConsularCouriersAndBags.lean) · [Mapping shard](../../mapping/constitutional/consular-privileges-couriers-bags.md)

Article 11 of the Regulations provides for consular courier nationality, certificates and inviolability, equivalent immunity for temporary couriers, and transmission of consular bags by commercial aircraft captains or ship masters and receipt by consular posts.

## Source and scope

- PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30).
- The paragraphs and clauses are modeled separately, sharing the complete quotation of each paragraph.
- Not included: specific findings on certificates, inviolability, temporary immunity, transmission and receipt.

## Boundary checked by the model

- **Art. 11(1)**: nationality ∧ not permanently resident; courier certificate; inviolable and not subject to arrest or detention.
- **Art. 11(2)**: temporary certificate ∧ carrying period ∧ same immunity.
- **Art. 11(3)**: entrusted transmission ∧ certificate stating bag count; not regarded as courier; agreed with local PRC Government authority ∧ consular post sends member to receive.

## Examples and boundaries

- Single-requirement models: established/negated/undetermined; conjunctive models hold when all requirements hold, negated when any is negated, undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Same immunity"**: scope of temporary consular courier immunity.
2. **"Agreed with local PRC Government competent authority"**: scope and form of agreement.
3. **"Commercial ship master"**: conditions parallel to aircraft captains.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 11 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.ConsularCouriersAndBags`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/ConsularCouriersAndBags.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
