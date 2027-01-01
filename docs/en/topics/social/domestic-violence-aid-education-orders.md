# Legal aid, perpetrator education, protection order conditions/measures and service/enforcement (Arts. 19, 22, 27, 29, 32): Anti-Domestic Violence Law thematic batch

[中文](../../../topics/social/domestic-violence-aid-education-orders.md) · [Lean model](../../../../CnLaw/Semantics/Social/DomesticViolence/AidEducationAndOrders.lean) · [Mapping shard](../../mapping/social/domestic-violence-aid-education-orders.md)

This thematic batch covers legal aid and litigation fee deferral/reduction/exemption, perpetrator legal education and psychological counseling, the three conditions for a personal safety protection order, four categories of measures, and service/enforcement division, with 7 models in total.

## Source and scope

- PRC Anti-Domestic Violence Law (`cn_06_023`, adopted 2015-12-27, effective 2016-03-01).
- Does not duplicate existing `DomesticViolence.*`, `FamilyViolence.*`, `ProtectionOrders.*` or the in-flight Arts. 8–12 PR; covers 5 articles with 7 models.
- Not included: among Arts. 7–38, remaining Arts. 35–38 are left for later batches; Arts. 8–12 have an in-flight PR.

## Boundary checked by the model

- **Art. 19**: legal aid institutions provide legal aid to DV victims; courts defer, reduce or exempt litigation fees for DV victims.
- **Art. 22**: listed organizations provide legal education to perpetrators; where necessary, psychological counseling is authorized (authorization does not mean mandatory provision).
- **Art. 27**: clear respondent, specific request, and suffered DV or facing real danger.
- **Art. 29**: where a protection order is made, four categories of measures are authorized; first three are statutory, the fourth requires protecting applicant's personal safety; without an order, measure authorization fails.
- **Art. 32**: protection order served on applicant, respondent, public security organ and residents'/villagers' committees etc.; court enforces; public security organ and committees assist.

## Examples and boundaries

- Conditional models are not triggered (established) where the actor/trigger is negated, negated where the actor holds and the duty is not performed, and undetermined where facts are undetermined.
- Under Art. 29, without a protection order every measure authorization is negated; the fourth category is negated when personal safety protection is unconfirmed.

## Questions for legal review

1. **Litigation fee relief in Art. 19**: standards and procedures for deferral, reduction and exemption.
2. **"Where necessary" counseling in Art. 22**: determination body and standards.
3. **Art. 27(3)**: standard for real danger of domestic violence.
4. **Art. 29(4)**: open-ended scope of "other measures".

## Scope and validation

- The model proves the logical consequence of the conditions in Arts. 19, 22, 27, 29, 32 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.DomesticViolence.AidEducationAndOrders`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- All 7 models provide dual iff characterisations (`.established` and `.negated` via `*_negated_iff`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/DomesticViolence/AidEducationAndOrders.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
