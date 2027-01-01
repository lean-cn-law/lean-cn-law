# Legal aid, perpetrator education, protection order conditions/measures and service/enforcement (Arts. 19, 22, 27, 29, 32): Anti-Domestic Violence Law thematic batch

[中文](../../../topics/social/domestic-violence-aid-education-orders.md) · [Lean model](../../../../CnLaw/Semantics/Social/DomesticViolence/AidEducationAndOrders.lean) · [Mapping shard](../../mapping/social/domestic-violence-aid-education-orders.md)

This thematic batch covers legal aid and litigation fee deferral/reduction/exemption, perpetrator legal education and psychological counseling, the three conditions for a personal safety protection order, four categories of measures, and service/enforcement division, with 7 models in total.

## Source and scope

- PRC Anti-Domestic Violence Law (`cn_06_023`, adopted 2015-12-27, effective 2016-03-01).
- Does not duplicate existing `DomesticViolence.*`, `FamilyViolence.*`, `ProtectionOrders.*` or the in-flight Arts. 8–12 PR; covers 5 articles with 7 models.
- Arts. 8–12 (#4581) and 35–38 (#5356) are covered in separate submissions.

## Boundary checked by the model

- **Art. 19**: legal aid institutions provide legal aid to DV victims; courts defer, reduce or exempt litigation fees for DV victims.
- **Art. 22** requires the organizations it covers to provide legal education to perpetrators. It also permits these organizations to provide necessary psychological counseling to a perpetrator or victim of domestic violence. Either role suffices for the same individual. If both are ruled out, this article supplies no authority.
- **Art. 27**: clear respondent, specific request, and suffered DV or facing real danger.
- **Art. 29**: where a protection order is made, four categories of measures are authorized; first three are statutory, the fourth requires protecting applicant's personal safety; without an order, measure authorization fails.
- **Art. 32**: protection order served on applicant, respondent, public security organ and residents'/villagers' committees etc.; court enforces; public security organ and committees assist.

## Examples and boundaries

- For the education duty under Art. 22, a confirmed absence of the trigger satisfies the conditional statement without proving that education took place. Counseling is a separate permission. If the organization qualifies and counseling is necessary, eligibility as either a perpetrator or a victim suffices. A person who is neither falls outside this permission. If one role is ruled out and the other is unknown, eligibility remains unresolved.
- Under Art. 29, an order that has not been made authorizes none of the measures. Once the order is made, an “other measure” that fails to protect the applicant’s personal safety falls outside the authorization. If its protective effect is unknown, the result is undetermined.

## Questions for legal review

1. **Litigation fee relief in Art. 19**: standards and procedures for deferral, reduction and exemption.
2. **Counseling under Art. 22** requires checking the organization, the recipient’s status, and who assesses necessity under which criteria. Permission creates no duty to counsel. A negative result leaves other legal grounds open.
3. **Art. 27(3)**: standard for real danger of domestic violence.
4. **Art. 29(4)**: open-ended scope of "other measures".

## Scope and validation

- The model proves the logical consequence of the conditions in Arts. 19, 22, 27, 29, 32 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.DomesticViolence.AidEducationAndOrders`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- All 7 models provide dual iff characterisations (`.established` and `.negated` via `*_negated_iff`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/DomesticViolence/AidEducationAndOrders.lean --max-mutants-per-module 77 --check-downstream` detected all 77 mutants. None were invalid.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
