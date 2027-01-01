# Failure-to-report sanctions, state staff liability, reference application and commencement (Arts. 35–38): Anti-Domestic Violence Law thematic batch

[中文](../../../topics/social/domestic-violence-liability-supplementary.md) · [Lean model](../../../../CnLaw/Semantics/Social/DomesticViolence/LiabilityAndSupplementary.lean) · [Mapping shard](../../mapping/social/domestic-violence-liability-supplementary.md)

This thematic batch covers Art. 35 sanctions for failure to report under Art. 14, Art. 36 disciplinary and criminal liability of state staff, Art. 37 reference application to violence between persons living together other than family members, and Art. 38 effective date 2016-03-01, completing 38/38 articles of the Law covered by open PRs.

## Source and scope

- PRC Anti-Domestic Violence Law (`cn_06_023`, adopted 2015-12-27, effective 2016-03-01).
- Does not duplicate existing `DomesticViolence.*`, `FamilyViolence.*`, `ProtectionOrders.*` or the in-flight Arts. 8–12 PR; covers 4 articles with 5 models; after this batch all 38/38 articles are covered by open PRs.

## Boundary checked by the model

- **Art. 35**: listed institutions/staff failing to report to public security under Art. 14 with serious consequences are sanctioned by the superior department or unit.
- **Art. 36**: state staff responsible for anti-DV work committing dereliction, abuse of power or favoritism are disciplined; where a crime is constituted, criminal liability is pursued.
- **Art. 37**: violence between persons living together other than family members applies this Law by reference.
- **Art. 38**: effective 2016-03-01; 2016-02-29 negated, 2016-03-01 and later established, invalid dates undetermined.

## Examples and boundaries

- Conditional models are not triggered (established) where the actor or premise is negated, negated where actor and premise hold but the consequence is not fulfilled, and undetermined where facts are undetermined.
- Art. 38 boundary: 2016-02-29 (valid leap day) negated, 2016-03-01 established, publication date 2015-12-27 negated, invalid 2016-02-30 undetermined.

## Questions for legal review

1. **Art. 35 and Art. 14 reporting duty**: subject, time limit and "serious consequences".
2. **Art. 36 crime elements**: boundary between misconduct and crime.
3. **Art. 37 "persons living together"**: distinction from family members and reference scope.
4. **Art. 38 historical transition**: application before/after commencement.

## Scope and validation

- The model proves the logical consequence of the conditions in Arts. 35–38 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.DomesticViolence.LiabilityAndSupplementary`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- All 5 models provide dual iff characterisations (`.established` and `.negated`); the date model additionally characterises invalid dates as undetermined.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/DomesticViolence/LiabilityAndSupplementary.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
