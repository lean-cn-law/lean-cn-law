# Social forces developing sports, donations and sponsorships: Sports Law Art. 78

[中文](../../../topics/administrative/sports-social-forces-donations.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SocialForcesDonations.lean) · [Mapping](../../mapping/administrative/sports-social-forces-donations.md)

Article 78 of the Sports Law provides: 国家鼓励社会力量发展体育事业，鼓励对体育事业的捐赠和赞助，保障参与主体的合法权益。通过捐赠财产等方式支持体育事业发展的，依法享受税收优惠等政策。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of social forces, donations/sponsorships, rights protection and tax incentives.

## Boundaries proved by the model

- **Article 78**: encourage social forces to develop the sports cause ∧ encourage donations and sponsorships ∧ protect participants' lawful rights ∧ supporters via property donations enjoy tax incentives per law.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Social forces”**: scope of subjects.
2. **“Tax incentives and other policies”**: types of incentives and application procedures.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 78 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SocialForcesDonations` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SocialForcesDonations.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
