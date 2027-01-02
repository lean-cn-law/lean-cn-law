# Single-sport associations safeguarding members' rights: Sports Law Art. 66

[中文](../../../topics/administrative/sports-association-member-rights.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/AssociationMemberRights.lean) · [Mapping](../../mapping/administrative/sports-association-member-rights.md)

Article 66 of the Sports Law provides: 单项体育协会应当依法维护会员的合法权益，积极向有关单位反映会员的意见和建议。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of members' lawful rights and reflection of opinions.

## Boundaries proved by the model

- **Article 66**: single-sport associations safeguard members' lawful rights and interests ∧ actively reflect members' opinions and suggestions to relevant units.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Members' lawful rights and interests”**: types of rights and remedies.
2. **“Relevant units”**: channels and feedback obligations.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 66 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.AssociationMemberRights` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AssociationMemberRights.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
