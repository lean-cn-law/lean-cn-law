# Sports science social organizations: Sports Law Art. 64

[中文](../../../topics/administrative/sports-science-societies.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsScienceSocieties.lean) · [Mapping](../../mapping/administrative/sports-science-societies.md)

Article 64 of the Sports Law provides: 体育科学社会团体是体育科学技术工作者的学术性体育社会组织，应当在发展体育科技事业中发挥作用。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of academic social organization nature and role.

## Boundaries proved by the model

- **Article 64**: academic sports social organization ∧ play a role in developing the sports science and technology cause.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Academic sports social organizations”**: registration and legal status.
2. **“Play a role”**: scope of duties.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 64 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsScienceSocieties` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsScienceSocieties.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
