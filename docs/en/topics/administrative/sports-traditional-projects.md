# Traditional sports projects and minority traditional sports games: Sports Law Art. 8

[中文](../../../topics/administrative/sports-traditional-projects.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/TraditionalSports.lean) · [Mapping](../../mapping/administrative/sports-traditional-projects.md)

Article 8 of the Sports Law provides: 国家鼓励、支持优秀民族、民间、民俗传统体育项目的发掘、整理、保护、推广和创新，定期举办少数民族传统体育运动会。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: scope of traditional sports projects, the five activities, and the frequency of “regularly”.

## Boundaries proved by the model

- **Article 8**: State encourages/supports discovery, organization, protection, promotion and innovation of traditional sports projects ∧ regularly holds minority traditional sports games.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Fine”**: evaluation standard.
2. **“Regularly holds”**: cycle of holding.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 8 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.TraditionalSports` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.TraditionalSports.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
