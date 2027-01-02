# Sports level, coach title and referee technical rank systems: Sports Law Art. 48

[中文](../../../topics/administrative/sports-rank-systems.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsRankSystems.lean) · [Mapping](../../mapping/administrative/sports-rank-systems.md)

Article 48 of the Sports Law provides: 国家实行体育运动水平等级、教练员职称等级和裁判员技术等级制度。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of each rank system.

## Boundaries proved by the model

- **Article 48**: implement sports level rank system ∧ coach title rank system ∧ referee technical rank system.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Sports level ranks”**: classification and granting bodies.
2. **“Coach title” and “referee technical rank”**: linkage with existing title systems.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 48 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsRankSystems` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsRankSystems.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
