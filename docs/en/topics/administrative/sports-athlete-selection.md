# Selection and formation of athletes and teams: Sports Law Art. 49

[中文](../../../topics/administrative/sports-athlete-selection.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/AthleteSelection.lean) · [Mapping](../../mapping/administrative/sports-athlete-selection.md)

Article 49 of the Sports Law provides: 代表国家和地方参加国际、国内重大体育赛事的运动员和运动队，应当按照公开、公平、择优的原则选拔和组建。运动员选拔和运动队组建办法由国务院体育行政部门规定。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of selection principles and measures.

## Boundaries proved by the model

- **Article 49**: select and form athletes and teams by openness, fairness and merit principles ∧ State Council sports department prescribes selection and formation measures.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Openness, fairness and merit-based selection”**: conflict and priority among the three principles.
- **“Major sports events”**: scope of identification.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 49 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.AthleteSelection` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteSelection.lean --check-downstream` generated 8 candidates (8 valid, 0 invalid), killed 8/8 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
