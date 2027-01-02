# Fair competition, sports ethics and prohibition of gambling: Sports Law Art. 51

[中文](../../../topics/administrative/sports-fair-competition-anti-gambling.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/FairCompetitionAndAntiGambling.lean) · [Mapping](../../mapping/administrative/sports-fair-competition-anti-gambling.md)

Article 51 of the Sports Law provides: 体育赛事实行公平竞争的原则。体育赛事活动组织者和运动员、教练员、裁判员应当遵守体育道德和体育赛事规则，不得弄虚作假、营私舞弊。严禁任何组织和个人利用体育赛事从事赌博活动。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of fair competition, sports ethics, fraud and gambling.

## Boundaries proved by the model

- **Article 51**: fair competition principle ∧ abide by sports ethics and event rules ∧ no fraud or favoritism/malpractice ∧ strict prohibition on gambling via sports events.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Favoritism or malpractice”**: relationship with bribery and match-fixing.
2. **“Gambling activities”**: boundary between online betting and event quizzes.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 51 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.FairCompetitionAndAntiGambling` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.FairCompetitionAndAntiGambling.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
