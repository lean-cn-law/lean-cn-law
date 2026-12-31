# Misconduct liability and handling of sports-event gambling: Sports Law Art. 112

[中文](../../../topics/administrative/sports-misconduct-and-gambling-liability.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/MisconductAndGamblingLiability.lean) · [Mapping](../../mapping/administrative/sports-misconduct-and-gambling-liability.md)

Article 112 of the Sports Law provides: 运动员、教练员、裁判员违反本法规定，有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为的，由体育组织按照有关规定给予处理；情节严重、社会影响恶劣的，由县级以上人民政府体育行政部门纳入限制、禁止参加竞技体育活动名单；有违法所得的，没收违法所得，并处一万元以上十万元以下的罚款。利用体育赛事从事赌博活动的，由公安机关依法查处。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of misconduct, serious circumstances, illegal gains and public security handling.

## Boundaries proved by the model

- **Article 112(1)**: violates this Law ∧ misconduct violating sports ethics and event rules ∧ handled by sports organization per provisions ∧ serious circumstances and bad social impact entered into restriction/prohibition list.
- **Article 112(1) (illegal gains)**: illegal gains confiscated, plus fine of 10,000–100,000 yuan (1,000,000–10,000,000 fen inclusive).
- **Article 112(2)**: uses sports events for gambling ∧ investigated and handled by public security organs according to law.

## Examples and boundaries

- Main models: four-way conjunction for paragraph 1; two-way conjunction for paragraph 2; fine endpoints checked in fen.

## Questions for legal review

1. **“Serious circumstances, bad social impact”**: criteria.
2. **“List restricting or prohibiting participation in competitive sports activities”**: duration and procedure.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 112 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
