# Liability for organizing, coercing, deceiving, abetting or inducing doping and providing doping substances: Sports Law Art. 118

[中文](../../../topics/administrative/sports-doping-inducement-treatment.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/DopingInducementTreatment.lean) · [Mapping](../../mapping/administrative/sports-doping-inducement-treatment.md)

Article 118 of the Sports Law provides: 组织、强迫、欺骗、教唆、引诱运动员在体育运动中使用兴奋剂的，由国务院体育行政部门或者省、自治区、直辖市人民政府体育行政部门没收非法持有的兴奋剂；直接负责的主管人员和其他直接责任人员四年内不得从事体育管理工作和运动员辅助工作；情节严重的，终身不得从事体育管理工作和运动员辅助工作。向运动员提供或者变相提供兴奋剂的，由国务院体育行政部门或者省、自治区、直辖市人民政府体育行政部门没收非法持有的兴奋剂，并处五万元以上五十万元以下的罚款；有违法所得的，没收违法所得；并给予禁止一定年限直至终身从事体育管理工作和运动员辅助工作的处罚。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of conduct, confiscation, duration of bars, illegal gains and serious circumstances.

## Boundaries proved by the model

- **Article 118(1)**: organize/coerce/deceive/abet/induce doping ∧ confiscate illegal doping ∧ directly responsible personnel barred four years ∧ lifetime bar in serious cases.
- **Article 118(2)**: provide or disguisedly provide doping ∧ confiscate illegal doping ∧ confiscate illegal gains ∧ bar certain years up to lifetime from sports management and athlete support work.
- **Article 118(2) (fine)**: fine of 50,000–500,000 yuan (5,000,000–50,000,000 fen inclusive).

## Examples and boundaries

- Both paragraphs are four-way conjunctions; fine endpoints checked in fen.

## Questions for legal review

1. **“Disguised providing”**: identification standards.
2. **“Barred for a certain period up to life”**: discretion standards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 118 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.DopingInducementTreatment` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.DopingInducementTreatment.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
