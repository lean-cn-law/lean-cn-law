# Athlete training, education and obligations: Sports Law Art. 42

[中文](../../../topics/administrative/sports-athlete-training-education.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/AthleteTrainingAndEducation.lean) · [Mapping](../../mapping/administrative/sports-athlete-training-education.md)

Article 42 of the Sports Law provides: 国家加强对运动员的培养和管理，对运动员进行爱国主义、集体主义和社会主义教育，以及道德、纪律和法治教育。运动员应当积极参加训练和竞赛，团结协作，勇于奉献，顽强拼搏，不断提高竞技水平。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of training/education content and athletes' obligations.

## Boundaries proved by the model

- **Article 42**: strengthen athlete training and management ∧ conduct ideological, moral, disciplinary and rule-of-law education ∧ actively participate in training and competition ∧ unite and cooperate ∧ dare to contribute ∧ strive tenaciously ∧ continuously improve competitive level.

## Examples and boundaries

- Seven-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Patriotism, collectivism and socialism education”**: content and assessment.
2. **“Dare to contribute, strive tenaciously”**: binding effect of athletes' obligations.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 42 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.AthleteTrainingAndEducation` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteTrainingAndEducation.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
