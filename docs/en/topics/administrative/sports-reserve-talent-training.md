# Sports school construction and competitive sports reserve talent training: Sports Law Art. 41

[中文](../../../topics/administrative/sports-reserve-talent-training.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/ReserveTalentTraining.lean) · [Mapping](../../mapping/administrative/sports-reserve-talent-training.md)

Article 41 of the Sports Law provides: 国家加强体育运动学校和体育传统特色学校建设，鼓励、支持开展业余体育训练，培养优秀的竞技体育后备人才。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of school construction, amateur training and reserve talent cultivation.

## Boundaries proved by the model

- **Article 41**: strengthen sports schools and traditional sports characteristic school construction ∧ encourage/support amateur sports training ∧ cultivate outstanding competitive sports reserve talents.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Traditional sports characteristic schools”**: identification standards.
2. **“Outstanding reserve talents for competitive sports”**: identification and training mechanism.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 41 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.ReserveTalentTraining` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ReserveTalentTraining.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
