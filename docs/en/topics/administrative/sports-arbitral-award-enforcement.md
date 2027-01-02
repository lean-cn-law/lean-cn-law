# Performance of sports arbitration awards and application for enforcement: Sports Law Art. 99

[中文](../../../topics/administrative/sports-arbitral-award-enforcement.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/ArbitralAwardEnforcement.lean) · [Mapping](../../mapping/administrative/sports-arbitral-award-enforcement.md)

Article 99 of the Sports Law provides: 当事人应当履行体育仲裁裁决。一方当事人不履行的，另一方当事人可以依照《中华人民共和国民事诉讼法》的有关规定向人民法院申请执行。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of the duty to perform awards and the right to apply for enforcement.

## Boundaries proved by the model

- **Article 99**: parties shall perform sports arbitration awards ∧ if one party fails to perform, the other party may apply to the people's court for enforcement per the Civil Procedure Law.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Apply for enforcement per the Civil Procedure Law”**: enforcement procedure and review standards.
2. **“Fails to perform”**: refusal to perform and delayed performance.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 99 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.ArbitralAwardEnforcement` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ArbitralAwardEnforcement.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
