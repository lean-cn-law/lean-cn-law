# Athlete registration and transfer: Sports Law Art. 45

[中文](../../../topics/administrative/sports-athlete-registration-transfer.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/AthleteRegistrationAndTransfer.lean) · [Mapping](../../mapping/administrative/sports-athlete-registration-transfer.md)

Article 45 of the Sports Law provides: 国家依法保障运动员选择注册与交流的权利。运动员可以参加单项体育协会的注册，并按照有关规定进行交流。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of the right to choose registration/transfer and registration/transfer rules.

## Boundaries proved by the model

- **Article 45**: State guarantees athletes' right to choose registration and transfer ∧ athletes may register with individual sports associations and transfer per relevant provisions.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Right to choose registration and transfer”**: limits on the right and boundary of association autonomy.
2. **“Transfer in accordance with relevant provisions”**: level and scope of provisions.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 45 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.AthleteRegistrationAndTransfer` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteRegistrationAndTransfer.lean --check-downstream` generated 8 candidates (8 valid, 0 invalid), killed 8/8 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
