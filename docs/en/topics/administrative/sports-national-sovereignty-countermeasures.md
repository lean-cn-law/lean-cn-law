# Countermeasures against harm to national sovereignty and related interests: Sports Law Art. 120

[中文](../../../topics/administrative/sports-national-sovereignty-countermeasures.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/NationalSovereigntyCountermeasures.lean) · [Mapping](../../mapping/administrative/sports-national-sovereignty-countermeasures.md)

Article 120 of the Sports Law provides: 任何国家、地区或者组织在国际体育运动中损害中华人民共和国主权、安全、发展利益和尊严的，中华人民共和国可以根据实际情况采取相应措施。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of harm and choice of measures.

## Boundaries proved by the model

- **Article 120**: any country, region or organization harms PRC sovereignty, security, development interests or dignity in international sports ∧ PRC takes corresponding measures in light of actual circumstances.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“In light of actual circumstances”**: standards for discretionary measures.
2. **“Harm”**: determining body and procedure.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 120 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.NationalSovereigntyCountermeasures` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.NationalSovereigntyCountermeasures.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
