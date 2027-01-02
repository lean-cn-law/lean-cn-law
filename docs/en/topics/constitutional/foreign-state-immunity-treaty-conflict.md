# Application of conflicting provisions in international treaties: Foreign State Immunity Law Art. 22

[中文](../../../topics/constitutional/foreign-state-immunity-treaty-conflict.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Immunity/TreatyConflictRules.lean) · [Mapping](../../mapping/constitutional/foreign-state-immunity-treaty-conflict.md)

Article 22 of the Foreign State Immunity Law provides: 中华人民共和国缔结或者参加的国际条约同本法有不同规定的，适用该国际条约的规定，但中华人民共和国声明保留的条款除外。

## Sources and scope

- The Foreign State Immunity Law of the PRC (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01).
- Distinct from the existing `Immunity` modules; no duplication.
- Not covered: specific assessment of differing treaty provisions, application and reservation exceptions.

## Boundaries proved by the model

- **Article 22**: treaty differs from this Law ∧ apply treaty provisions ∧ not within PRC-declared reservation clauses.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Different provisions”**: criteria for conflict.
2. **“Declared reservations”**: scope and effect of reservations.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 22 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.Immunity.TreatyConflictRules` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.TreatyConflictRules.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
