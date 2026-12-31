# Definition of foreign state: Foreign State Immunity Law Art. 2

[中文](../../../topics/constitutional/foreign-state-immunity-definition.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Immunity/ForeignStateDefinition.lean) · [Mapping](../../mapping/constitutional/foreign-state-immunity-definition.md)

Article 2 of the Foreign State Immunity Law provides: 本法所称的外国国家包括：（一）外国主权国家；（二）外国主权国家的国家机关或者组成部分；（三）外国主权国家授权行使主权权力且基于该项授权从事活动的组织或者个人。

## Sources and scope

- The Foreign State Immunity Law of the PRC (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01).
- Distinct from the existing `Immunity` modules; no duplication.
- Not covered: specific assessment of the three categories.

## Boundaries proved by the model

- **Article 2**: foreign sovereign state ∨ its state organ or component ∨ organization or individual authorized to exercise sovereign power and acting on that authorization.

## Examples and boundaries

- Disjunctive definition: any one suffices; negated only if all three negated; undetermined if any element undetermined.

## Questions for legal review

1. **“State organ or component”**: distinction from separate entities.
2. **“Authorized to exercise sovereign power”**: criteria for authorization.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 2 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.Immunity.ForeignStateDefinition` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.ForeignStateDefinition.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
