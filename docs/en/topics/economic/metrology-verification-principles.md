# Principles for metrology verification: Metrology Law Art. 11

[中文](../../../topics/economic/metrology-verification-principles.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Metrology/VerificationPrinciples.lean) · [Mapping](../../mapping/economic/metrology-verification-principles.md)

Article 11 of the Metrology Law provides: 计量检定工作应当按照经济合理的原则，就地就近进行。

## Sources and scope

- The Metrology Law of the PRC (`cn_05_005`, fifth amendment effective 2018-10-26).
- Distinct from the existing `Metrology` modules; no duplication.
- Not covered: specific assessment of verification work, economic rationality and on-site/nearby conduct.

## Boundaries proved by the model

- **Article 11**: metrology verification work ∧ in accordance with the principle of economic rationality ∧ conducted on site and nearby.

## Examples and boundaries

- Three-way conjunction: all necessary conditions established → established; any element explicitly negated → negated; with no element negated, an undetermined element → undetermined.

## Questions for legal review

1. **“Economic rationality”**: standards for fees and scheduling.
2. **“On site and nearby”**: exceptions for cross-region verification.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 11 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Economic.Metrology.VerificationPrinciples` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.VerificationPrinciples.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
