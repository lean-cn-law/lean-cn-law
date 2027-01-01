# Legislative purpose: Metrology Law Art. 1

[中文](../../../topics/economic/metrology-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Metrology/MetrologyPurpose.lean) · [Mapping](../../mapping/economic/metrology-purpose.md)

Article 1 of the Metrology Law provides: 为了加强计量监督管理，保障国家计量单位制的统一和量值的准确可靠，有利于生产、贸易和科学技术的发展，适应社会主义现代化建设的需要，维护国家、人民的利益，制定本法。

## Sources and scope

- The Metrology Law of the PRC (`cn_05_005`, fifth amendment effective 2018-10-26).
- Distinct from the existing `Metrology` modules; no duplication.
- Not covered: specific assessment of the five purposes.

## Boundaries proved by the model

- **Article 1**: strengthen metrology supervision and management ∧ safeguard unification of national metrology unit system and accuracy/reliability of measurement values ∧ benefit production, trade and science/technology ∧ meet socialist modernization needs ∧ protect State and people's interests.

## Examples and boundaries

- All five elements must hold for a positive result. Any negated element makes the result negative. The result is undetermined only when none is negated and at least one remains undetermined.
- If the first element is negated, the second is undetermined and the other three hold, the result is negative. Changing the first element to established changes the result to undetermined.

## Questions for legal review

1. **“Accuracy and reliability of values”**: accuracy and traceability standards.
2. **“Benefit”**: use of purposive interpretation in enforcement.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 1 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Economic.Metrology.MetrologyPurpose` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Metrology/MetrologyPurpose.lean --check-downstream` generated 17 candidates (17 valid, 0 invalid), killed 17/17 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
