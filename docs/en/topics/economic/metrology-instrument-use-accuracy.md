# Use of measuring instruments must not destroy accuracy or harm interests: Metrology Law Art. 16

[中文](../../../topics/economic/metrology-instrument-use-accuracy.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Metrology/InstrumentUseAccuracy.lean) · [Mapping](../../mapping/economic/metrology-instrument-use-accuracy.md)

Article 16 of the Metrology Law provides: 使用计量器具不得破坏其准确度，损害国家和消费者的利益。

## Sources and scope

- The Metrology Law of the PRC (`cn_05_005`, fifth amendment effective 2018-10-26).
- Distinct from the existing `Metrology` modules; no duplication.
- Not covered: specific assessment of use, preservation of accuracy and harm to interests.

## Boundaries proved by the model

- **Article 16**: uses measuring instruments ∧ does not destroy their accuracy ∧ does not harm the interests of the State and consumers.

## Examples and boundaries

- Three-way conjunction: all necessary conditions established → established; any element explicitly negated → negated; with no element negated, an undetermined element → undetermined.

## Questions for legal review

1. **“Destroy accuracy”**: determination of destructive acts.
2. **“Consumer interests”**: scope of consumers and loss calculation.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 16 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Economic.Metrology.InstrumentUseAccuracy` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.InstrumentUseAccuracy.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
