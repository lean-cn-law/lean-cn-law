# Duties to report maritime distress: Maritime Traffic Safety Law Art. 72

[中文](../../../topics/administrative/maritime-distress-reporting.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/MaritimeTraffic/DistressReportingDuties.lean) · [Mapping](../../mapping/administrative/maritime-distress-reporting.md)

Article 72 of the Maritime Traffic Safety Law provides: 船舶、海上设施、航空器及人员在海上遇险的，应当立即报告海上搜救中心，不得瞒报、谎报海上险情。船舶、海上设施、航空器及人员误发遇险报警信号的，除立即向海上搜救中心报告外，还应当采取必要措施消除影响。其他任何单位、个人发现或者获悉海上险情的，应当立即报告海上搜救中心。

## Sources and scope

- The Maritime Traffic Safety Law of the PRC (`cn_04_005`, revised 2021-04-29, effective 2021-09-01).
- Distinct from the existing `MaritimeTraffic` modules; no duplication.
- Not covered: specific assessment of distress, immediate reporting, concealment/false reporting, mistaken signals and elimination measures.

## Boundaries proved by the model

- **Article 72(1)**: distress at sea ∧ immediate report to center ∧ no concealment or false reporting.
- **Article 72(2)**: mistaken distress alert signal ∧ immediate report ∧ necessary measures to eliminate impact.
- **Article 72(3)**: other unit or individual discovers or learns of distress ∧ immediate report to center.

## Examples and boundaries

- Three paragraphs are modelled separately, each a conjunction.

## Questions for legal review

1. **“Immediately”**: standards for reporting time limits.
2. **“Eliminate impact”**: scope of necessary measures.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 72 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.MaritimeTraffic.DistressReportingDuties` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.MaritimeTraffic.DistressReportingDuties.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
