# Compliance with rescue instructions and measures when cooperation is refused: Maritime Traffic Safety Law Art. 77

[中文](../../../topics/administrative/maritime-rescue-compliance.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/MaritimeTraffic/RescueInstructionCompliance.lean) · [Mapping](../../mapping/administrative/maritime-rescue-compliance.md)

Article 77 of the Maritime Traffic Safety Law provides: 遇险船舶、海上设施、航空器或者遇险人员应当服从海上搜救中心和现场指挥的指令，及时接受救助。遇险船舶、海上设施、航空器不配合救助的，现场指挥根据险情危急情况，可以采取相应救助措施。

## Sources and scope

- The Maritime Traffic Safety Law of the PRC (`cn_04_005`, revised 2021-04-29, effective 2021-09-01).
- Distinct from the existing `MaritimeTraffic` modules; no duplication.
- Not covered: specific assessment of distressed objects, instruction compliance, timely acceptance of rescue, non-cooperation and on-scene commander measures.

## Boundaries proved by the model

- **Article 77(1)**: distressed object ∧ obeys maritime search and rescue center and on-scene commander instructions ∧ timely accepts rescue.
- **Article 77(2)**: distressed object fails to cooperate with rescue ∧ on-scene commander ∧ critical distress situation ∧ takes corresponding rescue measures.

## Examples and boundaries

- Two paragraphs modelled separately, each a conjunction; “may take” treated as a discretionary action input.

## Questions for legal review

1. **“According to the critical distress situation”**: criteria of urgency.
2. **“Corresponding rescue measures”**: scope and limitations.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 77 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.MaritimeTraffic.RescueInstructionCompliance` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.MaritimeTraffic.RescueInstructionCompliance.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
