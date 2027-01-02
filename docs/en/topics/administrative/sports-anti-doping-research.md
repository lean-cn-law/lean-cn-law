# Anti-doping science and technology research and promotion: Sports Law Art. 59

[中文](../../../topics/administrative/sports-anti-doping-research.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/AntiDopingResearch.lean) · [Mapping](../../mapping/administrative/sports-anti-doping-research.md)

Article 59 of the Sports Law provides: 国家鼓励开展反兴奋剂科学技术研究，推广先进的反兴奋剂技术、设备和方法。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of scientific research and promotion of advanced technologies, equipment and methods.

## Boundaries proved by the model

- **Article 59**: State encourages anti-doping science and technology research ∧ promotes advanced anti-doping technologies, equipment and methods.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Advanced”**: judgment of advanced technology, equipment and methods.
2. **“Promotion”**: promoting subjects and methods.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 59 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingResearch` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingResearch.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
