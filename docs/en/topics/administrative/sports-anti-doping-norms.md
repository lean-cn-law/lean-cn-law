# State Council sports administrative department formulates anti-doping norms: Sports Law Art. 55

[中文](../../../topics/administrative/sports-anti-doping-norms.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/AntiDopingNorms.lean) · [Mapping](../../mapping/administrative/sports-anti-doping-norms.md)

Article 55 of the Sports Law provides: 国务院体育行政部门负责制定反兴奋剂规范。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of the content of anti-doping norms.

## Boundaries proved by the model

- **Article 55**: State Council sports administrative department ∧ responsible for formulating anti-doping norms.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Anti-doping norms”**: names and level of effect.
2. **“Responsible for formulating”**: relationship with departmental rules.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 55 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingNorms` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingNorms.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
