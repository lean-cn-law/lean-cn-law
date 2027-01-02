# Arbitral tribunal system: Sports Law Art. 94

[中文](../../../topics/administrative/sports-arbitration-tribunal.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/ArbitrationTribunal.lean) · [Mapping](../../mapping/administrative/sports-arbitration-tribunal.md)

Article 94 of the Sports Law provides: 体育仲裁委员会裁决体育纠纷实行仲裁庭制。仲裁庭组成人数应当是单数，具体组成办法由体育仲裁规则规定。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of the tribunal system, odd number and composition methods.

## Boundaries proved by the model

- **Article 94**: adjudicate through arbitral tribunal system ∧ composition number is odd ∧ specific composition method prescribed by sports arbitration rules.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Odd number”**: rigid requirement on composition and applicability to sole-arbitrator tribunals.
2. **“Specific composition method”**: scope of rule-making delegation.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 94 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.ArbitrationTribunal` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ArbitrationTribunal.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
