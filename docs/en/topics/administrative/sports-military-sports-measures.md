# Specific measures for military sports activities: Sports Law Art. 121

[中文](../../../topics/administrative/sports-military-sports-measures.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/MilitarySportsMeasures.lean) · [Mapping](../../mapping/administrative/sports-military-sports-measures.md)

Article 121 of the Sports Law provides: 中国人民解放军和中国人民武装警察部队开展体育活动的具体办法，由中央军事委员会依照本法制定。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of military sports activities and formulation of specific measures.

## Boundaries proved by the model

- **Article 121**: PLA and PAP carry out sports activities ∧ specific measures formulated by the Central Military Commission in accordance with this Law.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Specific measures”**: content and formulation procedure.
2. **“In accordance with this Law”**: coordination with other provisions of this Law.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 121 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.MilitarySportsMeasures` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.MilitarySportsMeasures.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
