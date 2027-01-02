# Legislative purposes: Sports Law Art. 1

[中文](../../../topics/administrative/sports-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/Purpose.lean) · [Mapping](../../mapping/administrative/sports-purpose.md)

Article 1 of the Sports Law provides: 为了促进体育事业，弘扬中华体育精神，培育中华体育文化，发展体育运动，增强人民体质，根据宪法，制定本法。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of the purposes and constitutional basis.

## Boundaries proved by the model

- **Article 1**: promote sports cause ∧ carry forward Chinese sports spirit ∧ cultivate Chinese sports culture ∧ develop sports activities ∧ enhance people's physical fitness ∧ in accordance with the Constitution.

## Examples and boundaries

- Six-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Chinese sports spirit” and “Chinese sports culture”**: meaning.
2. **Relationship among the six purposes**: whether all are independent requirements.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 1 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.Purpose` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
