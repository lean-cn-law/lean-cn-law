# Sports science and technology: Sports Law Art. 12

[中文](../../../topics/administrative/sports-science-technology.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/ScienceTechnology.lean) · [Mapping](../../mapping/administrative/sports-science-technology.md)

Article 12 of the Sports Law provides: 国家支持体育科学研究和技术创新，培养体育科技人才，推广应用体育科学技术成果，提高体育科学技术水平。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of measures and the science and technology level.

## Boundaries proved by the model

- **Article 12**: support sports scientific research and technological innovation ∧ cultivate talents ∧ promote application of achievements ∧ raise the level of sports science and technology.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Sports science and technology achievements”**: identification and promotion methods.
2. **“Raising the level of sports science and technology”**: standards of measurement.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 12 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.ScienceTechnology` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ScienceTechnology.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
