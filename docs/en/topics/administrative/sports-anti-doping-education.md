# Anti-doping publicity and education: Sports Law Art. 58

[中文](../../../topics/administrative/sports-anti-doping-education.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/AntiDopingEducation.lean) · [Mapping](../../mapping/administrative/sports-anti-doping-education.md)

Article 58 of the Sports Law provides: 县级以上人民政府体育行政部门组织开展反兴奋剂宣传、教育工作，提高体育活动参与者和公众的反兴奋剂意识。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of publicity/education work and awareness raising.

## Boundaries proved by the model

- **Article 58**: county-level-or-above sports departments organize anti-doping publicity and education ∧ raise anti-doping awareness among sports activity participants and the public.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Organize and carry out”**: forms and coverage of publicity.
2. **“Raise awareness”**: evaluation standards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 58 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingEducation` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingEducation.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
