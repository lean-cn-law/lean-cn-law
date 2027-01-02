# Professional sports development system and club governance: Sports Law Art. 72

[中文](../../../topics/administrative/sports-professional-sports-system.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/ProfessionalSportsSystem.lean) · [Mapping](../../mapping/administrative/sports-professional-sports-system.md)

Article 72 of the Sports Law provides: 国家完善职业体育发展体系，拓展职业体育发展渠道，支持运动员、教练员职业化发展，提高职业体育的成熟度和规范化水平。职业体育俱乐部应当健全内部治理机制，完善法人治理结构，充分发挥其市场主体作用。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of development system, channels, professionalization, maturity/standardization and club governance.

## Boundaries proved by the model

- **Article 72**: improve development system ∧ expand channels ∧ support professionalization ∧ improve maturity and standardization ∧ clubs improve internal governance ∧ improve corporate governance structure ∧ give full play to market entity role.

## Examples and boundaries

- Seven-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Professionalization”**: identification of athletes' and coaches' professional status.
2. **“Corporate governance structure”**: legal forms and supervision of clubs.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 72 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.ProfessionalSportsSystem` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ProfessionalSportsSystem.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
