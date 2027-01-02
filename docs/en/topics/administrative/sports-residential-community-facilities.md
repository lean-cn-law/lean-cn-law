# Supporting sports venues and facilities in residential communities: Sports Law Art. 83

[中文](../../../topics/administrative/sports-residential-community-facilities.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/ResidentialCommunityFacilities.lean) · [Mapping](../../mapping/administrative/sports-residential-community-facilities.md)

Article 83 of the Sports Law provides: 新建、改建、扩建居住社区，应当按照国家有关规定，同步规划、设计、建设用于居民日常健身的配套体育场地设施。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of residential community types, state provisions and synchronous planning/construction requirements.

## Boundaries proved by the model

- **Article 83**: new construction, reconstruction or expansion of residential communities ∧ in accordance with relevant state provisions ∧ synchronously plan, design and construct supporting fitness venues and facilities.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Synchronously plan, design and construct”**: specific requirements of synchronicity.
2. **“Supporting sports venues and facilities”**: supporting construction standards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 83 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.ResidentialCommunityFacilities` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ResidentialCommunityFacilities.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
