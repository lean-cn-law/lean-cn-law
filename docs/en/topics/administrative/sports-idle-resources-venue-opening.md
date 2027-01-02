# Use of idle resources for sports venues and opening of institutional sports venues: Sports Law Art. 86

[中文](../../../topics/administrative/sports-idle-resources-venue-opening.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/IdleResourcesAndVenueOpening.lean) · [Mapping](../../mapping/administrative/sports-idle-resources-venue-opening.md)

Article 86 of the Sports Law provides: 国家鼓励充分、合理利用旧厂房、仓库、老旧商业设施等闲置资源建设用于公民日常健身的体育场地设施，鼓励和支持机关、学校、企业事业单位的体育场地设施向公众开放。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of the scope of idle resources and opening of institutional venues.

## Boundaries proved by the model

- **Article 86**: encourage full and rational use of old factories, warehouses, old commercial facilities and other idle resources to build fitness venues ∧ encourage and support state organs, schools, enterprises and public institutions in opening sports venues and facilities to the public.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Idle resources”**: scope and land-use restrictions.
2. **“Opening to the public”**: opening requirements and safety liability.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 86 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.IdleResourcesAndVenueOpening` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.IdleResourcesAndVenueOpening.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
