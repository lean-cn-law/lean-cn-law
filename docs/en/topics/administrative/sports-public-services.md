# Basic public sports service system: Sports Law Art. 6

[中文](../../../topics/administrative/sports-public-services.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/PublicSportsServices.lean) · [Mapping](../../mapping/administrative/sports-public-services.md)

Article 6 of the Sports Law provides: 国家扩大公益性和基础性公共体育服务供给，推动基本公共体育服务均等化，逐步健全全民覆盖、普惠共享、城乡一体的基本公共体育服务体系。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of measures and system elements.

## Boundaries proved by the model

- **Article 6**: expand public-interest and basic public sports service supply ∧ promote equalization of basic public sports services ∧ improve a universal, inclusive, urban-rural integrated basic public sports service system.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Basic public sports services”**: scope.
2. **“Equalization”**: standards of measurement.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 6 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.PublicSportsServices` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.PublicSportsServices.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
