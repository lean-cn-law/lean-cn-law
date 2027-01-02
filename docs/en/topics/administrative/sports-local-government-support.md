# Local government support for national fitness activities: Sports Law Art. 20

[中文](../../../topics/administrative/sports-local-government-support.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/LocalGovernmentSupport.lean) · [Mapping](../../mapping/administrative/sports-local-government-support.md)

Article 20 of the Sports Law provides: 地方各级人民政府和有关部门应当为全民健身活动提供必要的条件，支持、保障全民健身活动的开展。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of necessary conditions and support and safeguard.

## Boundaries proved by the model

- **Article 20**: local people's governments at all levels and relevant departments ∧ provide necessary conditions for fitness activities ∧ support and safeguard the carrying out of fitness activities.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Necessary conditions”**: scope of funding, venues and facilities.
2. **“Relevant departments”**: list of departments and boundary of duties.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 20 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.LocalGovernmentSupport` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.LocalGovernmentSupport.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
