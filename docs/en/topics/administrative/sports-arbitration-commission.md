# Establishment, composition and arbitrator panel of the Sports Arbitration Commission: Sports Law Art. 93

[中文](../../../topics/administrative/sports-arbitration-commission.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/ArbitrationCommission.lean) · [Mapping](../../mapping/administrative/sports-arbitration-commission.md)

Article 93 of the Sports Law provides: 国务院体育行政部门依照本法组织设立体育仲裁委员会，制定体育仲裁规则。体育仲裁委员会由体育行政部门代表、体育社会组织代表、运动员代表、教练员代表、裁判员代表以及体育、法律专家组成，其组成人数应当是单数。体育仲裁委员会应当设仲裁员名册。仲裁员具体条件由体育仲裁规则规定。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of establishment, rule-making, composition, odd number, panel and arbitrator qualifications.

## Boundaries proved by the model

- **Article 93**: State Council sports department organizes establishment ∧ formulates rules ∧ commission composed of designated representatives and experts ∧ composition number is odd ∧ maintains arbitrator panel ∧ arbitrator qualifications prescribed by rules.

## Examples and boundaries

- Six-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Composition number shall be odd”**: rigid requirement on composition and size of the commission.
2. **“Specific qualifications of arbitrators”**: scope of rule-making delegation.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 93 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.ArbitrationCommission` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ArbitrationCommission.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
