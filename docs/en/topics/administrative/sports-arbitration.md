# Sports arbitration system: Sports Law Art. 91

[中文](../../../topics/administrative/sports-arbitration.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsArbitration.lean) · [Mapping](../../mapping/administrative/sports-arbitration.md)

Article 91 of the Sports Law provides: 国家建立体育仲裁制度，及时、公正解决体育纠纷，保护当事人的合法权益。体育仲裁依法独立进行，不受行政机关、社会组织和个人的干涉。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of the arbitration system, dispute resolution, rights protection and independence.

## Boundaries proved by the model

- **Article 91**: establish sports arbitration system ∧ resolve sports disputes promptly and fairly ∧ protect parties' lawful rights and interests ∧ arbitration conducted independently per law ∧ free from interference by administrative organs, social organizations and individuals.

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Sports disputes”**: scope of matters accepted.
2. **“Free from interference”**: determination standards and remedies.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 91 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsArbitration` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsArbitration.lean --check-downstream` generated 20 candidates (20 valid, 0 invalid), killed 20/20 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
