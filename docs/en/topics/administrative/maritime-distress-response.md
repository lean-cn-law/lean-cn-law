# Distress response and ship abandonment duties: Maritime Traffic Safety Law Art. 74

[中文](../../../topics/administrative/maritime-distress-response.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/MaritimeTraffic/DistressResponseDuties.lean) · [Mapping](../../mapping/administrative/maritime-distress-response.md)

Article 74 of the Maritime Traffic Safety Law provides: 遇险的船舶、海上设施及其所有人、经营人或者管理人应当采取有效措施防止、减少生命财产损失和海洋环境污染。船舶遇险时，乘客应当服从船长指挥，配合采取相关应急措施。乘客有权获知必要的险情信息。船长决定弃船时，应当组织乘客、船员依次离船，并尽力抢救法定航行资料。船长应当最后离船。

## Sources and scope

- The Maritime Traffic Safety Law of the PRC (`cn_04_005`, revised 2021-04-29, effective 2021-09-01).
- Distinct from the existing `MaritimeTraffic` modules; no duplication.
- Not covered: specific assessment of distress, duty-bearers, effective measures, passenger cooperation and right to know, abandonment organization and captain leaving last.

## Boundaries proved by the model

- **Article 74(1)**: distress ∧ owner, operator or manager ∧ takes effective measures to prevent or reduce life/property loss and marine environmental pollution.
- **Article 74(2)**: vessel in distress ∧ passengers obey the captain and cooperate with emergency measures ∧ passengers have the right to know necessary distress information.
- **Article 74(3)**: captain decides to abandon ship ∧ organizes passengers and crew to leave in order ∧ rescues statutory navigation documents with best efforts ∧ captain leaves last.

## Examples and boundaries

- Three paragraphs are modelled separately, each a conjunction.

## Questions for legal review

1. **“Effective measures”**: standards of appropriateness.
2. **“Statutory navigation documents”**: scope of documents.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 74 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.MaritimeTraffic.DistressResponseDuties` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/MaritimeTraffic/DistressResponseDuties.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
