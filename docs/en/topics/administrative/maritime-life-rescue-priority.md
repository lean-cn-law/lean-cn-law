# Right to life rescue and its priority: Maritime Traffic Safety Law Art. 66

[中文](../../../topics/administrative/maritime-life-rescue-priority.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/MaritimeTraffic/SearchRescueRightsAndDuties.lean) · [Mapping](../../mapping/administrative/maritime-life-rescue-priority.md)

Article 66 of the Maritime Traffic Safety Law provides: 海上遇险人员依法享有获得生命救助的权利。生命救助优先于环境和财产救助。

## Sources and scope

- The Maritime Traffic Safety Law of the PRC (`cn_04_005`, revised 2021-04-29, effective 2021-09-01).
- Distinct from the existing `MaritimeTraffic` modules; no duplication.
- Not covered: specific assessment of the right to life rescue and priority order.

## Boundaries proved by the model

- **Article 66**: persons in distress at sea enjoy the right to life rescue according to law ∧ life rescue takes priority over environmental and property rescue.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Priority over”**: application of priority order when rescue resources conflict.
2. **“Right”**: subjects of rescue claims and remedies.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 66 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.MaritimeTraffic.SearchRescueRightsAndDuties` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.MaritimeTraffic.SearchRescueRightsAndDuties.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
