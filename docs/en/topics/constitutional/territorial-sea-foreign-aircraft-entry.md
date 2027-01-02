# Entry of foreign aircraft into airspace above territorial sea: Territorial Sea and Contiguous Zone Law Art. 12

[中文](../../../topics/constitutional/territorial-sea-foreign-aircraft-entry.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/TerritorialSea/ForeignAircraftEntry.lean) · [Mapping](../../mapping/constitutional/territorial-sea-foreign-aircraft-entry.md)

Article 12 of the Territorial Sea and Contiguous Zone Law provides: 外国航空器只有根据该国政府与中华人民共和国政府签订的协定、协议，或者经中华人民共和国政府或者其授权的机关批准或者接受，方可进入中华人民共和国领海上空。

## Sources and scope

- The Territorial Sea and Contiguous Zone Law of the PRC (`cn_02_022`, adopted and effective 1992-02-25).
- Distinct from the existing `TerritorialSea` modules; no duplication.
- Not covered: specific assessment of agreements, approval and entry.

## Boundaries proved by the model

- **Article 12**: foreign aircraft enters PRC territorial sea airspace ∧ (intergovernmental agreement ∨ approval/acceptance by PRC Government or authorized organ).

## Examples and boundaries

- Entry fact conjoined with either condition: either condition suffices; both negated → negated.

## Questions for legal review

1. **“Its authorized organs”**: scope of authorization.
2. **“Agreement, protocol”**: form and effect of agreements.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 12 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.TerritorialSea.ForeignAircraftEntry` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.ForeignAircraftEntry.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
