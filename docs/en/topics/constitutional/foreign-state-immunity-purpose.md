# Legislative purpose: Foreign State Immunity Law Art. 1

[中文](../../../topics/constitutional/foreign-state-immunity-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Immunity/Purpose.lean) · [Mapping](../../mapping/constitutional/foreign-state-immunity-purpose.md)

Article 1 of the Foreign State Immunity Law provides: 为了健全外国国家豁免制度，明确中华人民共和国的法院对涉及外国国家及其财产民事案件的管辖，保护当事人合法权益，维护国家主权平等，促进对外友好交往，根据宪法，制定本法。

## Sources and scope

- The Foreign State Immunity Law of the PRC (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01).
- Distinct from the existing `Immunity` modules; no duplication.
- Not covered: specific assessment of the six purposes.

## Boundaries proved by the model

- **Article 1**: improve foreign state immunity system ∧ clarify jurisdiction over civil cases involving foreign states and their property ∧ protect parties' lawful rights and interests ∧ uphold sovereign equality of States ∧ promote friendly foreign exchanges ∧ in accordance with the Constitution.

## Examples and boundaries

- Six-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Sovereign equality of States”**: relationship with immunity exceptions.
2. **“Friendly foreign exchanges”**: diplomatic–judicial interaction.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 1 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.Immunity.Purpose` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.Purpose.lean --check-downstream` generated 21 candidates (21 valid, 0 invalid), killed 21/21 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
