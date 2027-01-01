# Protection duties of governments, departments and military, and budget: Heroes and Martyrs Protection Law Art. 4

[中文](../../../topics/constitutional/heroes-martyrs-government-protection.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/GovernmentProtectionDuties.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-government-protection.md)

Article 4 of the Law provides for protection duties of governments, county-level and above departments and military departments, and budget inclusion.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on government protection duties, department duties, military regulations and budget.

## Boundary checked by the model

- **Paragraph 1**: strengthen protection ∧ include publicity/promotion in spiritual civilisation.
- **Paragraph 2**: competent and other departments perform duties per law.
- **Paragraph 3**: military departments do protection work per regulations.
- **Paragraph 4**: county-level and above governments include protection funding in budget.

## Examples and boundaries

- Paragraph 1 is a conjunction of two requirements; other paragraphs single requirements; three-valued propagation.

## Questions for legal review

1. **"Department responsible for heroes and martyrs protection"**: specific departments.
2. **"Military departments per State Council and CMC regulations"**: division of civil-military duties.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 4 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.GovernmentProtectionDuties`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/GovernmentProtectionDuties.lean --check-downstream`: 12 candidates (12 valid, 0 invalid), 12/12 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
