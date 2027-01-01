# Service standards and confidentiality duties of the patent administration department: Patent Law Art. 21

[中文](../../../topics/civil-commercial/patent-administration-standards.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentAdministrationStandards.lean) · [Mapping shard](../../mapping/civil-commercial/patent-administration-standards.md)

Article 21 has three paragraphs covering handling standards, patent information public services, and confidentiality duties before publication or announcement.

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).
- Does not duplicate existing `Patent*` modules.
- Not included: findings on performance of duties and specific subjects and content of confidentiality.

## Boundary checked by the model

- **Art. 21 para. 1**: objective ∧ fair ∧ accurate ∧ timely ∧ lawful handling of patent applications and requests.
- **Art. 21 para. 2**: public service system construction ∧ complete accurate timely publication of patent information ∧ basic data provision ∧ regular gazette publication ∧ promotion of dissemination and utilization.
- **Art. 21 para. 3**: before publication or announcement, staff and relevant persons have confidentiality duties regarding the content.

## Examples and boundaries

- Paragraphs 1 and 2 hold where all five hold; negated where any is negated; undetermined where any is undetermined.
- Para. 3: after publication/announcement treated as not triggered and holds; before publication with confidentiality duty holds; before publication without duty is negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Objective, fair, accurate and timely"**: whether all four are independently reviewable and their criteria.
2. **"Staff and relevant persons"**: whether external experts and examination support personnel are included.
3. **"Before publication or announcement"**: the boundary between publication and announcement and period calculation.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 21 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministrationStandards`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentAdministrationStandards.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
