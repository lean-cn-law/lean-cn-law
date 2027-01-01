# Memorial facilities and legal protection of the People's Heroes Monument: Heroes and Martyrs Protection Law Art. 7

[中文](../../../topics/constitutional/heroes-martyrs-monument-protection.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/PeopleHeroesMonumentProtection.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-monument-protection.md)

Article 7 of the Law provides for memorial facilities, the status of the People's Heroes Monument and its legal protection.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on facilities, symbolic status and scope of protection.

## Boundary checked by the model

- **Paragraph 1**: State establishes/protects memorial facilities ∧ commemorates heroes/martyrs.
- **Paragraph 2**: Monument is symbol of national spirit ∧ permanent memorial facility.
- **Paragraph 3**: Monument and its name, inscription, reliefs, graphics, signs protected by law.

## Examples and boundaries

- Paragraphs 1–2 are conjunctions of two requirements; paragraph 3 single requirement; three-valued propagation.

## Questions for legal review

1. **"Monument and its name, inscription, reliefs, graphics, signs"**: scope of protected objects.
2. **"Permanent memorial facility"**: legal status and managing body.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 7 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.PeopleHeroesMonumentProtection`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/PeopleHeroesMonumentProtection.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
