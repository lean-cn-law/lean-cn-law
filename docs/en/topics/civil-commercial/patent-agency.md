# Patent agency entrustment and confidentiality: Patent Law Art. 18

[中文](../../../topics/civil-commercial/patent-agency.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentAgency.lean) · [Mapping shard](../../mapping/civil-commercial/patent-agency.md)

Article 18 has three paragraphs covering mandatory entrustment by foreign entities, optional entrustment by Chinese entities, and patent agency duties.

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).
- Does not duplicate existing `Patent*` modules.
- Not included: specific findings on subject qualifications, legal establishment, entrustment, confidentiality duties and management measures.

## Boundary checked by the model

- **Art. 18 para. 1**: foreign entity without residence applying or handling other patent matters in China must entrust a legally established patent agency.
- **Art. 18 para. 2**: Chinese entity or individual applying or handling other patent matters domestically may entrust a legally established patent agency.
- **Art. 18 para. 3**: comply with laws and regulations ∧ handle pursuant to entrustment ∧ confidentiality before publication/announcement ∧ State Council management measures.

## Examples and boundaries

- Paras. 1–2: not handling is treated as not triggered and holds; handling with compliance holds; handling without compliance is negated; undetermined facts propagate under strong Kleene semantics.
- Para. 3: holds where all four hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Shall entrust" in para. 1**: whether entities with habitual residence in China but registered abroad are included.
2. **"Except where the patent application has been published or announced" in para. 3**: whether confidentiality duties terminate completely after publication/announcement.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 18 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAgency`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentAgency.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
