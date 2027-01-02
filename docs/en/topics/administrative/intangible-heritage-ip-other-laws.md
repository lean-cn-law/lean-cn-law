# Interface with intellectual property and other laws: Intangible Cultural Heritage Law Art. 44

[中文](../../../topics/administrative/intangible-heritage-ip-other-laws.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IntangibleHeritage/IntellectualPropertyAndOtherLaws.lean) · [Mapping shard](../../mapping/administrative/intangible-heritage-ip-other-laws.md)

Article 44 of the Intangible Cultural Heritage Law provides that intellectual property issues in the use of intangible cultural heritage are governed by relevant laws and administrative regulations, and that special provisions of other laws and administrative regulations govern the protection of traditional medicine and traditional arts and crafts.

## Source and scope

- PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on facts and legal concepts.

## Boundary checked by the model

- **Art. 44(1)**: use involves intellectual property ∧ applies relevant laws and administrative regulations.
- **Art. 44(2)**: protection of traditional medicine or craft art ∧ other laws or regulations provide otherwise ∧ follows those provisions.

## Examples and boundaries

- Paragraph 1 holds when both requirements hold; paragraph 2 when all three hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Involves intellectual property"**: overlap between heritage and IP subject matter.
2. **"Other laws or administrative regulations provide otherwise"**: application of special law priority.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 44 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.IntellectualPropertyAndOtherLaws`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/IntellectualPropertyAndOtherLaws.lean --check-downstream`: 16 candidates (16 valid, 0 invalid), 16/16 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
