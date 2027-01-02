# Respectful use and prohibition of distortion or derogation: Intangible Cultural Heritage Law Art. 5

[中文](../../../topics/administrative/intangible-heritage-respectful-use.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IntangibleHeritage/RespectfulUseAndProhibition.lean) · [Mapping shard](../../mapping/administrative/intangible-heritage-respectful-use.md)

Article 5 of the Intangible Cultural Heritage Law provides that use of intangible cultural heritage shall respect its form and connotation, and prohibits use by distortion, derogation or similar means.

## Source and scope

- PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on use, respect for form and connotation, and distortion or derogation.

## Boundary checked by the model

- **Art. 5(1)**: uses intangible cultural heritage ∧ respects its form and connotation.
- **Art. 5(2)**: no use by distortion or derogation.

## Examples and boundaries

- Paragraph 1 holds when both requirements hold; paragraph 2 is negated when either distortion or derogation holds.

## Questions for legal review

1. **"Form and connotation"**: test for the duty of respect.
2. **"Distortion, derogation or similar means"**: scope of the residual "or similar".

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 5 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.RespectfulUseAndProhibition`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/RespectfulUseAndProhibition.lean --check-downstream`: 12 candidates (12 valid, 0 invalid), 12/12 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
