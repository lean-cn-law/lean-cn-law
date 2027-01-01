# Formulation of implementing regulations and measures: Assembly Law Art. 35

[中文](../../../topics/constitutional/assembly-implementing-rules.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Assembly/ImplementingRules.lean) · [Mapping shard](../../mapping/constitutional/assembly-implementing-rules.md)

Article 35 of the Law on Assemblies, Processions and Demonstrations provides that the State Council public security department may formulate implementing regulations for State Council approval, and provincial people's congress standing committees may formulate implementing measures.

## Source and scope

- PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on formulation, approval and provincial measures; "may formulate" is discretionary.

## Boundary checked by the model

- **Art. 35(1)**: State Council public security department formulates implementing regulations ∧ submits to State Council for approval and implementation.
- **Art. 35(2)**: provincial people's congress standing committee formulates implementing measures.

## Examples and boundaries

- Paragraph 1 is a two-requirement conjunction; paragraph 2 has a single requirement; holds when all hold, negated when any is negated.

## Questions for legal review

1. **"State Council public security department"**: current departmental name.
2. **"Submit to State Council for approval and implementation"**: procedure and publication.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 35 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.Assembly.ImplementingRules`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/ImplementingRules.lean --check-downstream`: 8 candidates (8 valid, 0 invalid), 8/8 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
