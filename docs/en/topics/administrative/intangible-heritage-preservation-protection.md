# Preservation and protection measures: Intangible Cultural Heritage Law Art. 3

[中文](../../../topics/administrative/intangible-heritage-preservation-protection.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IntangibleHeritage/PreservationAndProtectionMeasures.lean) · [Mapping shard](../../mapping/administrative/intangible-heritage-preservation-protection.md)

Article 3 of the Intangible Cultural Heritage Law provides that the State preserves intangible cultural heritage through identification, recording and archiving measures, and protects heritage reflecting fine traditional culture with historical, literary, artistic or scientific value through transmission and dissemination measures.

## Source and scope

- PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01).
- The clauses are modeled separately and share the complete quotation of Art. 3.
- Not included: specific findings on values, measures and preservation or protection conduct.

## Boundary checked by the model

- **Preservation**: State adopts identification, recording and archiving measures ∧ preserves.
- **Protection**: reflects fine traditional culture ∧ has historical, literary, artistic or scientific value ∧ adopts transmission or dissemination measures.

## Examples and boundaries

- Holds when the preservation two requirements or protection three requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Historical, literary, artistic or scientific value"**: who evaluates and by what criteria.
2. **"Preservation" and "protection"**: measure types and interface.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 3 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.PreservationAndProtectionMeasures`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/PreservationAndProtectionMeasures.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
