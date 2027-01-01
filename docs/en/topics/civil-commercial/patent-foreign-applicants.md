# Basis for patent applications by foreign entities without residence in China: Patent Law Art. 17

[中文](../../../topics/civil-commercial/patent-foreign-applicants.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentForeignApplicants.lean) · [Mapping shard](../../mapping/civil-commercial/patent-foreign-applicants.md)

Article 17 provides that where foreigners, foreign enterprises or other foreign organizations without habitual residence or business office in China apply for a patent in China, the application follows an agreement, an international treaty to which both are parties, or reciprocity, and is handled in accordance with this Law.

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).
- Does not duplicate existing `Patent*` modules.
- Not included: specific findings on habitual residence, business office, agreements, treaties and reciprocity.

## Boundary checked by the model

- **Art. 17**: where a foreign entity without habitual residence or business office in China applies for a patent in China, it must be handled according to agreement, treaty or reciprocity ∧ according to this Law.

## Examples and boundaries

- No application is treated as not triggered and holds; application with both consequences holds; application with either consequence failed is negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Habitual residence or business office"**: alignment with Civil Code domicile and foreign-invested enterprise business premises.
2. **"Reciprocity"**: factual or legal reciprocity and the determining authority.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 17 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentForeignApplicants`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentForeignApplicants.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
