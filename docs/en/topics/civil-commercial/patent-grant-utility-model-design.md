# Preliminary examination grant and effect for utility model and design applications: Patent Law Art. 40

[中文](../../../topics/civil-commercial/patent-grant-utility-model-design.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentGrantUtilityModelDesign.lean) · [Mapping shard](../../mapping/civil-commercial/patent-grant-utility-model-design.md)

Article 40 provides for the grant decision, certificate, registration and announcement, and effect from the announcement date where preliminary examination of a utility model or design application finds no rejection grounds.

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).
- Does not duplicate existing `Patent*` modules.
- Not included: specific findings on preliminary examination results, grant decision, certificate, registration/announcement and effective date.

## Boundary checked by the model

- **Art. 40**: where preliminary examination finds no rejection grounds, the department makes a grant decision ∧ issues the corresponding certificate ∧ registers and announces ∧ the utility model or design right takes effect from the announcement date.

## Examples and boundaries

- Unestablished condition is treated as not triggered and holds; established condition with all four consequences holds; established condition with any failed consequence is negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Preliminary examination"**: scope and alignment with CNIPA Examination Guidelines.
2. **Patent right evaluation report**: distinction from the evaluation report system in Art. 66.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 40 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentGrantUtilityModelDesign`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentGrantUtilityModelDesign.lean --check-downstream`: 18 candidates (18 valid, 0 invalid), 18/18 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
