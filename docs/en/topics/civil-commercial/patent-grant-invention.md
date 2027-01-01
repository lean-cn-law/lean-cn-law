# Grant decision, registration and announcement, and effect for invention patent applications: Patent Law Art. 39

[中文](../../../topics/civil-commercial/patent-grant-invention.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentGrantInvention.lean) · [Mapping shard](../../mapping/civil-commercial/patent-grant-invention.md)

Article 39 provides for the grant decision, certificate, registration and announcement, and effect from the announcement date where substantive examination of an invention patent application finds no rejection grounds.

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).
- Does not duplicate existing `Patent*` modules.
- Not included: specific findings on substantive examination results, grant decision, certificate, registration/announcement and effective date.

## Boundary checked by the model

- **Art. 39**: where substantive examination finds no rejection grounds, the department makes a grant decision ∧ issues an invention patent certificate ∧ registers and announces ∧ the patent right takes effect from the announcement date.

## Examples and boundaries

- Unestablished condition is treated as not triggered and holds; established condition with all four consequences holds; established condition with any failed consequence is negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Effective from the announcement date"**: whether the announcement date is the decision date or registration date.
2. **"Simultaneous" registration and announcement**: whether timing differences affect effectiveness.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 39 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentGrantInvention`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentGrantInvention.lean --check-downstream`: 18 candidates (18 valid, 0 invalid), 18/18 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
