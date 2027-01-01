# Determination of the filing date: Patent Law Art. 28

[中文](../../../topics/civil-commercial/patent-filing-date.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentFilingDate.lean) · [Mapping shard](../../mapping/civil-commercial/patent-filing-date.md)

Article 28 provides that the filing date is the date on which the State Council patent administration department receives the application documents, or the postmark date of dispatch for mailed applications.

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).
- Does not duplicate existing `Patent*` modules.
- Not included: specific findings on receipt date, mailing and postmark dates.

## Boundary checked by the model

- **Art. 28**: date of receipt is the filing date ∧ mailed applications use the postmark date of dispatch.

## Examples and boundaries

- Holds where both rules hold; negated where either is negated; undetermined where either is undetermined.

## Questions for legal review

1. **Illegible or absent postmark**: whether receipt date or other proven date becomes the filing date (under the Implementing Regulations).
2. **Electronic applications**: whether the filing date is the date entered into the electronic system.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 28 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFilingDate`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentFilingDate.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
