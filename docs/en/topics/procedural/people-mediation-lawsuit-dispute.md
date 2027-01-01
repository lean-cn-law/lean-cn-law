# Right to sue on disputes over performance or content of mediation agreements: People's Mediation Law Art. 32

[中文](../../../topics/procedural/people-mediation-lawsuit-dispute.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/LawsuitOnAgreementDispute.lean) · [Mapping shard](../../mapping/procedural/people-mediation-lawsuit-dispute.md)

Article 32 of the People's Mediation Law provides that where a dispute arises over performance or content after a mediation agreement is reached, either party may bring a lawsuit before the people's court.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- Does not duplicate existing `PeopleMediation` modules; uses the centralized `mediationFamily`.
- Not included: specific findings on disputes and right to sue.

## Boundary checked by the model

- **Art. 32**: no dispute over performance/content ∨ party may sue in people's court.

## Examples and boundaries

- Holds where no dispute or dispute with right to sue; negated where dispute without right; undetermined where dispute undetermined and no right.

## Questions for legal review

1. **"Dispute arises"**: determination and scope.
2. **"Either party"**: standing.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 32 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.LawsuitOnAgreementDispute`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/LawsuitOnAgreementDispute.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
