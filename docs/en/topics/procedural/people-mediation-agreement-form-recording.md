# Written mediation agreement, oral agreement and recording of content: People's Mediation Law Art. 28

[中文](../../../topics/procedural/people-mediation-agreement-form-recording.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/AgreementFormAndRecording.lean) · [Mapping shard](../../mapping/procedural/people-mediation-agreement-form-recording.md)

Article 28 of the People's Mediation Law provides that upon reaching an agreement, a written mediation agreement may be made; if parties deem it unnecessary, an oral agreement may be adopted; and the mediator shall record the content.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- Does not duplicate existing `PeopleMediation` modules; uses the centralized `mediationFamily`.
- Not included: specific findings on reaching agreement, necessity of writing and recording content.

## Boundary checked by the model

- **First sentence**: upon reaching agreement, may make a written mediation agreement.
- **Second sentence first part**: where parties deem written agreement unnecessary, may adopt oral form.
- **Second sentence second part**: mediator records agreement content.

## Examples and boundaries

- Each model has a single requirement: established / negated / undetermined.

## Questions for legal review

1. **"May make"**: choice between written and oral agreements.
2. **"Record content"**: form and effect of recording.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 28 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.AgreementFormAndRecording`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/AgreementFormAndRecording.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
