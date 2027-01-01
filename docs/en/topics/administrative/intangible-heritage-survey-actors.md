# Lawful surveys by citizens, legal persons and other organisations: Intangible Cultural Heritage Law Art. 14

[中文](../../../topics/administrative/intangible-heritage-survey-actors.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IntangibleHeritage/SurveyBySocialActors.lean) · [Mapping shard](../../mapping/administrative/intangible-heritage-survey-actors.md)

Article 14 of the Intangible Cultural Heritage Law provides that citizens, legal persons and other organisations may conduct intangible cultural heritage surveys according to law.

## Source and scope

- PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01).
- Does not duplicate existing `IntangibleHeritage` modules.
- Not included: specific findings on survey subjects, conduct and conformity to law; "may conduct according to law" is discretionary.

## Boundary checked by the model

- **Art. 14**: citizens, legal persons and other organisations conduct intangible cultural heritage surveys according to law.

## Examples and boundaries

- Single requirement: established / negated / undetermined.

## Questions for legal review

1. **"According to law"**: report and survey normative requirements.
2. **"Other organisations"**: scope.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 14 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.SurveyBySocialActors`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/SurveyBySocialActors.lean --check-downstream`: 2 candidates (2 valid, 0 invalid), 2/2 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
