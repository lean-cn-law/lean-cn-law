# Status of deeds/spirit, state duties and societal reverence: Heroes and Martyrs Protection Law Art. 3

[中文](../../../topics/constitutional/heroes-martyrs-status-duties.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/LegalStatusAndStateDuties.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-status-duties.md)

Article 3 of the Law provides for the status of deeds/spirit, state duties of protection/publicity and societal respect/learning/defence.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on historical memory, core-values embodiment, state duties and societal reverence.

## Boundary checked by the model

- **Paragraph 1**: common historical memory ∧ important embodiment of core socialist values.
- **Paragraph 2**: protect ∧ commend/commemorate ∧ publicise/educate ∧ safeguard dignity/rights.
- **Paragraph 3**: respect ∧ learn ∧ defend.

## Examples and boundaries

- Each conjunctive model holds when all requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"State protects heroes and martyrs"**: duty bearers and methods.
2. **"Whole society should respect, learn, defend"**: distinction between advocacy and obligation.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 3 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.LegalStatusAndStateDuties`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/LegalStatusAndStateDuties.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
