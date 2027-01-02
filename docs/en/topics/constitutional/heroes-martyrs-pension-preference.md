# Pension and preferential treatment system and regular visits: Heroes and Martyrs Protection Law Art. 21

[中文](../../../topics/constitutional/heroes-martyrs-pension-preference.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/PensionAndPreferentialTreatment.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-pension-preference.md)

Article 21 of the Law provides for the pension/preferential treatment system, survivors' treatments and regular visits.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on the system, survivors' treatments, improvement and visits.

## Boundary checked by the model

- **Paragraph 1**: implement system ∧ survivors enjoy treatments in education/employment/elderly care/housing/medical care ∧ level adapts and gradually improves.
- **Paragraph 2**: care about living conditions ∧ regular annual visits.

## Examples and boundaries

- Paragraph 1 is a conjunction of three; paragraph 2 conjunction of two; three-valued propagation.

## Questions for legal review

1. **"Gradually improve"**: mechanism and standard.
2. **"Regular annual visits"**: frequency and form.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 21 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.PensionAndPreferentialTreatment`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/PensionAndPreferentialTreatment.lean --check-downstream`: 16 candidates (16 valid, 0 invalid), 16/16 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
