# Discipline and criminal liability for official misconduct: Heroes and Martyrs Protection Law Art. 29

[中文](../../../topics/constitutional/heroes-martyrs-official-misconduct-discipline.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/OfficialMisconductAndDiscipline.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-official-misconduct-discipline.md)

Article 29 of the Law provides for discipline and criminal liability for three types of official misconduct.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on the three misconducts, discipline and crime elements.

## Boundary checked by the model

- **Three misconducts**: abuse of power, dereliction of duty, self-dealing — any one.
- **Discipline**: no misconduct ∨ disciplinary action per law.
- **Criminal liability**: no crime ∨ criminal liability pursued per law.

## Examples and boundaries

- Holds if any misconduct holds; negated if all negated.
- Conditional discipline and criminal liability models follow three-valued semantics.

## Questions for legal review

1. **"Directly responsible supervisors and other directly responsible personnel"**: scope.
2. **"Disciplinary action according to law"**: types of discipline.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 29 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.OfficialMisconductAndDiscipline`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/OfficialMisconductAndDiscipline.lean --check-downstream`: 22 candidates (22 valid, 0 invalid), 22/22 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
