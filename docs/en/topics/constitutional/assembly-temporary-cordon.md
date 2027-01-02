# Temporary cordon and prohibition of crossing without permission: Assembly Law Art. 22

[中文](../../../topics/constitutional/assembly-temporary-cordon.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Assembly/TemporaryCordon.lean) · [Mapping shard](../../mapping/constitutional/assembly-temporary-cordon.md)

Article 22 of the Law on Assemblies, Processions and Demonstrations provides that where an assembly, procession or demonstration is held or passes near designated organs, the competent authority may set a temporary cordon nearby, which may not be crossed without police permission.

## Source and scope

- PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27).
- Does not duplicate existing `Assembly` modules.
- Not included: specific findings on designated organs, cordon setting and crossing without permission; "may set" is discretionary.

## Boundary checked by the model

- **Art. 22**: held or passing at designated organs ∧ competent authority sets cordon ∧ no crossing without permission.

## Examples and boundaries

- Where both holding/passing at designated organs and setting a temporary cordon hold: no unauthorised crossing → established; unauthorised crossing → negated; with no negated element, partially undetermined → undetermined; either of the two common requirements negated → negated.

## Questions for legal review

1. **"Nearby"**: scope of the temporary cordon.
2. **"Without people's police permission"**: form of permission and exceptions.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 22 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.Assembly.TemporaryCordon`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/TemporaryCordon.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
