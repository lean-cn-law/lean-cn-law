# Effective date: Assembly Law Art. 36

[中文](../../../topics/constitutional/assembly-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Assembly/Commencement.lean) · [Mapping shard](../../mapping/constitutional/assembly-commencement.md)

Article 36 of the Law on Assemblies, Processions and Demonstrations provides that this Law takes effect on the date of promulgation.

## Source and scope

- PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27).
- Does not duplicate existing `Assembly` modules.
- Not included: determining the date of promulgation and the effective date.

## Boundary checked by the model

- **Art. 36**: this Law takes effect on the date of promulgation.

## Examples and boundaries

- Single requirement: established / negated / undetermined.

## Questions for legal review

1. **"Date of promulgation"**: how that date is determined.
2. **"Takes effect"**: when legal effect begins.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 36 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.Assembly.Commencement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/Commencement.lean --check-downstream`: 2 candidates (2 valid, 0 invalid), 2/2 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
