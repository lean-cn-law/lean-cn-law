# Safeguards by people's governments for the exercise of rights: Assembly Law Art. 3

[中文](../../../topics/constitutional/assembly-rights-safeguards.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Assembly/RightsSafeguards.lean) · [Mapping shard](../../mapping/constitutional/assembly-rights-safeguards.md)

Article 3 of the Law on Assemblies, Processions and Demonstrations provides that people's governments at all levels shall safeguard citizens' exercise of the rights of assembly, procession and demonstration in accordance with this Law.

## Source and scope

- PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27).
- Does not duplicate existing `Assembly` modules.
- Not included: specific performance and findings on exercise of rights and government safeguards.

## Boundary checked by the model

- **Art. 3**: citizens exercise assembly, procession and demonstration rights ∧ governments at all levels safeguard per this Law.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Safeguard in accordance with this Law"**: measures and responsibility.
2. **"People's governments at all levels"**: levels and departmental duties.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 3 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.Assembly.RightsSafeguards`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/RightsSafeguards.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
