# People's police maintaining order and safeguarding smooth conduct: Assembly Law Art. 18

[中文](../../../topics/constitutional/assembly-police-maintenance.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Assembly/PoliceMaintenanceAndProtection.lean) · [Mapping shard](../../mapping/constitutional/assembly-police-maintenance.md)

Article 18 of the Law on Assemblies, Processions and Demonstrations provides that for lawfully held assemblies, processions and demonstrations, the competent authority shall dispatch people's police to maintain traffic and social order and safeguard their smooth conduct.

## Source and scope

- PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27).
- Does not duplicate existing `Assembly` modules.
- Not included: specific findings on lawful holding, dispatch of police, order maintenance and safeguarding.

## Boundary checked by the model

- **Art. 18**: lawfully held ∧ competent authority dispatches people's police ∧ maintains traffic and social order ∧ safeguards smooth conduct.

## Examples and boundaries

- Holds when all four requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Dispatch people's police"**: number and deployment.
2. **"Maintain traffic and social order"**: scope and responsibility.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 18 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.Assembly.PoliceMaintenanceAndProtection`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/PoliceMaintenanceAndProtection.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
