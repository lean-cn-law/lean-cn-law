# Prohibition of disruption, attack and destruction of lawfully held activities: Assembly Law Art. 19

[中文](../../../topics/constitutional/assembly-protection-disruption.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Assembly/ProtectionFromDisruption.lean) · [Mapping shard](../../mapping/constitutional/assembly-protection-disruption.md)

Article 19 of the Law on Assemblies, Processions and Demonstrations provides that for lawfully held assemblies, processions and demonstrations, no person may disrupt, attack or destroy them by violence, coercion or other illegal means.

## Source and scope

- PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27).
- Does not duplicate existing `Assembly` modules.
- Not included: specific findings on lawful holding, illegal means and disruption.

## Boundary checked by the model

- **Art. 19**: lawfully held ∧ no combination of (violence, coercion or other illegal means ∧ disruption, attack or destruction).

## Examples and boundaries

- Where lawfully held: both illegal means and disruption established → negated; either of them explicitly negated → established; neither negated and at least one undetermined → undetermined; lawfully held negated → negated.

## Questions for legal review

1. **"Other illegal means"**: residual scope.
2. **"Disrupt, attack or destroy"**: forms and responsibility.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 19 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.Assembly.ProtectionFromDisruption`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/ProtectionFromDisruption.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
