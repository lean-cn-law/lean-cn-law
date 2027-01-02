# Grounds for refusing permission: Assembly Law Art. 12

[中文](../../../topics/constitutional/assembly-non-permission-grounds.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Assembly/NonPermissionGrounds.lean) · [Mapping shard](../../mapping/constitutional/assembly-non-permission-grounds.md)

Article 12 of the Law on Assemblies, Processions and Demonstrations lists four grounds for refusing permission: opposing the fundamental principles of the Constitution, endangering national unity, sovereignty and territorial integrity, inciting ethnic separation, and sufficient basis to find direct danger to public security or serious disruption of social order.

## Source and scope

- PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27).
- Does not duplicate existing `Assembly` modules.
- Not included: specific findings on the application and whether the four grounds apply.

## Boundary checked by the model

- **Art. 12**: application ∧ one of the four grounds → permission refused.

## Examples and boundaries

- Where an application is made: at least one of the four grounds established → established; all four grounds negated → negated; none of the four grounds established and some ground undetermined → undetermined; no application → negated.

## Questions for legal review

1. **Item (4) "sufficient basis to find"**: deciding body and standard of proof.
2. **Items (1)–(3)**: concrete elements.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 12 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.Assembly.NonPermissionGrounds`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/NonPermissionGrounds.lean --check-downstream`: 18 candidates (18 valid, 0 invalid), 18/18 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
