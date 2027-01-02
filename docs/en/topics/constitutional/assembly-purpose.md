# Legislative purpose and constitutional basis: Assembly Law Art. 1

[中文](../../../topics/constitutional/assembly-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Assembly/Purpose.lean) · [Mapping shard](../../mapping/constitutional/assembly-purpose.md)

Article 1 of the Law on Assemblies, Processions and Demonstrations provides that the Law is enacted to safeguard citizens' lawful exercise of the rights of assembly, procession and demonstration, maintain social stability and public order, and in accordance with the Constitution.

## Source and scope

- PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27).
- Does not duplicate existing `Assembly` modules.
- Not included: specific findings on rights protection, stability and order, and constitutional basis.

## Boundary checked by the model

- **Art. 1**: safeguards lawful exercise of assembly, procession and demonstration rights ∧ maintains social stability and public order ∧ based on the Constitution.

## Examples and boundaries

- Holds when all three requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Social stability and public order"**: balance with rights protection.
2. **"Based on the Constitution"**: correspondence with constitutional provisions.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 1 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.Assembly.Purpose`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/Purpose.lean --check-downstream`: 9 candidates (9 valid, 0 invalid), 9/9 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
