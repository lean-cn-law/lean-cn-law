# Compensation liability for damaging property or injuring others: Assembly Law Art. 32

[中文](../../../topics/constitutional/assembly-civil-compensation.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Assembly/CivilCompensationOnDamages.lean) · [Mapping shard](../../mapping/constitutional/assembly-civil-compensation.md)

Article 32 of the Law on Assemblies, Processions and Demonstrations provides that where public or private property is damaged or another person's body is injured causing casualties during an assembly, procession or demonstration, compensation shall be borne according to law in addition to any punishment.

## Source and scope

- PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27).
- Does not duplicate existing `Assembly` modules.
- Not included: specific findings on damage or injury and compensation amounts; criminal or administrative punishment is handled under other laws.

## Boundary checked by the model

- **Art. 32**: during assembly ∧ damages public/private property or injures another causing casualties ∧ bears compensation liability per law.

## Examples and boundaries

- Holds when all three requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Damages public or private property"**: scope of loss and causation.
2. **"Injures another causing casualties"**: personal injury compensation standards.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 32 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.Assembly.CivilCompensationOnDamages`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/CivilCompensationOnDamages.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
