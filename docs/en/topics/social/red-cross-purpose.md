# Legislative purpose: Red Cross Law Art. 1

[中文](../../../topics/social/red-cross-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Social/RedCrossSociety/Purpose.lean) · [Mapping shard](../../mapping/social/red-cross-purpose.md)

Article 1 of the Red Cross Law provides that the Law is enacted to protect human life and health, safeguard human dignity, promote the humanitarian spirit, advance peace and progress, and safeguard and regulate the lawful performance of Red Cross duties.

## Source and scope

- PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08).
- Does not duplicate existing `RedCrossSociety` modules.
- Not included: realisation and specific findings on the five purposes.

## Boundary checked by the model

- **Art. 1**: protects life and health ∧ safeguards human dignity ∧ promotes humanitarian spirit ∧ advances peace and progress ∧ safeguards and regulates lawful Red Cross duties.

## Examples and boundaries

- Holds when all five purposes hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Human dignity"**: role in interpretation.
2. **"Safeguard and regulate lawful Red Cross duties"**: relationship with specific provisions.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 1 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.RedCrossSociety.Purpose`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/Purpose.lean --check-downstream`: 17 candidates (17 valid, 0 invalid), 17/17 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
