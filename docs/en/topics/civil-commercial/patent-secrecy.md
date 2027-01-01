# Secret applications involving national security or major interests: Patent Law Art. 4

[中文](../../../topics/civil-commercial/patent-secrecy.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentSecrecy.lean) · [Mapping shard](../../mapping/civil-commercial/patent-secrecy.md)

Article 4 provides that where an invention-creation for which a patent is applied relates to national security or major interests and requires secrecy, it is handled according to relevant State provisions.

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).
- Does not duplicate existing `Patent*` modules.
- Not included: specific findings on national security, major interests, secrecy needs and "relevant State provisions".

## Boundary checked by the model

- **Art. 4**: where the invention-creation relates to national security or major interests and requires secrecy, it must be handled according to relevant State provisions.

## Examples and boundaries

- An unestablished scenario is treated as not triggered and holds; an established scenario with compliant handling holds; an established scenario without compliant handling is negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"National security or major interests"**: alignment with the Law on Guarding State Secrets and defence patent regulations.
2. **"Relevant State provisions"**: whether secrecy examination, secret patent procedures and declassification are included.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 4 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentSecrecy`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentSecrecy.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
