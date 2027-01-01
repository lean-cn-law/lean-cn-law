# Use of sending State flag or emblem by consular posts and heads: Consular Privileges Regulations Art. 3

[中文](../../../topics/constitutional/consular-privileges-flag-emblem.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/FlagAndEmblem.lean) · [Mapping shard](../../mapping/constitutional/consular-privileges-flag-emblem.md)

Article 3 of the Regulations provides that consular posts and their heads have the right to display the sending State's flag or emblem on consular premises, the residence of the head, and the means of transport used by the head in official functions.

## Source and scope

- PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30).
- Does not duplicate existing `ConsularPrivileges` modules.
- Not included: specific findings on premises, residence, vehicle and use rights.

## Boundary checked by the model

- **Art. 3**: consular post and head entitled to use sending-State flag or emblem on premises, residence and official vehicle.

## Examples and boundaries

- Single requirement: established / negated / undetermined.

## Questions for legal review

1. **"Means of transport used in performance of official functions"**: boundary between official and private use.
2. **"Use of sending State flag or emblem"**: manner and restrictions.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 3 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.FlagAndEmblem`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/FlagAndEmblem.lean --check-downstream`: 2 candidates (2 valid, 0 invalid), 2/2 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
