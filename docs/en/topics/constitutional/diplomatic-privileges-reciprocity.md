# Principle of reciprocity: Diplomatic Privileges Regulations Art. 26

[中文](../../../topics/constitutional/diplomatic-privileges-reciprocity.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Reciprocity.lean) · [Mapping shard](../../mapping/constitutional/diplomatic-privileges-reciprocity.md)

Article 26 of the Regulations provides that where a foreign State grants lower privileges and immunities to China's counterparts than China grants to that State's counterparts, the Chinese Government may, on the principle of reciprocity, grant corresponding privileges and immunities.

## Source and scope

- PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05).
- Does not duplicate existing `DiplomaticPrivileges` modules.
- Not included: specific findings on comparison of privileges, reciprocity and corresponding grant; "may grant" is discretionary.

## Boundary checked by the model

- **Art. 26**: foreign State grants lower privileges ∧ Chinese Government grants corresponding privileges on reciprocity.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Lower"**: how levels of privileges and immunities are compared.
2. **"Corresponding diplomatic privileges and immunities"**: scope and procedure of grant.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 26 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Reciprocity`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Reciprocity.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
