# Principle of reciprocity: Consular Privileges Regulations Art. 26

[中文](../../../topics/constitutional/consular-privileges-reciprocity.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/Reciprocity.lean) · [Mapping shard](../../mapping/constitutional/consular-privileges-reciprocity.md)

Article 26 of the Regulations provides that where a foreign State grants consular privileges and immunities different from those China grants to its counterparts, the Chinese Government may, on the principle of reciprocity, grant corresponding consular privileges and immunities.

## Source and scope

- PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30).
- Does not duplicate existing `ConsularPrivileges` modules.
- Not included: specific findings on comparison of privileges, reciprocity and corresponding grant; "may grant" is discretionary.

## Boundary checked by the model

- **Art. 26**: foreign State grants different privileges ∧ Chinese Government grants corresponding privileges on reciprocity.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Different from"**: standard of comparison.
2. **"Corresponding consular privileges and immunities"**: scope and procedure of grant.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 26 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.Reciprocity`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/Reciprocity.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
