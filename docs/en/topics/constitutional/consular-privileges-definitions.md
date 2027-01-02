# Definitions: Consular Privileges Regulations Art. 28

[中文](../../../topics/constitutional/consular-privileges-definitions.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/Definitions.lean) · [Mapping shard](../../mapping/constitutional/consular-privileges-definitions.md)

Article 28 of the Regulations defines nine terms: consular post, consular district, head of consular post, consular officer, consular administrative and technical staff, consular service staff, members of consular posts, private service staff, and consular premises.

## Source and scope

- PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30).
- Does not duplicate existing `ConsularPrivileges` modules.
- Not included: specific findings on categories of posts, consular districts, personnel scope and composition of premises.

## Boundary checked by the model

- **Art. 28**: all nine definitions match this Article.

## Examples and boundaries

- Holds when all nine hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Head of consular post" and "consular officer"**: extension of the two concepts.
2. **"Buildings used exclusively by the consular post"**: delimitation of premises.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 28 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.Definitions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/Definitions.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
