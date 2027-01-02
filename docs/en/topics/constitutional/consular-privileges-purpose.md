# Purpose: Consular Privileges Regulations Art. 1

[中文](../../../topics/constitutional/consular-privileges-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/Purpose.lean) · [Mapping shard](../../mapping/constitutional/consular-privileges-purpose.md)

Article 1 of the Regulations states the purpose of determining the consular privileges and immunities of foreign consular posts and members in China and facilitating the effective performance of their functions on behalf of their States in their consular districts.

## Source and scope

- PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30).
- Does not duplicate existing `ConsularPrivileges` modules.
- Not included: specific findings on determination of privileges and effective performance.

## Boundary checked by the model

- **Art. 1**: determine consular privileges and immunities of foreign consular posts and members ∧ facilitate effective performance of functions in consular district.

## Examples and boundaries

- Holds when both purposes hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Members of consular posts"**: definitions and categories in later articles.
2. **"Consular district"**: delimitation and scope of functions.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 1 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.Purpose`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/Purpose.lean --check-downstream`: 5 candidates (5 valid, 0 invalid), 5/5 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
