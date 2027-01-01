# Prohibition on private occupations and business activities outside functions: Consular Privileges Regulations Art. 25

[中文](../../../topics/constitutional/consular-privileges-private-occupation-prohibition.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/PrivateOccupationProhibition.lean) · [Mapping shard](../../mapping/constitutional/consular-privileges-private-occupation-prohibition.md)

Article 25 of the Regulations provides that consular officers shall not engage in any occupation or commercial activity outside their functions for private profit within the territory of the PRC.

## Source and scope

- PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30).
- Does not duplicate existing `ConsularPrivileges` modules.
- Not included: specific findings on consular status, scope of functions and occupation/business.

## Boundary checked by the model

- **Art. 25**: consular officer shall not engage in private occupation/business outside functions.

## Examples and boundaries

- Single requirement: established / negated / undetermined.

## Questions for legal review

1. **"Outside functions"**: delimitation of official functions.
2. **"For private profit"**: determination of benefit.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 25 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.PrivateOccupationProhibition`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/PrivateOccupationProhibition.lean --check-downstream`: 2 candidates (2 valid, 0 invalid), 2/2 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
