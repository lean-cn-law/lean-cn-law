# Persons enjoying necessary immunity and inviolability during transit or stay: Consular Privileges Regulations Art. 23

[中文](../../../topics/constitutional/consular-privileges-transiting-persons.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/TransitingPersons.lean) · [Mapping shard](../../mapping/constitutional/consular-privileges-transiting-persons.md)

Article 23 of the Regulations provides that two categories of persons enjoy necessary immunity and inviolability during transit or stay in China.

## Source and scope

- PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30).
- Does not duplicate existing `ConsularPrivileges` modules.
- Not included: specific findings on consular status, third-State transit and visas/passports.

## Boundary checked by the model

- **Item (1)**: third-State consular officers transiting China and their spouses/minor children living with them.
- **Item (2)**: foreign consular officers holding PRC diplomatic visas or diplomatic passports of visa-exempt States.

## Examples and boundaries

- Holds if either item holds; negated if both are negated; undetermined if neither holds and at least one is undetermined.

## Questions for legal review

1. **"Transiting China"**: determination of transit.
2. **"Diplomatic passports of visa-exempt States"**: scope of visa-exemption arrangements.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 23 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.TransitingPersons`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/TransitingPersons.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
