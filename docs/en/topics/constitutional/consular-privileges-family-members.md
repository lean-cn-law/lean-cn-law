# Privileges and immunities of spouses and minor children living with consular members: Consular Privileges Regulations Art. 21

[中文](../../../topics/constitutional/consular-privileges-family-members.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/FamilyMembers.lean) · [Mapping shard](../../mapping/constitutional/consular-privileges-family-members.md)

Article 21 of the Regulations provides that spouses and minor children living with consular officers, administrative/technical staff or service staff enjoy the corresponding privileges and immunities under Arts. 7, 17, 18 and 19, except Chinese citizens or foreigners permanently resident in China.

## Source and scope

- PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30).
- Does not duplicate existing `ConsularPrivileges` modules.
- Not included: specific findings on living together, minority, excluded status and content of privileges.

## Boundary checked by the model

- **Officer family**: spouse/minor children living together ∧ not excluded status.
- **Administrative/technical family**: same.
- **Service staff family**: same.

## Examples and boundaries

- Holds where family relation holds and the person is not of excluded status; negated where no family relation or excluded status holds; undetermined where family relation holds and excluded-status is undetermined.

## Questions for legal review

1. **"Living together"**: test of cohabitation.
2. **"Chinese citizen or foreigner permanently resident in China"**: scope and effect.
3. **"Respectively enjoy"**: how the privileges of the four articles correspond.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 21 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.FamilyMembers`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/FamilyMembers.lean --check-downstream`: 18 candidates (18 valid, 0 invalid), 18/18 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
