# Liability of government department staff for abuse of power etc.: Red Cross Law Art. 28

[中文](../../../topics/social/red-cross-supervision-abuse-liability.md) · [Lean model](../../../../CnLaw/Semantics/Social/RedCrossSociety/SupervisionAbuseLiability.lean) · [Mapping shard](../../mapping/social/red-cross-supervision-abuse-liability.md)

Article 28 of the Red Cross Law provides that where relevant government departments or their staff abuse power, derelict duties or engage in favouritism in supervision, directly responsible persons are given disciplinary sanctions according to law; where a crime is constituted, criminal liability is pursued according to law.

## Source and scope

- PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08).
- The clauses are modeled separately and share the complete quotation of Art. 28; the three conducts are a disjunction.
- Not included: specific findings on subjects, conduct, sanctions and criminal liability.

## Boundary checked by the model

- **Disciplinary sanction**: government department or staff ∧ (abuse ∨ dereliction ∨ favouritism) ∧ lawful disciplinary sanction.
- **Criminal liability**: same subject and conduct ∧ constitutes crime ∧ criminal liability pursued according to law.

## Examples and boundaries

- Any one conduct suffices for the conduct element; negated where subject, conduct or consequence is negated; undetermined when partly undetermined.

## Questions for legal review

1. **"Abuse of power, dereliction of duty, favouritism"**: definitions.
2. **"Directly responsible persons in charge and other directly responsible persons"**: identification.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 28 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.RedCrossSociety.SupervisionAbuseLiability`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/SupervisionAbuseLiability.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
