# Graded administrative discipline for violations: Black Soil Protection Law Art. 29

[中文](../../../topics/ecology/black-soil-disciplinary-liability.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/DisciplinaryLiability.lean) · [Mapping shard](../../mapping/ecology/black-soil-disciplinary-liability.md)

Article 29 provides for discipline based on severity (ordinary, relatively serious, serious) for listed acts such as withholding/misappropriating funds or failing to promptly investigate destruction of black soil.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on listed acts, severity, discipline tiers and responsible persons.

## Boundary checked by the model

- **Art. 29 (ordinary)**: listed conduct ∧ ordinary circumstances → warning, demerit or major demerit.
- **Art. 29 (relatively serious)**: listed conduct ∧ relatively serious circumstances → demotion or removal.
- **Art. 29 (serious)**: listed conduct ∧ serious circumstances → dismissal.

## Examples and boundaries

- Each tier is a conditional norm: if either precondition fails, not triggered and holds; both preconditions met with corresponding discipline holds; both preconditions met without corresponding discipline is negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Relatively serious" and "serious" circumstances**: criteria and determining authority.
2. **"Direct responsible supervisors and other directly responsible persons"**: scope and allocation of liability.
3. **Three listed acts**: link to criminal liability for misappropriation and dereliction of duty.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 29 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.DisciplinaryLiability`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/DisciplinaryLiability.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
