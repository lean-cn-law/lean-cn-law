# Criminal liability where a crime is constituted: Black Soil Protection Law Art. 36

[中文](../../../topics/ecology/black-soil-criminal-liability.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/CriminalLiability.lean) · [Mapping shard](../../mapping/ecology/black-soil-criminal-liability.md)

Article 36 provides that where this Law is violated and a crime is constituted, criminal liability is pursued according to law.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on violation of this Law, crime constitution and criminal liability.

## Boundary checked by the model

- **Art. 36**: where this Law is violated ∧ a crime is constituted, criminal liability is pursued according to law.

## Examples and boundaries

- If either precondition is not established, not triggered and holds; both established with criminal liability pursued holds; both established without criminal liability is negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Where a crime is constituted"**: link to Criminal Law Art. 338 environmental pollution and Art. 342 illegal occupation of agricultural land.
2. **Administrative-criminal linkage**: standards and procedure for transferring suspected criminal cases.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 36 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.CriminalLiability`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/CriminalLiability.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
