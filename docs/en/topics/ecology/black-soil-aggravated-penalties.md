# Aggravated penalties for pollution and soil erosion: Black Soil Protection Law Art. 35

[中文](../../../topics/ecology/black-soil-aggravated-penalties.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/AggravatedPenalties.lean) · [Mapping shard](../../mapping/ecology/black-soil-aggravated-penalties.md)

Article 35 provides that where black soil pollution or soil erosion is caused, aggravated penalties are imposed according to pollution prevention and soil and water conservation laws and regulations respectively.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on black soil pollution, soil erosion and applicable laws.

## Boundary checked by the model

- **Art. 35**: pollution caused → aggravated penalty under pollution prevention law ∧ soil erosion caused → aggravated penalty under soil and water conservation law.

## Examples and boundaries

- Unestablished condition is treated as not triggered and holds; established condition with aggravated penalty holds; established condition without aggravated penalty is negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Aggravated penalty"**: alignment with Administrative Penalty Law aggravated circumstances and fine ranges.
2. **"Respectively according to"**: concurrent penalties and statutory concurrence where both pollution and soil erosion occur.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 35 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.AggravatedPenalties`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/AggravatedPenalties.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
