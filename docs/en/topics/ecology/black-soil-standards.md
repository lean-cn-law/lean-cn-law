# Formulation and improvement of black soil protection standards: Black Soil Protection Law Art. 8

[中文](../../../topics/ecology/black-soil-standards.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/ProtectionStandards.lean) · [Mapping shard](../../mapping/ecology/black-soil-standards.md)

Article 8 requires the State Council standardization department and agriculture/rural affairs, natural resources, water administration and other departments to formulate and improve black soil quality and other protection standards according to their division of responsibilities.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on division of responsibilities, standard content and formulation/improvement acts.

## Boundary checked by the model

- **Art. 8**: division of responsibilities ∧ formulate/improve black soil quality standards ∧ formulate/improve other protection standards.

## Examples and boundaries

- Holds where all three requirements hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"According to division of responsibilities"**: principal-subordinate relationship between standardization and sector departments in standard formulation.
2. **"Black soil quality and other protection standards"**: standard types (national, industry, local) and mandatory effect.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 8 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.ProtectionStandards`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/ProtectionStandards.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
