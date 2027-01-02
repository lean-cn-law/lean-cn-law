# Preservation of certification-related information and minimum five-year retention period: Electronic Signature Law Art. 24

[中文](../../../topics/civil-commercial/electronic-signature-information-retention.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/InformationRetention.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-information-retention.md)

Article 24 of the Law provides for proper preservation of certification information and a minimum five-year retention period after certificate invalidation.

## Source and scope

- PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23).
- Does not duplicate existing `ElectronicSignature` modules.
- Not included: specific findings on proper preservation and start of period.

## Boundary checked by the model

- **Art. 24**: properly preserve certification information ∧ retention at least five years after invalidation (`≥ 5` years).

## Examples and boundaries

- Year 5 holds, year 4 negated, year 6 holds; negated where improperly preserved or insufficient period; undetermined where preservation status is undetermined and the period is at least five years.

## Questions for legal review

1. **"Five years after certificate invalidation"**: start and computation.
2. **"Properly preserve"**: methods and security.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 24 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.InformationRetention`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/InformationRetention.lean --check-downstream`: 9 candidates (9 valid, 0 invalid), 9/9 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
