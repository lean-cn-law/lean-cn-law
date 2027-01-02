# Collection and administration system: Environmental Protection Tax Law Art. 14

[中文](../../../topics/economic/environmental-tax-administration.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxAdministration.lean) · [Mapping shard](../../mapping/economic/environmental-tax-administration.md)

Article 14 has three paragraphs covering tax authority collection and administration, ecology and environment department monitoring management, and local government cooperation, strengthened administration and treasury remittance.

## Source and scope

- PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28).
- Does not duplicate existing `EnvironmentalTaxDischarge` and other modules.
- Not included: specific findings on collection administration, monitoring management and cooperation mechanisms.

## Boundary checked by the model

- **Art. 14 para. 1**: tax authority collection and administration ∧ under the Tax Collection and Administration Law ∧ under this Law.
- **Art. 14 para. 2**: ecology and environment department responsible for pollutant monitoring management ∧ under this Law and environmental protection laws and regulations.
- **Art. 14 para. 3**: division-of-labor cooperation mechanism ∧ strengthened collection administration ∧ timely full remittance to treasury.

## Examples and boundaries

- Each paragraph holds where all its listed conditions hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Relevant provisions" in para. 1**: order of application where the Tax Collection and Administration Law conflicts with this Law.
2. **"Timely full remittance to treasury" in para. 3**: criteria and alignment with fiscal budget management.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 14 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxAdministration`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxAdministration.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
