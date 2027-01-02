# Declaration and payment rules for marine engineering discharges: Environmental Protection Tax Law Art. 22

[中文](../../../topics/economic/environmental-tax-marine-engineering.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxMarineEngineering.lean) · [Mapping shard](../../mapping/economic/environmental-tax-marine-engineering.md)

Article 22 provides that where marine engineering discharges taxable pollutants into PRC jurisdictional sea areas, specific declaration and payment rules are prescribed by the State Council tax administration together with the State Council ecology and environment administration.

## Source and scope

- PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28).
- Does not duplicate existing `EnvironmentalTaxDischarge` and other modules.
- Not included: determination of marine engineering, jurisdictional sea areas, taxable pollutant scope and specific rules.

## Boundary checked by the model

- **Art. 22**: where marine engineering discharges taxable pollutants into PRC jurisdictional sea areas, specific rules are prescribed by the State Council tax administration together with the State Council ecology and environment administration.

## Examples and boundaries

- An unestablished scenario is treated as not triggered and holds; an established scenario with prescriptions by both authorities holds; an established scenario with either authority failing is negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Sea areas under PRC jurisdiction"**: whether internal waters, territorial sea, contiguous zone, EEZ and continental shelf are included.
2. **"Specific rules"**: alignment with the Tax Collection and Administration Law and marine environmental protection rules.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 22 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxMarineEngineering`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxMarineEngineering.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
