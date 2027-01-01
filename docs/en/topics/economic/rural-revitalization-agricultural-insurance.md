# Agricultural insurance system: Rural Revitalization Promotion Law Art. 66

[中文](../../../topics/economic/rural-revitalization-agricultural-insurance.md) · [Lean model](../../../../CnLaw/Semantics/Economic/RuralRevitalization/AgriculturalInsurance.lean) · [Mapping shard](../../mapping/economic/rural-revitalization-agricultural-insurance.md)

Article 66 has two paragraphs covering the State's agricultural insurance system and premium subsidies and other support measures by governments at or above the county level.

## Source and scope

- PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01).
- Does not duplicate existing `RuralRevitalization` modules.
- Not included: whether each task is performed and interpretation of concepts such as "multi-tier", "appropriately" and "premium subsidy and other measures".

## Boundary checked by the model

- **Art. 66 para. 1**: establish a multi-tier agricultural insurance system ∧ improve policy-based agricultural insurance ∧ encourage commercial insurers to conduct agricultural insurance business ∧ support farmers and agricultural business entities in lawfully conducting mutual cooperative insurance.
- **Art. 66 para. 2**: take premium subsidy and other measures ∧ support insurers in appropriately increasing insurance varieties ∧ expand agricultural insurance coverage ∧ promote agricultural insurance development.

## Examples and boundaries

- Para. 1 holds where all four tasks hold; negated where any is negated; undetermined where any is undetermined.
- Para. 2 holds where all four tasks hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Multi-tier agricultural insurance system" in para. 1**: relationship among policy-based, commercial and mutual cooperative insurance.
2. **"Premium subsidy and other measures" in para. 2**: whether fiscal tools such as premium payment assistance or risk compensation are included.
3. **"Appropriately increase insurance varieties" in para. 2**: whether a numerical or ratio threshold is required.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 66 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalInsurance`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/AgriculturalInsurance.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
