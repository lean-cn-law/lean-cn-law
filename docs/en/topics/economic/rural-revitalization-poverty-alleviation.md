# Assistance for formerly impoverished areas and poverty relapse prevention: Rural Revitalization Promotion Law Art. 59

[中文](../../../topics/economic/rural-revitalization-poverty-alleviation.md) · [Lean model](../../../../CnLaw/Semantics/Economic/RuralRevitalization/PovertyAlleviation.lean) · [Mapping shard](../../mapping/economic/rural-revitalization-poverty-alleviation.md)

Article 59 has two paragraphs covering long-term assistance mechanisms for formerly impoverished areas, dynamic monitoring to prevent poverty relapse, and support for three categories of special areas.

## Source and scope

- PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01).
- Does not duplicate existing `RuralRevitalization` modules.
- Not included: whether each task is performed and the identification of the various area and population categories.

## Boundary checked by the model

- **Art. 59 para. 1**: enhance endogenous development capacity of formerly impoverished areas ∧ establish long-term assistance mechanism for low-income population and underdeveloped areas ∧ continuously promote development of formerly impoverished areas ∧ establish dynamic monitoring, early-warning and assistance mechanism for population at risk of returning to poverty ∧ achieve effective linkage between consolidating poverty alleviation achievements and rural revitalization.
- **Art. 59 para. 2**: increased support for old revolutionary areas ∧ increased support for ethnic minority areas ∧ increased support for border areas.

## Examples and boundaries

- Para. 1 holds where all five tasks hold; negated where any is negated; undetermined where any is undetermined.
- Para. 2 holds where support is increased in all three categories; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Effective linkage" in para. 1**: whether it is an independent assessable obligation and its assessment standard.
2. **Three categories of areas in para. 2**: whether all must be satisfied simultaneously or differentiated State support is permitted.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 59 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.PovertyAlleviation`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/PovertyAlleviation.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
