# Indicator and statistical system and implementation evaluation: Rural Revitalization Promotion Law Art. 69

[中文](../../../topics/economic/rural-revitalization-indicators-evaluation.md) · [Lean model](../../../../CnLaw/Semantics/Economic/RuralRevitalization/IndicatorsAndEvaluation.lean) · [Mapping shard](../../mapping/economic/rural-revitalization-indicators-evaluation.md)

Article 69 requires relevant departments to establish an indicator and statistical system that objectively reflects rural revitalization progress, and county-level and above local governments to evaluate implementation within their jurisdiction.

## Source and scope

- PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01).
- Does not duplicate existing `RuralRevitalization` modules.
- Not included: specific findings on "objectively reflect progress" and local evaluation conclusions.

## Boundary checked by the model

- **Art. 69**: establish indicator system ∧ establish statistical system ∧ county-level and above local government evaluates implementation of rural revitalization strategy within its jurisdiction.

## Examples and boundaries

- Holds where all three requirements hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Objectively reflect rural revitalization progress"**: criteria and discretion in selecting indicators.
2. **"Evaluation"**: procedures and whether evaluation results have binding legal effect.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 69 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.IndicatorsAndEvaluation`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/IndicatorsAndEvaluation.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
