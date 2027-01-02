# Deportation: the two requirements under Criminal Law Art. 35

[中文](../../../topics/criminal/criminal-deportation.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DeportationCrime.lean) · [Mapping](../../mapping/criminal/criminal-deportation.md)

Article 35 of the Criminal Law provides: deportation may be applied independently or as a supplementary punishment to a foreigner who has committed a crime.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 35.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “foreigner” and “committed a crime”; discretion between independent and supplementary application; interaction with the scope of Articles 6 to 12.

## Boundaries proved by the model

- **Article 35 (deportation)**: foreigner ∧ committed a crime → deportation may be applied independently or as a supplementary punishment.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.

## Questions for legal review

1. **“Foreigner”**: the assessment standard (nationality determination).
2. **Independent vs supplementary application**: the discretionary standard.
3. **Interaction with Articles 6 to 12 (scope)**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 35 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DeportationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DeportationCrime.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
