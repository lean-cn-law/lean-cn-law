# Basis for sentencing: the four factors under Criminal Law Art. 61

[中文](../../../topics/criminal/criminal-sentencing-basis.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SentencingBasisCrime.lean) · [Mapping](../../mapping/criminal/criminal-sentencing-basis.md)

Article 61 of the Criminal Law provides: when deciding the penalty for an offender, the court shall base its decision on the facts of the crime, the nature of the crime, the circumstances and the degree of harm to society, and sentence in accordance with the relevant provisions of this Law.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 61.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “facts of the crime”, “nature of the crime”, “circumstances” and “degree of harm to society”; the specific application of “relevant provisions of this Law”.

## Boundaries proved by the model

- **Article 61 (basis for sentencing)**: based on facts of crime ∧ nature of crime ∧ circumstances ∧ degree of social harm → Article 61 requirement satisfied.

## Examples and boundaries

- Four-way conjunction: any factor negated → negated; with no factor negated, an undetermined factor → undetermined; all established → established.

## Questions for legal review

1. **“Facts of the crime”**: scope of assessment.
2. **“Nature of the crime”**: the assessment standard.
3. **“Circumstances”**: the assessment standard (interaction with Articles 62 and 63).
4. **“Degree of harm to society”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 61 on given facts; factor and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SentencingBasisCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SentencingBasisCrime.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
