# Proportionality of crime, responsibility and punishment: the two requirements under Criminal Law Art. 5

[中文](../../../topics/criminal/criminal-proportionality.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ProportionalityCrime.lean) · [Mapping](../../mapping/criminal/criminal-proportionality.md)

Article 5 of the Criminal Law provides: the severity of punishment shall be commensurate with the crime committed by the offender and the criminal responsibility borne by the offender.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 5.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “the crime committed” and “the criminal responsibility borne”, sentencing discretion, the basis for sentencing under Article 61 and statutory penalties of specific offences.

## Boundaries proved by the model

- **Article 5 (proportionality of punishment)**: severity matches the crime committed ∧ matches the criminal responsibility borne → requirement satisfied.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.

## Questions for legal review

1. **“Crime committed”**: scope of assessment.
2. **“Criminal responsibility borne”**: the assessment standard (interaction with Article 61).
3. **Severity of punishment**: comparison standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 5 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProportionalityCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.ProportionalityCrime.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
