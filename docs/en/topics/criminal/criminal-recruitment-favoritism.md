# Favouritism and malpractice in recruiting civil servants or students: elements and fixed-term bounds under Criminal Law Art. 418

[中文](../../../topics/criminal/criminal-recruitment-favoritism.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/RecruitmentFavoritismCrime.lean) · [Mapping](../../mapping/criminal/criminal-recruitment-favoritism.md)

Article 418 of the Criminal Law provides: state organ personnel who engage in favouritism and malpractice in recruiting civil servants or students, if the circumstances are serious — up to three years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 418; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “state organ personnel”, “recruiting civil servants or students”, “favouritism and malpractice” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 418 (elements)**: (favouritism in civil servant recruitment ∨ favouritism in student recruitment) ∧ serious circumstances → elements established.
- **Article 418 fixed-term bounds**: up to three years = 6–36 months (criminal detention not modeled).

## Examples and boundaries

- Alternative plus conjunction: where serious circumstances hold, at least one of the two acts established → established; serious circumstances negated or both acts negated → negated; where serious circumstances hold, one act undetermined and the other established → established, one act undetermined and the other negated → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Recruiting civil servants or students”**: scope (civil service examination, university admissions, etc.).
2. **“Favouritism and malpractice”**: forms of conduct.
3. **“Serious circumstances”**: the assessment standard.
4. **Boundary with organizing exam cheating and other offences**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 418 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RecruitmentFavoritismCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RecruitmentFavoritismCrime.lean --check-downstream` generated 23 candidates (23 valid, 0 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
