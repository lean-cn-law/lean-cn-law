# Conniving at crimes of producing or selling fake or substandard goods: elements and fixed-term bounds under Criminal Law Art. 414

[中文](../../../topics/criminal/criminal-substandard-goods-pursuit-malpractice.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SubstandardGoodsPursuitMalpracticeCrime.lean) · [Mapping](../../mapping/criminal/criminal-substandard-goods-pursuit-malpractice.md)

Article 414 of the Criminal Law provides: state organ personnel responsible for pursuing crimes of producing or selling fake or substandard goods who engage in favouritism and malpractice, fail to perform the statutory duty of pursuit, if the circumstances are serious — up to five years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 414; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “state organ personnel responsible for pursuing crimes of producing or selling fake or substandard goods”, “favouritism and malpractice”, “failing to perform the statutory duty of pursuit” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 414 (elements)**: state organ personnel responsible for pursuing crimes of producing or selling fake or substandard goods ∧ engage in favouritism and malpractice ∧ fail to perform the statutory duty of pursuit ∧ serious circumstances → elements established.
- **Article 414 fixed-term bounds**: up to five years = 6–60 months (criminal detention not modeled).

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Month bounds: 5 negated, 6 and 60 established, 61 negated.

## Questions for legal review

1. **“State organ personnel responsible for pursuing crimes of producing or selling fake or substandard goods”**: scope (market regulation, public security, etc.).
2. **“Failing to perform the statutory duty of pursuit”**: forms of conduct (failure to investigate, failure to transfer, etc.).
3. **“Favouritism and malpractice”**: forms of conduct.
4. **“Serious circumstances”**: the assessment standard.
5. **Boundary with Article 402 (malpractice in failing to transfer criminal cases)**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 414 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SubstandardGoodsPursuitMalpracticeCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SubstandardGoodsPursuitMalpracticeCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
