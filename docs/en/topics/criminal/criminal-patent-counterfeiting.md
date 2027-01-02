# Patent counterfeiting: elements and fixed-term bounds under Criminal Law Art. 216

[中文](../../../topics/criminal/criminal-patent-counterfeiting.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PatentCounterfeitingCrime.lean) · [Mapping](../../mapping/criminal/criminal-patent-counterfeiting.md)

Article 216 of the Criminal Law provides: counterfeiting another person's patent, in serious circumstances — up to three years or criminal detention, and/or a fine.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 216; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “counterfeiting another person's patent” and “serious circumstances”; criminal detention and fine; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 216 (elements)**: counterfeits another's patent ∧ serious circumstances → elements established.
- **Article 216 fixed-term bounds**: up to three years = 6–36 months.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Counterfeiting another person's patent”**: forms and scope.
2. **“Serious circumstances”**: the assessment standard.
3. **Boundary with patent administrative violations**: left to legal review.
4. **Fine amount**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 216 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PatentCounterfeitingCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PatentCounterfeitingCrime.lean --check-downstream` generated 19 candidates (19 valid, 0 invalid), killed 19/19 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
