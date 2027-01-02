# False advertising: elements and fixed-term bounds under Criminal Law Art. 222

[中文](../../../topics/criminal/criminal-false-advertising.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/FalseAdvertisingCrime.lean) · [Mapping](../../mapping/criminal/criminal-false-advertising.md)

Article 222 of the Criminal Law provides: advertisers, advertising operators or advertising publishers, in violation of State regulations, using advertisements to make false promotions of goods or services, in serious circumstances — up to two years or criminal detention, and/or a fine.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 222; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “advertiser, advertising operator, advertising publisher”, “violation of State regulations”, “false promotion of goods or services by advertisement” and “serious circumstances”; criminal detention and fine; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 222 (elements)**: advertiser violates State regulations ∧ false promotion of goods or services by advertisement ∧ serious circumstances → elements established.
- **Article 222 fixed-term bounds**: up to two years = 6–24 months.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Month bounds: 5 negated, 6 and 24 established, 25 negated.

## Questions for legal review

1. **“Violation of State regulations”**: scope under Article 96.
2. **“False promotion”**: the assessment standard.
3. **“Serious circumstances”**: the assessment standard.
4. **Boundary with administrative liability under the Advertising Law**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 222 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FalseAdvertisingCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FalseAdvertisingCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
