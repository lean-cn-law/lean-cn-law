# Perverting the law in arbitration: Criminal Law Art. 399-1

[中文](../../../topics/criminal/criminal-arbitration-misconduct.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ArbitrationMisconductCrime.lean) · [Mapping](../../mapping/criminal/criminal-arbitration-misconduct.md)

Article 399-1 of the Criminal Law provides: 依法承担仲裁职责的人员，在仲裁活动中故意违背事实和法律作枉法裁决，情节严重的，处三年以下有期徒刑或者拘役；情节特别严重的，处三年以上七年以下有期徒刑。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 399-1; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “persons bearing arbitration duties according to law”, “arbitration activities”, “deliberately violating facts and law to make an unlawful award”, “serious circumstances” and “especially serious circumstances”; sentencing discretion; criminal detention.

## Boundaries proved by the model

- **Article 399-1 (two penalty tiers)**: basic and especially serious tiers are exclusive.
- **Article 399-1 fixed-term bounds**: basic 6–36 months; aggravated 36–84 months.

## Examples and boundaries

- Month bounds: 5/6/36/37 for 6–36; 35/36/84/85 for 36–84.

## Questions for legal review

1. **“Persons bearing arbitration duties according to law”**: scope.
2. **“Deliberately violating facts and law to make an unlawful award”**: the assessment standard.
3. **“Serious” and “especially serious circumstances”**: assessment standards.
4. **Relation to Article 399 (bending the law for personal gain)**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 399-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ArbitrationMisconductCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.ArbitrationMisconductCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
