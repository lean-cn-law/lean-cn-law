# Organizing the sale of human organs and related referrals: Criminal Law Art. 234-1

[中文](../../../topics/criminal/criminal-organ-selling.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/OrganSellingCrime.lean) · [Mapping](../../mapping/criminal/criminal-organ-selling.md)

Article 234-1 of the Criminal Law provides: 组织他人出卖人体器官的，处五年以下有期徒刑，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金或者没收财产。未经本人同意摘取其器官，或者摘取不满十八周岁的人的器官，或者强迫、欺骗他人捐献器官的，依照本法第二百三十四条、第二百三十二条的规定定罪处罚。违背本人生前意愿摘取其尸体器官，或者本人生前未表示同意，违反国家规定，违背其近亲属意愿摘取其尸体器官的，依照本法第三百零二条的规定定罪处罚。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 234-1; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “organizing others to sell organs”, “serious circumstances”, “without consent”, “forcing or deceiving”, “wish before death”, “violating State regulations” and “close relatives”; the elements and penalties of Articles 234, 232 and 302.

## Boundaries proved by the model

- **Article 234-1 para. 1**: two exclusive penalty tiers; fixed-term bounds 6–60, 60–180 months.
- **Article 234-1 para. 2**: three-way referral to Articles 234 and 232; numeric age model for “under eighteen” (age < 18).
- **Article 234-1 para. 3**: two referrals to Article 302.

## Examples and boundaries

- Month bounds: 5/6/60/61 for 6–60; 59/60/180/181 for 60–180.
- Age boundary: 17 established, 18 negated.
- Three-way disjunction: any one established → established; all three negated → negated; an undetermined element with none established → undetermined.

## Questions for legal review

1. **“Organizing others to sell organs”**: forms of conduct.
2. **“Serious circumstances”**: the assessment standard.
3. **“Forcing or deceiving” and “without consent”**: assessment.
4. **“Wish before death” and “close relatives”**: assessment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 234-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OrganSellingCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.OrganSellingCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
