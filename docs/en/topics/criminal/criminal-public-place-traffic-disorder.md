# Gathering a crowd to disturb public place order or traffic order: elements and fixed-term bounds under Criminal Law Art. 291

[中文](../../../topics/criminal/criminal-public-place-traffic-disorder.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PublicPlaceTrafficDisorderCrime.lean) · [Mapping](../../mapping/criminal/criminal-public-place-traffic-disorder.md)

Under the reading of Article 291 adopted here, the model treats gathering a crowd to disturb order in a public place (such as a station, wharf, civil airport, shopping mall, park, theatre, exhibition hall or sports ground) and gathering a crowd to block traffic or disrupt traffic order as alternatives. It also requires resistance or obstruction directed at public order officers lawfully performing their duties and serious circumstances. Ringleaders face up to five years of fixed-term imprisonment, criminal detention or public surveillance.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 291; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter (including Article 290); no duplication.
- Not covered: the assessment of “public place order”, “blocking traffic or disrupting traffic order”, “public order officers”, “lawful performance of duties”, “serious circumstances” and “ringleaders”; surrender, meritorious service, combined punishment; sentencing discretion; criminal detention and public surveillance; and whether non-ringleaders are evaluated under other norms.

## Boundaries proved by the model

- **Article 291 (elements)**: (gathers a crowd to disturb order in a public place ∨ gathers a crowd to block traffic or disrupt traffic order) ∧ resists or obstructs public order officers in the lawful performance of their duties ∧ serious circumstances → elements established.
- **Article 291 (punishable subject)**: elements established ∧ is a ringleader → punishable under this article.
- **Article 291 fixed-term bounds**: up to five years = 6–60 months.

## Examples and boundaries

- If both common conditions hold, either form of crowd activity suffices, even if the other is undetermined. Both may occur together.
- If both activities are negated or either common condition is negated, the result is negated. All remaining cases are undetermined, including one negated activity and one undetermined activity when both common conditions hold.
- Punishable subject: elements established and ringleader → punishable under this article; not a ringleader → not punishable under this article; elements established and ringleader status undetermined → undetermined.
- Month bounds: 5 negated, 6 and 60 established, 61 negated.

## Questions for legal review

1. **Scope of conduct.** The model treats the two forms of crowd activity as inclusive alternatives. [Commentary published by the Supreme People’s Court](https://www.court.gov.cn/zixun/xiangqing/6924.html) discusses disorder at a hospital entrance and obstruction of nearby roads separately. Whether the same act affects both forms of order depends on the facts.
2. **“Public place order”**: the scope of public places and the assessment of order.
3. **“Public order officers”**: the scope of personnel and the assessment of “lawful performance of duties”.
4. **“Ringleaders”**: the assessment standard and the evaluation of non-ringleaders.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 291 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicPlaceTrafficDisorderCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` is checked in CI.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicPlaceTrafficDisorderCrime.lean --check-downstream` generated 35 candidates. The local run sampled 24 under the default cap. All 24 were valid and killed.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
