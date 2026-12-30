# Gathering a crowd to disturb public place order or traffic order: elements and fixed-term bounds under Criminal Law Art. 291

[中文](../../../topics/criminal/criminal-public-place-traffic-disorder.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PublicPlaceTrafficDisorderCrime.lean) · [Mapping](../../mapping/criminal/criminal-public-place-traffic-disorder.md)

Article 291 of the Criminal Law provides: gathering a crowd to disturb the order of stations, wharves, civil aviation stations, shopping malls, parks, theatres, exhibition halls, sports grounds or other public places; gathering a crowd to block traffic or disrupt traffic order; resisting or obstructing state security officers in the lawful performance of their duties; if the circumstances are serious: for the ringleaders, up to five years, criminal detention or public surveillance.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 291; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter (including Article 290); no duplication.
- Not covered: the assessment of “public place order”, “blocking traffic or disrupting traffic order”, “state security officers”, “lawful performance of duties”, “serious circumstances” and “ringleaders”; surrender, meritorious service, combined punishment; sentencing discretion; criminal detention and public surveillance; and whether non-ringleaders are evaluated under other norms.

## Boundaries proved by the model

- **Article 291 (elements)**: gathers a crowd to disturb public place order ∧ gathers a crowd to block traffic or disrupt traffic order ∧ resists or obstructs state security officers in the lawful performance of their duties ∧ serious circumstances → elements established.
- **Article 291 (punishable subject)**: elements established ∧ is a ringleader → punishable under this article.
- **Article 291 fixed-term bounds**: up to five years = 6–60 months.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; an undetermined element → undetermined; all established → established.
- Punishable subject: elements established and ringleader → punishable under this article; not a ringleader → not punishable under this article; ringleader undetermined → undetermined.
- Month bounds: 5 negated, 6 and 60 established, 61 negated.

## Questions for legal review

1. **Conjunctive or alternative elements**: whether the listed acts are cumulative elements or alternatives is left to legal review.
2. **“Public place order”**: the scope of public places and the assessment of order.
3. **“State security officers”**: the scope of personnel and the assessment of “lawful performance of duties”.
4. **“Ringleaders”**: the assessment standard and the evaluation of non-ringleaders.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 291 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicPlaceTrafficDisorderCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicPlaceTrafficDisorderCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
