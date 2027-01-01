# Damaging protected natural areas: Criminal Law Art. 342-1

[中文](../../../topics/criminal/criminal-protected-areas.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ProtectedAreasCrime.lean) · [Mapping](../../mapping/criminal/criminal-protected-areas.md)

Article 342-1 of the Criminal Law provides: 违反自然保护地管理法规，在国家公园、国家级自然保护区进行开垦、开发活动或者修建建筑物，造成严重后果或者有其他恶劣情节的，处五年以下有期徒刑或者拘役，并处或者单处罚金。有前款行为，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 342-1; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “violating protected area regulations”, “national parks and national nature reserves”, “reclamation, development or construction”, “serious consequences or other vile circumstances” and “heavier penalty”; sentencing discretion; criminal detention.

## Boundaries proved by the model

- **Article 342-1 para. 1 (elements)**: three-way conjunction.
- **Article 342-1 para. 1 fixed-term bounds**: up to five years = 6–60 months.
- **Article 342-1 para. 2 (concurrence)**: commits para. 1 act ∧ simultaneously constitutes another crime → convicted and punished under the heavier penalty.

## Examples and boundaries

- Three-way conjunction; month bounds 5/6/60/61; two-way concurrence conjunction.

## Questions for legal review

1. **“National parks and national nature reserves”**: scope.
2. **“Reclamation, development or construction”**: forms of conduct.
3. **“Serious consequences or other vile circumstances”**: assessment standards.
4. **Method of comparing “heavier penalty”**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 342-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProtectedAreasCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.ProtectedAreasCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
