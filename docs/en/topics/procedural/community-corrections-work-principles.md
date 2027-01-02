# Work principles and objectives: Community Corrections Law Art. 3

[中文](../../../topics/procedural/community-corrections-work-principles.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/WorkPrinciples.lean) · [Mapping](../../mapping/procedural/community-corrections-work-principles.md)

Article 3 of the Community Corrections Law provides: 社区矫正工作坚持监督管理与教育帮扶相结合，专门机关与社会力量相结合，采取分类管理、个别化矫正，有针对性地消除社区矫正对象可能重新犯罪的因素，帮助其成为守法公民。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment and implementation of “supervision and education and assistance”, “specialized organs and social forces”, “classified management and individualized correction”, “factors of possible recidivism” and “law-abiding citizens”.

## Boundaries proved by the model

- **Article 3 (work principles and objectives)**: five-way conjunction.

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Combining specialized organs with social forces”**: scope.
2. **“Classified management and individualized correction”**: specific requirements.
3. **“Factors of possible recidivism”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 3 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.WorkPrinciples` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.WorkPrinciples.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
