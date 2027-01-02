# Targeted correction plans, classified management and individualized correction: Community Corrections Law Art. 24

[中文](../../../topics/procedural/community-corrections-correction-plan.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/CorrectionPlan.lean) · [Mapping](../../mapping/procedural/community-corrections-correction-plan.md)

Article 24 of the Community Corrections Law provides: 社区矫正机构应当根据裁判内容和社区矫正对象的性别、年龄、心理特点、健康状况、犯罪原因、犯罪类型、犯罪情节、悔罪表现等情况，制定有针对性的矫正方案，实现分类管理、个别化矫正。矫正方案应当根据社区矫正对象的表现等情况相应调整。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “content of judgment and other circumstances”, “targeted correction plan”, “classified management and individualized correction”, “subject performance and other circumstances”.

## Boundaries proved by the model

- **Article 24 sentence 1**: based on judgment and circumstances ∧ formulates targeted plan ∧ realizes classified and individualized correction.
- **Article 24 sentence 2**: based on performance and circumstances ∧ adjusts plan accordingly.

## Examples and boundaries

- Three-way and two-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“And other circumstances”**: scope of factors.
2. **“Targeted correction plan”**: content and form.
3. **“Classified management and individualized correction”**: standards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 24 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionPlan` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionPlan.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
