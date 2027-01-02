# Legal and moral education and individualized instruction: Community Corrections Law Art. 36

[中文](../../../topics/procedural/community-corrections-education-content.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/EducationContent.lean) · [Mapping](../../mapping/procedural/community-corrections-education-content.md)

Article 36 of the Community Corrections Law provides: 社区矫正机构根据需要，对社区矫正对象进行法治、道德等教育，增强其法治观念，提高其道德素质和悔罪意识。对社区矫正对象的教育应当根据其个体特征、日常表现等实际情况，充分考虑其工作和生活情况，因人施教。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “as needed”, “legal and moral education”, “rule-of-law concept”, “moral quality and remorse”, “individual characteristics and daily performance”, “individualized instruction”.

## Boundaries proved by the model

- **Article 36 para. 1**: as needed ∧ legal/moral education ∧ enhances rule-of-law concept ∧ improves moral quality and remorse.
- **Article 36 para. 2**: based on individual characteristics and performance ∧ fully considers work and life ∧ teaches according to aptitude.

## Examples and boundaries

- Four-way and three-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“As needed”**: discretion.
2. **“Rule-of-law concept” and “moral quality and remorse”**: measurement.
3. **“Individualized instruction”**: requirements.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 36 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EducationContent` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EducationContent.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
