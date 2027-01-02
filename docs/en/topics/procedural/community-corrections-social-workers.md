# Organizing social workers: Community Corrections Law Art. 11

[中文](../../../topics/procedural/community-corrections-social-workers.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/SocialWorkers.lean) · [Mapping](../../mapping/procedural/community-corrections-social-workers.md)

Article 11 of the Community Corrections Law provides: 社区矫正机构根据需要，组织具有法律、教育、心理、社会工作等专业知识或者实践经验的社会工作者开展社区矫正相关工作。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “as needed”, “social workers with professional knowledge or practical experience in law, education, psychology, social work, etc.” and “community correction-related work”.

## Boundaries proved by the model

- **Article 11**: as needed ∧ qualified social worker ∧ organizes to carry out work.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Professional knowledge or practical experience”**: standards.
2. **“As needed”**: discretion.
3. **“Community correction-related work”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 11 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.SocialWorkers` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.SocialWorkers.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
