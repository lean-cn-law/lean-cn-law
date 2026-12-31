# Acts against community correction staff and their close relatives: Community Corrections Law Art. 60

[中文](../../../topics/procedural/community-corrections-staff-retaliation.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/StaffRetaliation.lean) · [Mapping](../../mapping/procedural/community-corrections-staff-retaliation.md)

Article 60 of the Community Corrections Law provides: 社区矫正对象殴打、威胁、侮辱、骚扰、报复社区矫正机构工作人员和其他依法参与社区矫正工作的人员及其近亲属，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关依法给予治安管理处罚。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of the listed acts, “staff and other participants and their close relatives”, “constitutes a crime”, “does not constitute a crime” and “public security punishment”.

## Boundaries proved by the model

- **Article 60 sentence 1**: commits act ∧ constitutes crime ∧ pursues criminal liability.
- **Article 60 sentence 2**: commits act ∧ does not constitute crime ∧ public security penalty.

## Examples and boundaries

- Three-way conjunctions: any element negated → negated; an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Close relatives”**: scope.
2. **“Constitutes a crime”**: interaction with the Criminal Law.
3. **“Does not constitute a crime”**: assessment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 60 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.StaffRetaliation` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.StaffRetaliation.lean --check-downstream` generated 20 candidates (20 valid, 0 invalid), killed 20/20 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
