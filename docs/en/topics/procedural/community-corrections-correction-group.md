# Correction groups, composition and female member requirement: Community Corrections Law Art. 25

[中文](../../../topics/procedural/community-corrections-correction-group.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/CorrectionGroup.lean) · [Mapping](../../mapping/procedural/community-corrections-correction-group.md)

Article 25 of the Community Corrections Law provides: 社区矫正机构应当根据社区矫正对象的情况，为其确定矫正小组，负责落实相应的矫正方案。根据需要，矫正小组可以由司法所、居民委员会、村民委员会的人员，社区矫正对象的监护人、家庭成员，所在单位或者就读学校的人员以及社会工作者、志愿者等组成。社区矫正对象为女性的，矫正小组中应有女性成员。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “subject's circumstances”, “as needed”, “composition categories” and “female members”.

## Boundaries proved by the model

- **Article 25 para. 1**: based on circumstances ∧ determines group ∧ group implements plan.
- **Article 25 para. 2 sentence 1**: as needed ∧ eligible category → composition eligibility.
- **Article 25 para. 2 sentence 2**: subject is female ∧ group has female member.

## Examples and boundaries

- Each group is a conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“As needed”**: discretion in composition.
2. **“Composition categories”**: scope.
3. **“Female members”**: number requirement.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 25 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionGroup` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionGroup.lean --check-downstream` generated 22 candidates (22 valid, 0 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
