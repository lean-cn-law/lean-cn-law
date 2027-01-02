# Organizing participation in public welfare activities: Community Corrections Law Art. 42

[中文](../../../topics/procedural/community-corrections-public-welfare.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/PublicWelfare.lean) · [Mapping](../../mapping/procedural/community-corrections-public-welfare.md)

Article 42 of the Community Corrections Law provides: 社区矫正机构可以根据社区矫正对象的个人特长，组织其参加公益活动，修复社会关系，培养社会责任感。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “personal strengths”, “public welfare activities”, “repair social relations” and “cultivate social responsibility”.

## Boundaries proved by the model

- **Article 42**: based on personal strengths ∧ organizes participation in public welfare activities ∧ repairs social relations ∧ cultivates social responsibility.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Personal strengths”**: assessment.
2. **“Public welfare activities”**: scope.
3. **“Repair social relations”**: measurement.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 42 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.PublicWelfare` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.PublicWelfare.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
