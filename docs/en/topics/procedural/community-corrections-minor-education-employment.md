# Compulsory education for minors and employment support for subjects aged 16+: Community Corrections Law Art. 55

[中文](../../../topics/procedural/community-corrections-minor-education-employment.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/MinorEducationEmployment.lean) · [Mapping](../../mapping/procedural/community-corrections-minor-education-employment.md)

Article 55 of the Community Corrections Law provides: 对未完成义务教育的未成年社区矫正对象，社区矫正机构应当通知并配合教育部门为其完成义务教育提供条件。未成年社区矫正对象的监护人应当依法保证其按时入学接受并完成义务教育。年满十六周岁的社区矫正对象有就业意愿的，社区矫正机构可以协调有关部门和单位为其提供职业技能培训，给予就业指导和帮助。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “compulsory education”, “education department”, “according to law”, “willingness to work” and “relevant departments and units”; “aged 16 or above” is checked by a Nat age-threshold model.

## Boundaries proved by the model

- **Article 55 para. 1 sentence 1**: minor not completing ∧ notifies/cooperates with education department ∧ provides conditions.
- **Article 55 para. 1 sentence 2**: guardian ∧ ensures timely enrollment and completion.
- **Article 55 para. 2**: aged 16+ ∧ willing to work ∧ coordinates training and guidance.
- **Article 55 para. 2 (threshold)**: age ≥ 16 established; < 16 negated (edges 15/16).

## Examples and boundaries

- Age edges: 15 negated, 16 established.

## Questions for legal review

1. **“Not completed compulsory education”**: scope.
2. **“Relevant departments and units”**: coordination mechanism.
3. **“Willingness to work”**: assessment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 55 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorEducationEmployment` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorEducationEmployment.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
