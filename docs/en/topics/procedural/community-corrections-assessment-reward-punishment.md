# Assessment, reward and punishment, and use of assessment results: Community Corrections Law Art. 28

[中文](../../../topics/procedural/community-corrections-assessment-reward-punishment.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/AssessmentRewardPunishment.lean) · [Mapping](../../mapping/procedural/community-corrections-assessment-reward-punishment.md)

Article 28 of the Community Corrections Law provides: 社区矫正机构根据社区矫正对象的表现，依照有关规定对其实施考核奖惩。社区矫正对象认罪悔罪、遵守法律法规、服从监督管理、接受教育表现突出的，应当给予表扬。社区矫正对象违反法律法规或者监督管理规定的，应当视情节依法给予训诫、警告、提请公安机关予以治安管理处罚，或者依法提请撤销缓刑、撤销假释、对暂予监外执行的收监执行。对社区矫正对象的考核结果，可以作为认定其是否确有悔改表现或者是否严重违反监督管理规定的依据。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “subject performance”, “relevant rules”, “admits guilt and repents”, “outstanding performance”, “according to circumstances”, sanctions, and “assessment results”.

## Boundaries proved by the model

- **Article 28 para. 1 sentence 1**: based on performance ∧ assessment and reward/punishment under rules.
- **Article 28 para. 1 sentence 2**: admits guilt ∧ complies with laws ∧ obeys supervision ∧ outstanding education performance.
- **Article 28 para. 1 sentence 3**: violates laws or supervision rules ∧ sanction according to circumstances and law.
- **Article 28 para. 2**: assessment result ∧ used as basis for repentance or serious violation.

## Examples and boundaries

- Each group is a conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“According to circumstances”**: discretionary standard.
2. **Sanctions**: conditions of application.
3. **“Assessment results”**: form and effect.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 28 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.AssessmentRewardPunishment` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.AssessmentRewardPunishment.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
