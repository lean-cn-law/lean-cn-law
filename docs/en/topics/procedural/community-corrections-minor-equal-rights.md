# Equal rights in schooling, advancement and employment, and non-discrimination: Community Corrections Law Art. 57

[中文](../../../topics/procedural/community-corrections-minor-equal-rights.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/MinorEqualRights.lean) · [Mapping](../../mapping/procedural/community-corrections-minor-equal-rights.md)

Article 57 of the Community Corrections Law provides: 未成年社区矫正对象在复学、升学、就业等方面依法享有与其他未成年人同等的权利，任何单位和个人不得歧视。有歧视行为的，应当由教育、人力资源和社会保障等部门依法作出处理。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “returning to school, advancement and employment”, “equal rights”, “discriminatory act” and “education and HR departments”.

## Boundaries proved by the model

- **Article 57 sentence 1**: in schooling/advancement/employment ∧ enjoys equal rights ∧ no discrimination.
- **Article 57 sentence 2**: discriminatory act ∧ education/HR departments handle according to law.

## Examples and boundaries

- Three-way and two-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Discriminatory act”**: assessment.
2. **“Equal rights”**: scope.
3. **“Education, human resources and social security departments”**: division of duties.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 57 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorEqualRights` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorEqualRights.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
