# Assistance duties of residents' committees, villagers' committees and related parties: Community Corrections Law Art. 12

[中文](../../../topics/procedural/community-corrections-local-assistance.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/LocalAssistance.lean) · [Mapping](../../mapping/procedural/community-corrections-local-assistance.md)

Article 12 of the Community Corrections Law provides: 居民委员会、村民委员会依法协助社区矫正机构做好社区矫正工作。社区矫正对象的监护人、家庭成员，所在单位或者就读学校应当协助社区矫正机构做好社区矫正工作。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “residents'/villagers' committees”, “assisting according to law”, “guardians, family members, workplace or school”, “assistance” and “community correction work”.

## Boundaries proved by the model

- **Article 12 para. 1**: residents'/villagers' committee ∧ assists institution ∧ does work.
- **Article 12 para. 2**: guardian/family/workplace/school ∧ assists institution ∧ does work.

## Examples and boundaries

- Each paragraph is a three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Assisting according to law”**: scope.
2. **“Workplace or school”**: identification.
3. **“Community correction work”**: standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 12 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LocalAssistance` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LocalAssistance.lean --check-downstream` generated 20 candidates (20 valid, 0 invalid), killed 20/20 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
