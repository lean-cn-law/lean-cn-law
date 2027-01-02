# Equipping and duties of community correction staff: Community Corrections Law Art. 10

[中文](../../../topics/procedural/community-corrections-staff-equipping.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/StaffEquipping.lean) · [Mapping](../../mapping/procedural/community-corrections-staff-equipping.md)

Article 10 of the Community Corrections Law provides: 社区矫正机构应当配备具有法律等专业知识的专门国家工作人员（以下称社区矫正机构工作人员），履行监督管理、教育帮扶等执法职责。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “dedicated State staff”, “professional knowledge such as law”, “law enforcement duties such as supervision, management, education and assistance”.

## Boundaries proved by the model

- **Article 10 (equipping)**: equips dedicated State staff ∧ has professional knowledge such as law.
- **Article 10 (duties)**: performs supervision ∧ education and assistance ∧ law enforcement duties.

## Examples and boundaries

- Two-way and three-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Dedicated State staff”**: scope.
2. **“Professional knowledge such as law”**: standards.
3. **“Law enforcement duties such as supervision, education and assistance”**: content.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 10 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.StaffEquipping` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.StaffEquipping.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
