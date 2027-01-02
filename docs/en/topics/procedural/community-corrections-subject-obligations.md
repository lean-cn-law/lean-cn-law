# Obligations of community correction subjects: Community Corrections Law Art. 23

[中文](../../../topics/procedural/community-corrections-subject-obligations.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/SubjectObligations.lean) · [Mapping](../../mapping/procedural/community-corrections-subject-obligations.md)

Article 23 of the Community Corrections Law provides: 社区矫正对象在社区矫正期间应当遵守法律、行政法规，履行判决、裁定、暂予监外执行决定等法律文书确定的义务，遵守国务院司法行政部门关于报告、会客、外出、迁居、保外就医等监督管理规定，服从社区矫正机构的管理。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “laws and administrative regulations”, “legal-document obligations”, “supervision management rules” and “management of community correction institutions”.

## Boundaries proved by the model

- **Article 23**: four-way conjunction of obligations.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Obligations under legal documents”**: scope.
2. **“Supervision management rules on reporting, visitors, going out, moving, medical parole”**: specific rules.
3. **“Management of community correction institutions”**: content.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 23 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.SubjectObligations` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.SubjectObligations.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
