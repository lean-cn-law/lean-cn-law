# Confidentiality of minors' identity and archive information: Community Corrections Law Art. 54

[中文](../../../topics/procedural/community-corrections-minor-confidentiality.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/MinorConfidentiality.lean) · [Mapping](../../mapping/procedural/community-corrections-minor-confidentiality.md)

Article 54 of the Community Corrections Law provides: 社区矫正机构工作人员和其他依法参与社区矫正工作的人员对履行职责过程中获得的未成年人身份信息应当予以保密。除司法机关办案需要或者有关单位根据国家规定查询外，未成年社区矫正对象的档案信息不得提供给任何单位或者个人。依法进行查询的单位，应当对获得的信息予以保密。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “minor identity information”, “judicial case need”, “query under State regulations”, “archive information” and “lawfully querying unit”.

## Boundaries proved by the model

- **Article 54 para. 1**: staff/participant ∧ obtains identity info ∧ keeps confidential.
- **Article 54 para. 2 (exception)**: archive info ∧ judicial case need or authorized query.
- **Article 54 para. 2 (prohibition)**: archive info ∧ no exception.
- **Article 54 para. 2 (querying unit)**: lawfully querying unit ∧ keeps information confidential.

## Examples and boundaries

- Each group is a conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Minor identity information”**: scope.
2. **“Judicial case need”**: assessment.
3. **“Query by relevant units under State regulations”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 54 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorConfidentiality` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorConfidentiality.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
