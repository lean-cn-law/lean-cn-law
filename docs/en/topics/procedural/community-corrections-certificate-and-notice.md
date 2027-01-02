# Certificate of release and notification: Community Corrections Law Art. 44

[中文](../../../topics/procedural/community-corrections-certificate-and-notice.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/CertificateAndNotice.lean) · [Mapping](../../mapping/procedural/community-corrections-certificate-and-notice.md)

Article 44 of the Community Corrections Law provides: 社区矫正对象矫正期满或者被赦免的，社区矫正机构应当向社区矫正对象发放解除社区矫正证明书，并通知社区矫正决定机关、所在地的人民检察院、公安机关。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “term expires or pardoned”, “certificate of release”, “decision authority, local procuratorate and public security organ”.

## Boundaries proved by the model

- **Article 44 (certificate)**: term expires or pardoned ∧ issues certificate.
- **Article 44 (notification)**: term expires or pardoned ∧ notifies authorities.

## Examples and boundaries

- Two-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Term expires or pardoned”**: assessment.
2. **“Certificate of release”**: form.
3. **“Local people's procuratorate”**: level.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 44 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CertificateAndNotice` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CertificateAndNotice.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
