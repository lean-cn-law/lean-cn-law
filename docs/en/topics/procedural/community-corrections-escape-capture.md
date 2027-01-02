# Pursuit and assistance for escaping subjects: Community Corrections Law Art. 50

[中文](../../../topics/procedural/community-corrections-escape-capture.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/EscapeCapture.lean) · [Mapping](../../mapping/procedural/community-corrections-escape-capture.md)

Article 50 of the Community Corrections Law provides: 被裁定撤销缓刑、假释和被决定收监执行的社区矫正对象逃跑的，由公安机关追捕，社区矫正机构、有关单位和个人予以协助。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “revocation of suspension or parole”, “re-incarceration”, “escape” and “pursuit”.

## Boundaries proved by the model

- **Article 50 (pursuit)**: subject escapes ∧ public security organ pursues.
- **Article 50 (assistance)**: subject escapes ∧ institution, relevant units/persons assist.

## Examples and boundaries

- Two-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Escape”**: assessment.
2. **“Pursuit”**: procedure.
3. **“Relevant units and individuals assisting”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 50 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EscapeCapture` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EscapeCapture.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
