# Penalties for violating supervision rules and revocation/re-incarceration handling: Community Corrections Law Art. 59

[中文](../../../topics/procedural/community-corrections-violation-sanctions.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/ViolationSanctions.lean) · [Mapping](../../mapping/procedural/community-corrections-violation-sanctions.md)

Article 59 of the Community Corrections Law provides: 社区矫正对象在社区矫正期间有违反监督管理规定行为的，由公安机关依照《中华人民共和国治安管理处罚法》的规定给予处罚；具有撤销缓刑、假释或者暂予监外执行收监情形的，应当依法作出处理。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “violation of supervision rules”, “Public Security Administration Punishments Law”, “revocation or re-incarceration circumstances” and “handling according to law”.

## Boundaries proved by the model

- **Article 59 sentence 1**: violates supervision rules ∧ public security organ penalizes under the law.
- **Article 59 sentence 2**: has revocation/re-incarceration circumstances ∧ handles according to law.

## Examples and boundaries

- Two-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Violation of supervision rules”**: scope.
2. **“Revocation or temporary execution re-incarceration circumstances”**: interaction with Articles 46-48.
3. **“Handling according to law”**: procedure.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 59 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ViolationSanctions` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ViolationSanctions.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
