# Stopping ongoing violations and notifying public security: Community Corrections Law Art. 31

[中文](../../../topics/procedural/community-corrections-stop-and-notify.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/StopAndNotify.lean) · [Mapping](../../mapping/procedural/community-corrections-stop-and-notify.md)

Article 31 of the Community Corrections Law provides: 社区矫正机构发现社区矫正对象正在实施违反监督管理规定的行为或者违反人民法院禁止令等违法行为的，应当立即制止；制止无效的，应当立即通知公安机关到场处置。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “violation of supervision and management rules”, “violation of court prohibition order”, “immediate stop”, “ineffective stop” and “come and handle”.

## Boundaries proved by the model

- **Article 31 sentence 1**: discovers ongoing violation ∧ immediately stops.
- **Article 31 sentence 2**: stop ineffective ∧ immediately notifies public security organ to handle.

## Examples and boundaries

- Two-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Violation of supervision and management rules”**: scope.
2. **“Violation of court prohibition order”**: scope.
3. **“Immediately”**: time limit.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 31 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.StopAndNotify` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.StopAndNotify.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
