# Commendation and reward: Community Corrections Law Art. 7

[中文](../../../topics/procedural/community-corrections-commendation.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/Commendation.lean) · [Mapping](../../mapping/procedural/community-corrections-commendation.md)

Article 7 of the Community Corrections Law provides: 对在社区矫正工作中做出突出贡献的组织、个人，按照国家有关规定给予表彰、奖励。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “outstanding contribution”, “organization or individual”, “under relevant State regulations” and “commendation and reward”.

## Boundaries proved by the model

- **Article 7**: outstanding contribution ∧ organization/individual ∧ commended/rewarded under State regulations.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Outstanding contribution”**: standards.
2. **“Under relevant State regulations”**: basis.
3. **“Commendation and reward”**: types.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 7 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.Commendation` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.Commendation.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
