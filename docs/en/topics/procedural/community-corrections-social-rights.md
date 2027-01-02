# Social assistance, social insurance, legal aid and assistance duty: Community Corrections Law Art. 43

[中文](../../../topics/procedural/community-corrections-social-rights.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/SocialRights.lean) · [Mapping](../../mapping/procedural/community-corrections-social-rights.md)

Article 43 of the Community Corrections Law provides: 社区矫正对象可以按照国家有关规定申请社会救助、参加社会保险、获得法律援助，社区矫正机构应当给予必要的协助。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “relevant State regulations”, “social assistance”, “social insurance”, “legal aid” and “necessary assistance”.

## Boundaries proved by the model

- **Article 43 (rights matters)**: according to regulations ∧ social assistance ∧ social insurance ∧ legal aid.
- **Article 43 (institution assistance)**: subject exercises rights ∧ institution gives necessary assistance.

## Examples and boundaries

- Four-way and two-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“According to relevant State regulations”**: basis.
2. **“Social assistance, social insurance, legal aid”**: interaction with specific systems.
3. **“Necessary assistance”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 43 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.SocialRights` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.SocialRights.lean --check-downstream` generated 20 candidates (20 valid, 0 invalid), killed 20/20 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
