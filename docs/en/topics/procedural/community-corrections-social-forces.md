# Encouraging and supporting social forces: Community Corrections Law Art. 13

[中文](../../../topics/procedural/community-corrections-social-forces.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/SocialForces.lean) · [Mapping](../../mapping/procedural/community-corrections-social-forces.md)

Article 13 of the Community Corrections Law provides: 国家鼓励、支持企业事业单位、社会组织、志愿者等社会力量依法参与社区矫正工作。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “enterprises, public institutions, social organizations, volunteers and other social forces” and “participating in community correction according to law”.

## Boundaries proved by the model

- **Article 13**: State encourages and supports ∧ social force ∧ participates according to law → satisfied.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Social forces”**: scope.
2. **“Participating according to law”**: methods.
3. **“Encouraging and supporting”**: measures.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 13 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.SocialForces` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.SocialForces.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
