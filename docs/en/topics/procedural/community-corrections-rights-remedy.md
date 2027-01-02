# Protection of lawful rights and complaints: Community Corrections Law Art. 34

[中文](../../../topics/procedural/community-corrections-rights-remedy.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/RightsRemedy.lean) · [Mapping](../../mapping/procedural/community-corrections-rights-remedy.md)

Article 34 of the Community Corrections Law provides: 开展社区矫正工作，应当保障社区矫正对象的合法权益。社区矫正的措施和方法应当避免对社区矫正对象的正常工作和生活造成不必要的影响；非依法律规定，不得限制或者变相限制社区矫正对象的人身自由。社区矫正对象认为其合法权益受到侵害的，有权向人民检察院或者有关机关申诉、控告和检举。受理机关应当及时办理，并将办理结果告知申诉人、控告人和检举人。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “lawful rights”, “unnecessary”, “according to law”, “disguised restriction of liberty”, “believes rights infringed” and “prompt handling”.

## Boundaries proved by the model

- **Article 34 para. 1**: protects rights ∧ avoids unnecessary impact ∧ no liberty restriction without law.
- **Article 34 para. 2 (complaint right)**: believes rights infringed ∧ complains to procuratorate or authority.
- **Article 34 para. 2 (handling and notice)**: handles timely ∧ informs result.

## Examples and boundaries

- Each group is a conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Lawful rights” and “unnecessary”**: standards.
2. **“Disguised restriction of liberty”**: assessment.
3. **“Relevant authority” and “prompt handling”**: scope and time limit.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 34 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.RightsRemedy` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.RightsRemedy.lean --check-downstream` generated 22 candidates (22 valid, 0 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
