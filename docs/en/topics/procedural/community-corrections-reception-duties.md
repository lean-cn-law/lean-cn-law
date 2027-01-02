# Reception, verification and announcement duties: Community Corrections Law Art. 22

[中文](../../../topics/procedural/community-corrections-reception-duties.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/ReceptionDuties.lean) · [Mapping](../../mapping/procedural/community-corrections-reception-duties.md)

Article 22 of the Community Corrections Law provides: 社区矫正机构应当依法接收社区矫正对象，核对法律文书、核实身份、办理接收登记、建立档案，并宣告社区矫正对象的犯罪事实、执行社区矫正的期限以及应当遵守的规定。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “lawful reception”, “legal documents”, “identity”, “reception registration”, “archives”, “criminal facts”, “term of community correction” and “rules to be observed”.

## Boundaries proved by the model

- **Article 22 (reception, verification and filing)**: six-way conjunction.
- **Article 22 (announcement content)**: three-way conjunction.

## Examples and boundaries

- Six-way and three-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Lawfully receiving community correction subjects”**: conditions.
2. **“Check legal documents, verify identity, handle registration, establish archives”**: specific requirements.
3. **“Announce criminal facts, term and rules to be observed”**: manner and effect.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 22 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ReceptionDuties` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ReceptionDuties.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
