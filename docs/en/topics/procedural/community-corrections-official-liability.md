# Misconduct of staff and other State functionaries, disciplinary action and criminal liability: Community Corrections Law Art. 61

[中文](../../../topics/procedural/community-corrections-official-liability.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/OfficialLiability.lean) · [Mapping](../../mapping/procedural/community-corrections-official-liability.md)

Article 61 of the Community Corrections Law provides: 社区矫正机构工作人员和其他国家工作人员有下列行为之一的，应当给予处分；构成犯罪的，依法追究刑事责任：（一）利用职务或者工作便利索取、收受贿赂的；（二）不履行法定职责的；（三）体罚、虐待社区矫正对象，或者违反法律规定限制或者变相限制社区矫正对象的人身自由的；（四）泄露社区矫正工作秘密或者其他依法应当保密的信息的；（五）对依法申诉、控告或者检举的社区矫正对象进行打击报复的；（六）有其他违纪违法行为的。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of the listed acts.

## Boundaries proved by the model

- **Article 61 (disciplinary)**: staff/State functionary ∧ listed act ∧ disciplinary action.
- **Article 61 (criminal liability)**: staff/State functionary ∧ listed act ∧ constitutes crime ∧ criminal liability pursued.
- **Article 61 (listed acts)**: disjunction of acts (1)–(6).

## Examples and boundaries

- Listed acts are a disjunction; disciplinary and criminal liability are conjunctions.

## Questions for legal review

1. **“Other State functionaries”**: scope.
2. **“Other disciplinary or illegal acts”**: catch-all scope.
3. **“Disciplinary action”**: types and procedure.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 61 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.OfficialLiability` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.OfficialLiability.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
