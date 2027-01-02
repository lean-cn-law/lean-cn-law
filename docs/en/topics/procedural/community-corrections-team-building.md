# Building the community correction workforce: Community Corrections Law Art. 16

[中文](../../../topics/procedural/community-corrections-team-building.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/TeamBuilding.lean) · [Mapping](../../mapping/procedural/community-corrections-team-building.md)

Article 16 of the Community Corrections Law provides: 国家推进高素质的社区矫正工作队伍建设。社区矫正机构应当加强对社区矫正工作人员的管理、监督、培训和职业保障，不断提高社区矫正工作的规范化、专业化水平。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “high quality”, “workforce building”, “management, supervision, training, occupational protection” and “standardization and professionalism”.

## Boundaries proved by the model

- **Article 16 sentence 1**: State promotes ∧ high quality ∧ workforce building.
- **Article 16 sentence 2**: strengthens management ∧ supervision ∧ training ∧ occupational protection ∧ improves standardization and professionalism.

## Examples and boundaries

- Three-way and five-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“High quality”**: standards.
2. **“Management, supervision, training, occupational protection”**: specific requirements.
3. **“Standardization and professionalism”**: measurement.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 16 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.TeamBuilding` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.TeamBuilding.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
