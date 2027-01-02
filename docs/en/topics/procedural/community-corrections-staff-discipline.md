# Discipline requirements for community correction staff: Community Corrections Law Art. 14

[中文](../../../topics/procedural/community-corrections-staff-discipline.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/StaffDiscipline.lean) · [Mapping](../../mapping/procedural/community-corrections-staff-discipline.md)

Article 14 of the Community Corrections Law provides: 社区矫正机构工作人员应当严格遵守宪法和法律，忠于职守，严守纪律，清正廉洁。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “Constitution and laws”, “faithful to duties”, “strictly observing discipline” and “honest and clean”.

## Boundaries proved by the model

- **Article 14**: four-way conjunction of discipline requirements.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Faithful to duties”, “strictly observing discipline”, “honest and clean”**: specific requirements.
2. **“Constitution and laws”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 14 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.StaffDiscipline` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.StaffDiscipline.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
