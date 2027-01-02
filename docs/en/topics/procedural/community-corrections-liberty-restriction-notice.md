# Notification of liberty-restricting measures: Community Corrections Law Art. 32

[中文](../../../topics/procedural/community-corrections-liberty-restriction-notice.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/LibertyRestrictionNotice.lean) · [Mapping](../../mapping/procedural/community-corrections-liberty-restriction-notice.md)

Article 32 of the Community Corrections Law provides: 社区矫正对象有被依法决定拘留、强制隔离戒毒、采取刑事强制措施等限制人身自由情形的，有关机关应当及时通知社区矫正机构。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “liberty-restricting measures”, “relevant authorities” and “promptly”.

## Boundaries proved by the model

- **Article 32**: subject has liberty-restricting measure ∧ relevant authorities promptly notify institution.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Liberty-restricting measures”**: scope.
2. **“Relevant authorities”**: scope.
3. **“Promptly”**: time limit.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 32 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LibertyRestrictionNotice` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LibertyRestrictionNotice.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
