# Death report and notification: Community Corrections Law Art. 51

[中文](../../../topics/procedural/community-corrections-death-report.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/DeathReport.lean) · [Mapping](../../mapping/procedural/community-corrections-death-report.md)

Article 51 of the Community Corrections Law provides: 社区矫正对象在社区矫正期间死亡的，其监护人、家庭成员应当及时向社区矫正机构报告。社区矫正机构应当及时通知社区矫正决定机关、所在地的人民检察院、公安机关。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “death during community correction”, “promptly” and “decision authority, local procuratorate and public security organ”.

## Boundaries proved by the model

- **Article 51 sentence 1**: dies during correction ∧ guardian/family timely reports.
- **Article 51 sentence 2**: dies during correction ∧ institution timely notifies authorities.

## Examples and boundaries

- Two-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Promptly”**: time limit.
2. **“Guardian and family members”**: scope and order.
3. **“Local people's procuratorate”**: level.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 51 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.DeathReport` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.DeathReport.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
