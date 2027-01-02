# Establishment, approval of institutions and entrustment to judicial offices: Community Corrections Law Art. 9

[中文](../../../topics/procedural/community-corrections-institution-setup.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/InstitutionSetup.lean) · [Mapping](../../mapping/procedural/community-corrections-institution-setup.md)

Article 9 of the Community Corrections Law provides: 县级以上地方人民政府根据需要设置社区矫正机构，负责社区矫正工作的具体实施。社区矫正机构的设置和撤销，由县级以上地方人民政府司法行政部门提出意见，按照规定的权限和程序审批。司法所根据社区矫正机构的委托，承担社区矫正相关工作。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “local governments at or above county level”, “as needed”, “community correction institution”, “prescribed authority and procedures”, “judicial office” and “entrustment”.

## Boundaries proved by the model

- **Article 9 para. 1 sentence 1**: local government at/above county level as needed ∧ establishes institution ∧ responsible for implementation.
- **Article 9 para. 1 sentence 2**: justice administration department proposes opinion ∧ approved under prescribed authority and procedure.
- **Article 9 para. 2**: judicial office ∧ entrusted by institution ∧ undertakes related work.

## Examples and boundaries

- Each group is a conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“As needed”**: discretion.
2. **“Prescribed authority and procedures”**: basis.
3. **“Entrustment”**: form and liability.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 9 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.InstitutionSetup` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.InstitutionSetup.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
