# Assistance by mass organizations and participation by other social organizations: Community Corrections Law Art. 56

[中文](../../../topics/procedural/community-corrections-minor-organizations.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/MinorOrganizations.lean) · [Mapping](../../mapping/procedural/community-corrections-minor-organizations.md)

Article 56 of the Community Corrections Law provides: 共产主义青年团、妇女联合会、未成年人保护组织应当依法协助社区矫正机构做好未成年人社区矫正工作。国家鼓励其他未成年人相关社会组织参与未成年人社区矫正工作，依法给予政策支持。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of the listed organizations, “minor-related social organizations” and “policy support”.

## Boundaries proved by the model

- **Article 56 para. 1**: mass organizations ∧ assists according to law ∧ does minor community correction work.
- **Article 56 para. 2**: State encourages social organizations ∧ participates ∧ gives policy support according to law.

## Examples and boundaries

- Three-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Minors' protection organizations”**: scope.
2. **“Policy support”**: content.
3. **“Other minor-related social organizations”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 56 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorOrganizations` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorOrganizations.lean --check-downstream` generated 20 candidates (20 valid, 0 invalid), killed 20/20 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
