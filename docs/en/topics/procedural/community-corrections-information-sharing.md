# Informatization and information sharing: Community Corrections Law Art. 5

[中文](../../../topics/procedural/community-corrections-information-sharing.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/InformationSharing.lean) · [Mapping](../../mapping/procedural/community-corrections-information-sharing.md)

Article 5 of the Community Corrections Law provides: 国家支持社区矫正机构提高信息化水平，运用现代信息技术开展监督管理和教育帮扶。社区矫正工作相关部门之间依法进行信息共享。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “State support”, “informatization level”, “modern information technology”, “relevant departments” and “sharing information according to law”.

## Boundaries proved by the model

- **Article 5 sentence 1**: State supports ∧ improves informatization level ∧ uses modern information technology.
- **Article 5 sentence 2**: relevant departments ∧ share information according to law.

## Examples and boundaries

- Three-way and two-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Informatization level”**: standards.
2. **“Modern information technology”**: scope.
3. **“Information sharing”**: scope and interaction with personal information protection.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 5 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.InformationSharing` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.InformationSharing.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
