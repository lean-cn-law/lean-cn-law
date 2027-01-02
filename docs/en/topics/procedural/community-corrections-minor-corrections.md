# Targeted correction measures for minor subjects: Community Corrections Law Art. 52

[中文](../../../topics/procedural/community-corrections-minor-corrections.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/MinorCorrections.lean) · [Mapping](../../mapping/procedural/community-corrections-minor-corrections.md)

Article 52 of the Community Corrections Law provides: 社区矫正机构应当根据未成年社区矫正对象的年龄、心理特点、发育需要、成长经历、犯罪原因、家庭监护教育条件等情况，采取针对性的矫正措施。社区矫正机构为未成年社区矫正对象确定矫正小组，应当吸收熟悉未成年人身心特点的人员参加。对未成年人的社区矫正，应当与成年人分别进行。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “minor subject”, “circumstances”, “targeted measures”, “persons familiar with minor characteristics” and “separate conduct”.

## Boundaries proved by the model

- **Article 52 para. 1**: based on minor circumstances ∧ adopts targeted correction measures.
- **Article 52 para. 2**: determines correction group ∧ includes persons familiar with minor characteristics.
- **Article 52 para. 3**: community correction for minors ∧ conducted separately from adults.

## Examples and boundaries

- Two-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Minor community correction subject”**: age and identification.
2. **“Targeted correction measures”**: content.
3. **“Separate conduct”**: form.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 52 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorCorrections` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorCorrections.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
