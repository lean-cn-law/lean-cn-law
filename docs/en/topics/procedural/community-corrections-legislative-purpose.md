# Legislative purpose: Community Corrections Law Art. 1

[中文](../../../topics/procedural/community-corrections-legislative-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/LegislativePurpose.lean) · [Mapping](../../mapping/procedural/community-corrections-legislative-purpose.md)

Article 1 of the Community Corrections Law provides: 为了推进和规范社区矫正工作，保障刑事判决、刑事裁定和暂予监外执行决定的正确执行，提高教育矫正质量，促进社区矫正对象顺利融入社会，预防和减少犯罪，根据宪法，制定本法。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of the five legislative purposes.

## Boundaries proved by the model

- **Article 1**: advances/standardizes work ∧ ensures correct execution ∧ improves quality ∧ promotes reintegration ∧ prevents/reduces crime.

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Quality of education and correction”**: standards.
2. **“Smooth reintegration”**: measurement.
3. **“Advancing and standardizing”**: interaction with later chapters.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 1 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LegislativePurpose` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LegislativePurpose.lean --check-downstream` generated 17 candidates (17 valid, 0 invalid), killed 17/17 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
