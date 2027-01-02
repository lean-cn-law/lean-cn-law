# Residents' and villagers' committees guiding volunteers and community residents: Community Corrections Law Art. 38

[中文](../../../topics/procedural/community-corrections-community-support.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/CommunitySupport.lean) · [Mapping](../../mapping/procedural/community-corrections-community-support.md)

Article 38 of the Community Corrections Law provides: 居民委员会、村民委员会可以引导志愿者和社区群众，利用社区资源，采取多种形式，对有特殊困难的社区矫正对象进行必要的教育帮扶。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “volunteers and community residents”, “community resources”, “various forms”, “subjects with special difficulties” and “necessary education and assistance”.

## Boundaries proved by the model

- **Article 38**: residents'/villagers' committee ∧ guides volunteers/community residents ∧ uses community resources ∧ various forms ∧ education/assistance to subjects with special difficulties.

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Special difficulties”**: standards.
2. **“Necessary education and assistance”**: forms.
3. **“Community resources”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 38 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CommunitySupport` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CommunitySupport.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
