# Determining the place of execution: Community Corrections Law Art. 17

[中文](../../../topics/procedural/community-corrections-execution-place.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/ExecutionPlace.lean) · [Mapping](../../mapping/procedural/community-corrections-execution-place.md)

Article 17 of the Community Corrections Law provides: 社区矫正决定机关判处管制、宣告缓刑、裁定假释、决定或者批准暂予监外执行时应当确定社区矫正执行地。社区矫正执行地为社区矫正对象的居住地。社区矫正对象在多个地方居住的，可以确定经常居住地为执行地。社区矫正对象的居住地、经常居住地无法确定或者不适宜执行社区矫正的，社区矫正决定机关应当根据有利于社区矫正对象接受矫正、更好地融入社会的原则，确定执行地。本法所称社区矫正决定机关，是指依法判处管制、宣告缓刑、裁定假释、决定暂予监外执行的人民法院和依法批准暂予监外执行的监狱管理机关、公安机关。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “residence”, “habitual residence”, “living in multiple places”, “unsuitable”, “the principle of benefiting correction and reintegration”, “people's court”, “prison administration authority” and “public security authority”.

## Boundaries proved by the model

- **Article 17 para. 1**: conjunction of a four-way decision disjunction and the duty to determine the place.
- **Article 17 para. 2**: has residence ∨ (lives in multiple places ∧ has habitual residence) → eligibility.
- **Article 17 para. 3**: three-way conjunction when uncertain or unsuitable.
- **Article 17 para. 4**: court ∨ prison administration authority ∨ public security authority → decision authority.

## Examples and boundaries

- Para. 1: any of the four decisions with determination → established.
- Para. 2: residence → established; no residence but multiple places with habitual residence → established; otherwise negated.
- Para. 3 and 4: see theorems and edges.

## Questions for legal review

1. **“Residence” and “habitual residence”**: assessment standards.
2. **“Unsuitable for community correction”**: assessment.
3. **“The principle of benefiting correction and reintegration”**: application.
4. **Relationship of para. 4 with Articles 8 and 9**.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 17 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ExecutionPlace` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ExecutionPlace.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
