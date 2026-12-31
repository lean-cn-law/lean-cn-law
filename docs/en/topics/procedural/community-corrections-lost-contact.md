# Search upon loss of contact, cooperation and follow-up handling: Community Corrections Law Art. 30

[中文](../../../topics/procedural/community-corrections-lost-contact.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/LostContact.lean) · [Mapping](../../mapping/procedural/community-corrections-lost-contact.md)

Article 30 of the Community Corrections Law provides: 社区矫正对象失去联系的，社区矫正机构应当立即组织查找，公安机关等有关单位和人员应当予以配合协助。查找到社区矫正对象后，应当区别情形依法作出处理。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “loss of contact”, “immediately organizes search”, “relevant units and persons” and “handling according to circumstances and law”.

## Boundaries proved by the model

- **Article 30 sentence 1 (search)**: loses contact ∧ immediately organizes search.
- **Article 30 sentence 1 (cooperation)**: loses contact ∧ relevant units and persons cooperate.
- **Article 30 sentence 2 (handling)**: finds subject ∧ handles according to circumstances and law.

## Examples and boundaries

- All three groups are two-way conjunctions.

## Questions for legal review

1. **“Loss of contact”**: assessment.
2. **“Handling according to circumstances and law”**: methods.
3. **“Relevant units and persons”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 30 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LostContact` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LostContact.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
