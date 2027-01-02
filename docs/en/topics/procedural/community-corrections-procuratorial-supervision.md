# Procuratorial corrective opinions, suggestions and written reply: Community Corrections Law Art. 62

[中文](../../../topics/procedural/community-corrections-procuratorial-supervision.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/ProcuratorialSupervision.lean) · [Mapping](../../mapping/procedural/community-corrections-procuratorial-supervision.md)

Article 62 of the Community Corrections Law provides: 人民检察院发现社区矫正工作违反法律规定的，应当依法提出纠正意见、检察建议。有关单位应当将采纳纠正意见、检察建议的情况书面回复人民检察院，没有采纳的应当说明理由。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “violation of law”, “corrective opinions/suggestions”, “adoption”, “written reply” and “reasons”.

## Boundaries proved by the model

- **Article 62 sentence 1**: procuratorate finds violation ∧ proposes opinions/suggestions.
- **Article 62 sentence 2**: relevant unit receives opinions ∧ replies in writing on adoption ∧ explains reasons if not adopted.

## Examples and boundaries

- Two-way and three-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Corrective opinions and procuratorial suggestions”**: form and effect.
2. **“Adoption”**: content of reply.
3. **“Reasons if not adopted”**: review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 62 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ProcuratorialSupervision` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ProcuratorialSupervision.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
