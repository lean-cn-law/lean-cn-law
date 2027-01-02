# Commutation proposals, court deadline, service and copies: Community Corrections Law Art. 33

[中文](../../../topics/procedural/community-corrections-commutation-procedure.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/CommutationProcedure.lean) · [Mapping](../../mapping/procedural/community-corrections-commutation-procedure.md)

Article 33 of the Community Corrections Law provides: 社区矫正对象符合刑法规定的减刑条件的，社区矫正机构应当向社区矫正执行地的中级以上人民法院提出减刑建议，并将减刑建议书抄送同级人民检察院。人民法院应当在收到社区矫正机构的减刑建议书后三十日内作出裁定，并将裁定书送达社区矫正机构，同时抄送人民检察院、公安机关。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）; supporting Article 99 (within includes the boundary).
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “Criminal Law commutation conditions”, “intermediate or higher court at the execution place”, “same-level procuratorate” and “after receipt”.

## Boundaries proved by the model

- **Article 33 para. 1**: meets commutation conditions ∧ proposes to intermediate/higher court ∧ copies same-level procuratorate.
- **Article 33 para. 2 (deadline)**: rules within 30 days of receipt (including day 30).
- **Article 33 para. 2 (service/copy)**: makes ruling ∧ serves institution ∧ copies procuratorate and public security.

## Examples and boundaries

- Deadline edges: 29/30 satisfied, 31 negated.

## Questions for legal review

1. **“Commutation conditions in the Criminal Law”**: interaction with Article 78 of the Criminal Law.
2. **“After receipt”**: starting point.
3. **“Service” and “copy”**: form.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 33 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CommutationProcedure` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CommutationProcedure.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
