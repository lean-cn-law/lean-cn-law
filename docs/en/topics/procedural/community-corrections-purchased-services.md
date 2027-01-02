# Purchasing social services, project entrustment and cross-regional exchange: Community Corrections Law Art. 40

[中文](../../../topics/procedural/community-corrections-purchased-services.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/PurchasedServices.lean) · [Mapping](../../mapping/procedural/community-corrections-purchased-services.md)

Article 40 of the Community Corrections Law provides: 社区矫正机构可以通过公开择优购买社区矫正社会工作服务或者其他社会服务，为社区矫正对象在教育、心理辅导、职业技能培训、社会关系改善等方面提供必要的帮扶。社区矫正机构也可以通过项目委托社会组织等方式开展上述帮扶活动。国家鼓励有经验和资源的社会组织跨地区开展帮扶交流和示范活动。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “open competitive purchase”, “social work or other social services”, “project entrustment”, “experienced and resourced social organizations” and “cross-regional”.

## Boundaries proved by the model

- **Article 40 para. 1**: open competitive purchase ∧ assistance in education, psychology, vocational training, social relations.
- **Article 40 para. 2 sentence 1**: project entrustment ∧ carries out assistance.
- **Article 40 para. 2 sentence 2**: State encourages experienced/resourced social organizations ∧ cross-regional exchange and demonstration.

## Examples and boundaries

- Two-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Open competitive purchase”**: procedure.
2. **“Project entrustment”**: forms.
3. **“Exchange and demonstration activities”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 40 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.PurchasedServices` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.PurchasedServices.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
