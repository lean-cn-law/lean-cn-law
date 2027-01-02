# Venues and conditions for education and assistance, and people's organizations: Community Corrections Law Art. 35

[中文](../../../topics/procedural/community-corrections-education-support.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/EducationSupport.lean) · [Mapping](../../mapping/procedural/community-corrections-education-support.md)

Article 35 of the Community Corrections Law provides: 县级以上地方人民政府及其有关部门应当通过多种形式为教育帮扶社区矫正对象提供必要的场所和条件，组织动员社会力量参与教育帮扶工作。有关人民团体应当依法协助社区矫正机构做好教育帮扶工作。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “local governments at/above county level”, “various forms”, “necessary venues and conditions”, “social forces” and “relevant people's organizations”.

## Boundaries proved by the model

- **Article 35 para. 1**: government and departments ∧ provides venues and conditions ∧ mobilizes social forces.
- **Article 35 para. 2**: people's organization ∧ assists according to law ∧ does education and assistance work.

## Examples and boundaries

- Two three-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Various forms”**: forms.
2. **“Necessary venues and conditions”**: standards.
3. **“Relevant people's organizations”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 35 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EducationSupport` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EducationSupport.lean --check-downstream` generated 20 candidates (20 valid, 0 invalid), killed 20/20 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
