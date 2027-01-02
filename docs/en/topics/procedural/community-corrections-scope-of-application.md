# Subjects of community correction and scope of this Law: Community Corrections Law Art. 2

[中文](../../../topics/procedural/community-corrections-scope-of-application.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/ScopeOfApplication.lean) · [Mapping](../../mapping/procedural/community-corrections-scope-of-application.md)

Article 2 of the Community Corrections Law provides: 对被判处管制、宣告缓刑、假释和暂予监外执行的罪犯，依法实行社区矫正。对社区矫正对象的监督管理、教育帮扶等活动，适用本法。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections/Execution` and `RevocationReview` modules; no duplication.
- Not covered: the assessment and implementation of “offenders sentenced to public surveillance, suspended sentences, parole or temporary execution outside prison”, “community correction subjects” and “supervision, education or assistance activities”.

## Boundaries proved by the model

- **Article 2 para. 1 (four categories)**: sentenced to public surveillance ∨ suspension ∨ parole ∨ temporary execution outside prison → community correction according to law.
- **Article 2 para. 2 (scope of this Law)**: community correction subject ∧ supervision, education or assistance activities → this Law applies.

## Examples and boundaries

- Para. 1 four-way disjunction: any one established → established; all four negated → negated; an undetermined element with none established → undetermined.
- Para. 2 two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.

## Questions for legal review

1. **“Offenders sentenced to public surveillance, suspended sentences, parole or temporary execution outside prison”**: the assessment of the four categories.
2. **“Community correction subjects”**: interaction with Articles 38, 76 and 85 of the Criminal Law.
3. **“Supervision, education or assistance activities”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 2 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ScopeOfApplication` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ScopeOfApplication.lean --check-downstream` generated 20 candidates (20 valid, 0 invalid), killed 20/20 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
