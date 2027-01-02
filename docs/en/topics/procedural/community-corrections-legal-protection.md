# Legal protection for persons engaged in community correction work: Community Corrections Law Art. 15

[中文](../../../topics/procedural/community-corrections-legal-protection.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/LegalProtection.lean) · [Mapping](../../mapping/procedural/community-corrections-legal-protection.md)

Article 15 of the Community Corrections Law provides: 社区矫正机构工作人员和其他参与社区矫正工作的人员依法开展社区矫正工作，受法律保护。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the content of “community correction staff”, “other participants”, “conducting work according to law” and “protected by law”.

## Boundaries proved by the model

- **Article 15 (scope of protected persons)**: staff ∨ other participants.
- **Article 15 (legal protection)**: within scope ∧ conducts work according to law.

## Examples and boundaries

- Scope is a disjunction; protection condition is a conjunction.

## Questions for legal review

1. **“Other persons participating in community correction work”**: scope.
2. **“Carrying out community correction work according to law”**: requirements.
3. **“Protected by law”**: content and remedies.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 15 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LegalProtection` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LegalProtection.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
