# Obligations of community correction subjects and protection of rights: Community Corrections Law Art. 4

[中文](../../../topics/procedural/community-corrections-rights-and-obligations.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/RightsAndObligations.lean) · [Mapping](../../mapping/procedural/community-corrections-rights-and-obligations.md)

Article 4 of the Community Corrections Law provides: 社区矫正对象应当依法接受社区矫正，服从监督管理。社区矫正工作应当依法进行，尊重和保障人权。社区矫正对象依法享有的人身权利、财产权利和其他权利不受侵犯，在就业、就学和享受社会保障等方面不受歧视。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “community correction subject”, “accepting community correction according to law”, “obeying supervision”, “conducted according to law”, “respecting and protecting human rights” and “discrimination”; the declaratory principle that personal, property and other rights are not infringed.

## Boundaries proved by the model

- **Article 4 para. 1 (obligations)**: accepts community correction according to law ∧ obeys supervision → obligation satisfied.
- **Article 4 para. 2 sentence 1 (work requirements)**: work conducted according to law ∧ respects and protects human rights → requirement satisfied.
- **Article 4 para. 2 sentence 2 (non-discrimination)**: subject ∧ in employment, education or social security ∧ not discriminated → non-discrimination satisfied.

## Examples and boundaries

- Conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Accepting community correction according to law” and “obeying supervision”**: assessment.
2. **“Respecting and protecting human rights”**: specific requirements.
3. **“Not discriminated against in employment, education or social security”**: scope and remedies.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 4 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.RightsAndObligations` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.RightsAndObligations.lean --check-downstream` generated 22 candidates (22 valid, 0 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
