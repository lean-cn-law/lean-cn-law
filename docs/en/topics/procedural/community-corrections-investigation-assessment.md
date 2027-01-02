# Investigation and assessment, and assistance obligation: Community Corrections Law Art. 18

[中文](../../../topics/procedural/community-corrections-investigation-assessment.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/InvestigationAssessment.lean) · [Mapping](../../mapping/procedural/community-corrections-investigation-assessment.md)

Article 18 of the Community Corrections Law provides: 社区矫正决定机关根据需要，可以委托社区矫正机构或者有关社会组织对被告人或者罪犯的社会危险性和对所居住社区的影响，进行调查评估，提出意见，供决定社区矫正时参考。居民委员会、村民委员会等组织应当提供必要的协助。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment and implementation of “community correction decision authority”, “community correction institution or relevant social organization”, “social danger and impact on the community” and “necessary assistance”.

## Boundaries proved by the model

- **Article 18 sentence 1 (entrusted investigation)**: as needed ∧ entrusts institution/social organization ∧ investigates social danger and community impact → requirement satisfied.
- **Article 18 sentence 2 (assistance obligation)**: residents' committee, villagers' committee or other organization → shall provide necessary assistance.

## Examples and boundaries

- Sentence 1 three-way conjunction; sentence 2 single-condition applicability.

## Questions for legal review

1. **“As needed”**: the discretionary standard.
2. **“Community correction institution or relevant social organization”**: scope.
3. **“Social danger and impact on the community”**: content of assessment.
4. **“Necessary assistance”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 18 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.InvestigationAssessment` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.InvestigationAssessment.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
