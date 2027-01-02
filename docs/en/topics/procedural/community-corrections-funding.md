# Funding guarantee: Community Corrections Law Art. 6

[中文](../../../topics/procedural/community-corrections-funding.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/Funding.lean) · [Mapping](../../mapping/procedural/community-corrections-funding.md)

Article 6 of the Community Corrections Law provides: 各级人民政府应当将社区矫正经费列入本级政府预算。居民委员会、村民委员会和其他社会组织依法协助社区矫正机构开展工作所需的经费应当按照规定列入社区矫正机构本级政府预算。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “governments at each level”, “community correction funds”, “own-level government budget”, “assisting according to law” and “as provided”.

## Boundaries proved by the model

- **Article 6 para. 1**: government at each level ∧ includes funds in its budget → satisfied.
- **Article 6 para. 2**: residents'/villagers' committee or other social organization ∧ assists institution ∧ necessary funds listed in the institution's government budget → satisfied.

## Examples and boundaries

- Two-way and three-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Community correction funds”**: scope.
2. **“Own-level government budget”**: level.
3. **“As provided”**: basis.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 6 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.Funding` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.Funding.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
