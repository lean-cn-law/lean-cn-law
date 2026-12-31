# Continuation of minor rules after turning 18 during correction: Community Corrections Law Art. 58

[中文](../../../topics/procedural/community-corrections-age-eighteen-continuation.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/AgeEighteenContinuation.lean) · [Mapping](../../mapping/procedural/community-corrections-age-eighteen-continuation.md)

Article 58 of the Community Corrections Law provides: 未成年社区矫正对象在社区矫正期间年满十八周岁的，继续按照未成年人社区矫正有关规定执行。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: age calculation and specific “relevant provisions on minor community correction”.

## Boundaries proved by the model

- **Article 58**: turns 18 during community correction ∧ continues applying minor rules.
- **Article 58 (threshold)**: age ≥ 18 established; < 18 negated (edges 17/18).

## Examples and boundaries

- Age edges: 17 negated, 18 established.

## Questions for legal review

1. **“Turning 18 during community correction”**: calculation.
2. **“Relevant provisions on minor community correction”**: scope and continued application.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 58 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.AgeEighteenContinuation` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.AgeEighteenContinuation.lean --check-downstream` generated 11 candidates (11 valid, 0 invalid), killed 11/11 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
