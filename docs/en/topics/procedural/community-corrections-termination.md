# Termination of community correction: Community Corrections Law Art. 45

[中文](../../../topics/procedural/community-corrections-termination.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/Termination.lean) · [Mapping](../../mapping/procedural/community-corrections-termination.md)

Article 45 of the Community Corrections Law provides: 社区矫正对象被裁定撤销缓刑、假释，被决定收监执行，或者社区矫正对象死亡的，社区矫正终止。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “revocation of suspension or parole”, “re-incarceration” and “death”.

## Boundaries proved by the model

- **Article 45**: revocation of suspension/parole ∨ decided re-incarceration ∨ death → termination ground satisfied.

## Examples and boundaries

- Three-way disjunction: any one established → established; all three negated → negated; an undetermined element with none established → undetermined.

## Questions for legal review

1. **“Revocation of suspension or parole”**: interaction with Articles 46-48 of this Law.
2. **“Re-incarceration”**: scope.
3. **“Death”**: assessment and procedure.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 45 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.Termination` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.Termination.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
