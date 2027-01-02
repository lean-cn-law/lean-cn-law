# Commencement date: Community Corrections Law Art. 63

[中文](../../../topics/procedural/community-corrections-effective-date.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/EffectiveDate.lean) · [Mapping](../../mapping/procedural/community-corrections-effective-date.md)

Article 63 of the Community Corrections Law provides: 本法自2020年7月1日起施行。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: transitional application and retroactivity.

## Boundaries proved by the model

- **Article 63**: valid date ≥ 2020-07-01 → established; < → negated; invalid → undetermined.

## Examples and boundaries

- Date edges: 2020-06-30 negated, 2020-07-01 established, 2026-12-31 established, 2020-02-30 undetermined.

## Questions for legal review

1. **“This Law comes into force on 1 July 2020”**: interaction with conduct before commencement.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 63 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EffectiveDate` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); invalid dates remain undetermined.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EffectiveDate.lean --check-downstream` generated 9 candidates (9 valid, 0 invalid), killed 9/9 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
