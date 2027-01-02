# Guardianship responsibility for minor subjects: Community Corrections Law Art. 53

[中文](../../../topics/procedural/community-corrections-guardian-duties.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/GuardianDuties.lean) · [Mapping](../../mapping/procedural/community-corrections-guardian-duties.md)

Article 53 of the Community Corrections Law provides: 未成年社区矫正对象的监护人应当履行监护责任，承担抚养、管教等义务。监护人怠于履行监护职责的，社区矫正机构应当督促、教育其履行监护责任。监护人拒不履行监护职责的，通知有关部门依法作出处理。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “guardianship responsibility”, “support and discipline obligations”, “neglect”, “urge and educate”, “refusal” and “relevant departments handling according to law”.

## Boundaries proved by the model

- **Article 53 para. 1**: guardian ∧ fulfills guardianship ∧ undertakes support and discipline.
- **Article 53 para. 2 sentence 1**: neglect ∧ urges and educates.
- **Article 53 para. 2 sentence 2**: refusal ∧ notifies departments for handling.

## Examples and boundaries

- Conjunction structure: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Guardianship responsibility” and “support/discipline obligations”**: interaction with Civil Code guardianship.
2. **“Neglect” and “refusal”**: distinguishing standards.
3. **“Relevant departments handling according to law”**: departments and measures.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 53 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.GuardianDuties` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.GuardianDuties.lean --check-downstream` generated 22 candidates (22 valid, 0 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
