# Term of public surveillance, prohibition orders and community correction: Criminal Law Art. 38

[中文](../../../topics/criminal/criminal-public-surveillance-order.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PublicSurveillanceOrderCrime.lean) · [Mapping](../../mapping/criminal/criminal-public-surveillance-order.md)

Article 38 of the Criminal Law provides: the term of public surveillance is three months or more but two years or less. When sentencing to public surveillance, the court may, in the light of the circumstances of the crime, concurrently prohibit the offender during the execution period from engaging in specified activities, entering specified areas or places, or contacting specified persons. Public surveillance offenders are subject to community correction according to law. Violation of a prohibition order under paragraph 2 is punished by the public security organ under the Public Security Administration Punishments Law.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 38; supporting source is Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “in light of the circumstances of the crime”, “specified activities, areas or places, or persons” and “violation of a prohibition order under paragraph 2”; division of duties among executing authorities; specific linkage with the Public Security Administration Punishments Law.

## Boundaries proved by the model

- **Article 38 para. 1 (term)**: 3 to 24 months (three months or more to two years or less, inclusive).
- **Article 38 para. 2 (prohibition order)**: sentenced to public surveillance ∧ in light of crime circumstances → may concurrently prohibit specified activities, areas/places, or persons.
- **Article 38 para. 3 (community correction)**: offender sentenced to public surveillance → community correction according to law.
- **Article 38 para. 4 (violation penalty)**: violates a para. 2 prohibition order → punished by the public security organ under the Public Security Administration Punishments Law.

## Examples and boundaries

- Term bounds: 2 months negated, 3 and 24 established, 25 negated.
- Para. 2 two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.

## Questions for legal review

1. **“In light of the circumstances of the crime”**: the standard for prohibition orders.
2. **Content and duration of prohibitions**: scope.
3. **“Violation of a prohibition order under paragraph 2”**: assessment and linkage to public security punishment.
4. **Implementation of community correction**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 38 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicSurveillanceOrderCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicSurveillanceOrderCrime.lean --check-downstream` generated 23 candidates (23 valid, 0 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
