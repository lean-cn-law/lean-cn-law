# Conditions and limits of commutation of punishment: Criminal Law Art. 78

[中文](../../../topics/criminal/criminal-commutation-conditions.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/CommutationConditionsCrime.lean) · [Mapping](../../mapping/criminal/criminal-commutation-conditions.md)

Article 78 of the Criminal Law provides: an offender sentenced to public surveillance, criminal detention, fixed-term imprisonment or life imprisonment who, during execution, conscientiously observes prison regulations, accepts education and reform, and truly repents or performs meritorious service may have the punishment commuted; if the offender performs one of the following major meritorious services, the punishment shall be commuted: (1) preventing another person's major criminal activity; (2) reporting major criminal activity inside or outside prison, verified as true; (3) making inventions or major technological innovations; (4) sacrificing oneself to save others in daily production or life; (5) outstanding performance in resisting natural disasters or eliminating major accidents; (6) other major contributions to the State and society. After commutation, the term actually served shall not be less than: (1) for public surveillance, criminal detention or fixed-term imprisonment, one half of the original term; (2) for life imprisonment, thirteen years; (3) for a death sentence with reprieve whose commutation is restricted under Article 50(2), where reduced to life imprisonment upon expiry of the reprieve, twenty-five years; where reduced to twenty-five years of fixed-term imprisonment, twenty years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 78.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “conscientiously observes prison regulations and accepts education and reform”, “true repentance”, “meritorious service” and “major meritorious service”; conditions for restricted commutation under Article 50(2); recommendation and ruling procedure (Article 79).

## Boundaries proved by the model

- **Article 78 para. 1 (may commute)**: sentenced to listed punishments ∧ during execution ∧ observes rules and accepts education ∧ (true repentance or meritorious service) → may commute.
- **Article 78 para. 1 (shall commute)**: sentenced to listed punishments ∧ during execution ∧ one of major meritorious services → shall commute.
- **Article 78 para. 1 (six major meritorious services)**: any one of items (1)–(6) → major meritorious service.
- **Article 78 para. 2 item (1)**: 2 × actual served ≥ original term (not less than one half).
- **Article 78 para. 2 item (2)**: actual served ≥ 13 × 12 months (thirteen years).
- **Article 78 para. 2 item (3)**: reduced to life → ≥ 25 × 12 months (twenty-five years); reduced to 25-year term → ≥ 20 × 12 months (twenty years).

## Examples and boundaries

- One half: original 120 months — 59 actual negated, 60 and 61 established; original 121 months — 60 actual negated.
- Thirteen years: 155 months negated, 156 months (13 × 12) established.
- Twenty-five years: 299 negated, 300 (25 × 12) established; twenty years: 239 negated, 240 (20 × 12) established.
- Six-item disjunction: any item established → established; all six negated → negated; an undetermined item with none established → undetermined.

## Questions for legal review

1. **“Conscientiously observes prison regulations, accepts education and reform” and “true repentance”**: assessment standards.
2. **“Meritorious service” and “major meritorious service”**: assessment standards and interpretation of the six items.
3. **“Restricted commutation”**: interaction with Article 50(2).
4. **Extent of and intervals between commutations**: judicial interpretation level, left to review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 78 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CommutationConditionsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CommutationConditionsCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
