# Abandonment: elements and fixed-term bounds under Criminal Law Art. 261

[中文](../../../topics/criminal/criminal-abandonment.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AbandonmentCrime.lean) · [Mapping](../../mapping/criminal/criminal-abandonment.md)

Article 261 of the Criminal Law provides: where a person who has a duty of support refuses to support an elderly, young, ill or otherwise incapable-of-independent-living person, under vile circumstances — up to five years, criminal detention or public surveillance.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 261; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “elderly”, “young”, “ill”, “otherwise lacking independent living ability”, “duty of support”, “refuses to support” and “vile circumstances”; the civil and family-law basis of the duty of support; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 261 (elements)**: (elderly ∨ young ∨ ill ∨ otherwise lacking independent living ability) ∧ has a duty of support ∧ refuses to support ∧ vile circumstances → elements established.
- **Article 261 fixed-term bounds**: up to five years is 6–60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and public surveillance not modeled here.

## Examples and boundaries

- Elderly + duty of support + refuses to support + vile circumstances → established; young / ill / otherwise lacking independent living ability each in place of “elderly” → established; all four categories negated → negated; any of duty, refusal or vile circumstances negated → negated; one requirement undetermined with the rest established → undetermined.
- Month bounds: 5 negated, 6 and 60 established, 61 negated.

## Questions for legal review

1. **Objects**: the concrete standards for “elderly”, “young”, “ill” and “otherwise lacking independent living ability”.
2. **Duty of support**: the legal basis of the duty (family law, elderly protection law etc.) and the assessment of “refuses to support”.
3. **Vile circumstances**: the assessment and the concurrence with abandonment causing injury or death.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 261 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbandonmentCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbandonmentCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
