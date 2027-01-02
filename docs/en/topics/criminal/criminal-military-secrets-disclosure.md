# Intentionally or negligently disclosing military secrets: elements, wartime aggravation and fixed-term bounds under Criminal Law Art. 432

[中文](../../../topics/criminal/criminal-military-secrets-disclosure.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/MilitarySecretsDisclosureCrime.lean) · [Mapping](../../mapping/criminal/criminal-military-secrets-disclosure.md)

Article 432 of the Criminal Law provides: violating laws and regulations on guarding State secrets, intentionally or negligently disclosing military secrets, in serious circumstances — up to five years or criminal detention; in especially serious circumstances: five to ten years. In wartime, committing the crime in the preceding paragraph: five to ten years; in especially serious circumstances: ten years or more of fixed-term imprisonment or life imprisonment.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 432; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “violating secrecy regulations”, “intentionally or negligently disclosing military secrets”, “military secrets”, “serious circumstances”, “especially serious circumstances” and “wartime”; criminal detention; life imprisonment; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 432 para. 1 (elements)**: violates secrecy regulations ∧ intentionally or negligently discloses military secrets ∧ serious circumstances → elements established.
- **Article 432 para. 1 (two penalty tiers)**: basic tier (not especially serious) up to five years or criminal detention; aggravated tier (especially serious) five to ten years; the tiers are exclusive.
- **Article 432 para. 1 fixed-term bounds**: basic tier 6–60 months; aggravated tier 60–120 months.
- **Article 432 para. 2 (wartime two penalty tiers)**: wartime para. 1 crime (not especially serious) five to ten years; especially serious ten years or more or life imprisonment (life imprisonment not modeled); the tiers are exclusive.
- **Article 432 para. 2 fixed-term bounds**: wartime basic tier 60–120 months; especially serious tier 120–180 months (Article 45 fifteen-year ceiling).

## Examples and boundaries

- Para. 1 three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Exclusivity: when elements are established and especially serious, the basic tier is negated; when especially serious is undetermined, both tiers are undetermined.
- Month bounds: 5/6/60/61 for 6–60; 59/60/120/121 for 60–120; 119/120/180/181 for 120–180.

## Questions for legal review

1. **“Intentionally or negligently disclosing military secrets”**: forms and assessment of “disclosure”.
2. **“Military secrets”**: scope.
3. **“Serious” and “especially serious circumstances”**: assessment standards.
4. **“Wartime”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 432 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MilitarySecretsDisclosureCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MilitarySecretsDisclosureCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
