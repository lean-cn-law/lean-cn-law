# Violating information disclosure obligations: elements and fixed-term bounds under Criminal Law Art. 161

[中文](../../../topics/criminal/criminal-disclosure-violation.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DisclosureViolationCrime.lean) · [Mapping](../../mapping/criminal/criminal-disclosure-violation.md)

Article 161 of the Criminal Law provides: a company or enterprise legally obligated to disclose information that provides shareholders and the public with false financial and accounting reports or reports concealing important facts, or fails to disclose other important information that should be disclosed according to regulations, seriously harming the interests of shareholders or others or having other serious circumstances — for the directly responsible persons in charge and other directly responsible personnel, up to five years or criminal detention, and/or a fine; if the circumstances are especially serious: five to ten years and a fine.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 161; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “information disclosure obligation”, “false financial and accounting reports or reports concealing important facts”, “failure to disclose according to regulations”, “seriously harming shareholders or others”, “other serious circumstances” and “especially serious circumstances”; criminal detention and fine; para. 2 controlling shareholders and actual controllers; para. 3 unit crime; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 161 para. 1 (elements)**: company or enterprise legally obligated to disclose information ∧ violates disclosure obligations ∧ seriously harms shareholders or others or other serious circumstances ∧ punishable subject is the directly responsible personnel → elements established.
- **Article 161 para. 1 (two penalty tiers)**: elements established and circumstances not especially serious → basic tier; elements established and especially serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 161 fixed-term bounds**: basic tier up to five years = 6–60 months; aggravated tier five to ten years = 60–120 months.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Exclusivity: when elements are established and especially serious circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–120 tier, 59 negated, 60 and 120 established, 121 negated.

## Questions for legal review

1. **“False financial and accounting reports or reports concealing important facts”**: the assessment standard.
2. **“Failure to disclose other important information that should be disclosed according to regulations”**: scope and what “regulations” refers to.
3. **“Seriously harming shareholders or others”, “other serious circumstances” and “especially serious circumstances”**: the assessment standard.
4. **Paras. 2–3 controlling shareholders, actual controllers and unit crimes**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 161 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DisclosureViolationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DisclosureViolationCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
