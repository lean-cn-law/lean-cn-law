# Impersonating military personnel and swindling: elements and fixed-term bounds under Criminal Law Art. 372

[中文](../../../topics/criminal/criminal-impersonating-military-swindle.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ImpersonatingMilitarySwindleCrime.lean) · [Mapping](../../mapping/criminal/criminal-impersonating-military-swindle.md)

Article 372 of the Criminal Law provides: impersonating military personnel and swindling — up to three years, criminal detention, public surveillance or deprivation of political rights; if the circumstances are serious: three to ten years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 372; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “military personnel”, “impersonating”, “swindling” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention, public surveillance and deprivation of political rights.

## Boundaries proved by the model

- **Article 372 (elements)**: impersonates military personnel ∧ swindles → elements established.
- **Article 372 (two penalty tiers)**: elements established and not serious circumstances → basic tier; elements established and serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 372 fixed-term bounds**: basic tier up to three years = 6–36 months; aggravated tier three to ten years = 36–120 months.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; an undetermined element → undetermined; both established → established.
- Exclusivity: when elements are established and serious circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–120 tier, 35 negated, 36 and 120 established, 121 negated.

## Questions for legal review

1. **“Military personnel”**: scope (active servicemen, armed police, etc.).
2. **“Impersonating”**: forms of conduct (counterfeit identity, forged certificates, wearing uniforms, etc.).
3. **“Swindling”**: whether obtaining property or other benefits is required.
4. **“Serious circumstances”**: the assessment standard.
5. **Concurrence with fraud**: the relationship between Article 266 fraud and this article is left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 372 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ImpersonatingMilitarySwindleCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ImpersonatingMilitarySwindleCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
