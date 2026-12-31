# Forging or reselling forged valuable tickets; reselling train or boat tickets under Criminal Law Art. 227

[中文](../../../topics/criminal/criminal-valuable-tickets-forgery.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ValuableTicketsForgeryCrime.lean) · [Mapping](../../mapping/criminal/criminal-valuable-tickets-forgery.md)

Article 227 of the Criminal Law provides: forging or reselling forged train tickets, boat tickets, postage stamps or other valuable tickets, where the amount is relatively large — up to two years, criminal detention or public surveillance, and/or a fine of 1 to 5 times the ticket value; where the amount is huge: two to seven years and a fine of 1 to 5 times the ticket value. Reselling train or boat tickets in serious circumstances: up to three years, criminal detention or public surveillance, and/or a fine of 1 to 5 times the ticket value.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 227; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “forging or reselling forged”, “train, boat, postage or other valuable tickets”, “relatively large”, “huge”, “reselling train or boat tickets” and “serious circumstances”; criminal detention and public surveillance; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 227 para. 1 (two penalty tiers)**: elements established and relatively large (not huge) → basic tier; elements established and huge → aggravated tier; the tiers are exclusive.
- **Article 227 para. 1 fixed-term bounds**: basic tier up to two years = 6–24 months; aggravated tier two to seven years = 24–84 months.
- **Article 227 para. 1 fine multiple bounds**: ticket value ≤ fine ∧ fine ≤ 5 × ticket value.
- **Article 227 para. 2 (elements)**: resells train or boat tickets ∧ serious circumstances → elements established.
- **Article 227 para. 2 fixed-term bounds**: up to three years = 6–36 months.
- **Article 227 para. 2 fine multiple bounds**: ticket value ≤ fine ∧ fine ≤ 5 × ticket value.

## Examples and boundaries

- Month bounds: in the 6–24 tier, 5 negated, 6 and 24 established, 25 negated; in the 24–84 tier, 23 negated, 24 and 84 established, 85 negated; in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated.
- Fine multiple: with ticket value of 100,000 yuan (10,000,000 fen), 9,999,999 fen negated, 10,000,000 fen (1×) established, 50,000,000 fen (5×) established, 50,000,001 fen negated.

## Questions for legal review

1. **“Forging or reselling forged”**: forms of conduct.
2. **“Other valuable tickets”**: scope.
3. **“Relatively large” and “huge”**: amount standards.
4. **“Reselling train or boat tickets” and “serious circumstances”**: assessment standards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 227 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ValuableTicketsForgeryCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ValuableTicketsForgeryCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
