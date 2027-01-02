# Refusing or intentionally delaying military orders in wartime: elements and fixed-term bounds under Criminal Law Art. 380

[中文](../../../topics/criminal/criminal-wartime-military-order.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/WartimeMilitaryOrderCrime.lean) · [Mapping](../../mapping/criminal/criminal-wartime-military-order.md)

Article 380 of the Criminal Law provides: in wartime refusing or intentionally delaying military orders, if the circumstances are serious — a fine on the unit, and for the directly responsible persons in charge and other directly responsible persons, up to five years or criminal detention; causing serious consequences: five years or more.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 380; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “wartime”, “military orders”, “refuses”, “intentionally delays”, “serious circumstances”, “serious consequences”, “unit” and “directly responsible persons in charge and other directly responsible persons”, and the amount of fines; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 380 (elements)**: (refuses military orders in wartime ∨ intentionally delays military orders in wartime) ∧ serious circumstances → elements established.
- **Article 380 (two penalty tiers)**: elements established and no serious consequences → basic tier; elements established and serious consequences → aggravated tier; the tiers are exclusive.
- **Article 380 fixed-term bounds**: basic tier up to five years = 6–60 months; aggravated tier five years or more, capped at fifteen years by Article 45 = 60–180 months.

## Examples and boundaries

- Alternative plus conjunction: either act established with serious circumstances → established; both acts negated → negated; serious circumstances negated → negated; acts undetermined with serious circumstances established → undetermined; one act established with serious circumstances undetermined → undetermined.
- Exclusivity: when elements are established and serious consequences are undetermined, both tiers are undetermined.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–180 tier, 59 negated, 60 and 180 established, 181 negated.

## Questions for legal review

1. **“Wartime”**: start, end and assessment (interaction with Article 451 “wartime as used in this chapter”).
2. **“Military orders”**: scope and subjects.
3. **“Refuses” and “intentionally delays”**: forms of conduct and their boundary.
4. **“Serious circumstances” and “serious consequences”**: the assessment standard.
5. **“Fine on the unit and punishment of the directly responsible persons”**: the dual-punishment structure and the scope of directly responsible persons.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 380 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeMilitaryOrderCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeMilitaryOrderCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
