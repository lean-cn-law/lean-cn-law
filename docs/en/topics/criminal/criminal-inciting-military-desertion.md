# Inciting military personnel to desert, employing deserters: elements and fixed-term bounds under Criminal Law Art. 373

[中文](../../../topics/criminal/criminal-inciting-military-desertion.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/IncitingMilitaryDesertionCrime.lean) · [Mapping](../../mapping/criminal/criminal-inciting-military-desertion.md)

Article 373 of the Criminal Law provides: inciting military personnel to leave their units, or knowingly employing military personnel who have left their units, if the circumstances are serious — up to three years, criminal detention or public surveillance.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 373; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “military personnel”, “leaving their units”, “inciting”, “knowingly”, “employing” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention and public surveillance.

## Boundaries proved by the model

- **Article 373 (elements)**: incites military personnel to leave their units ∨ knowingly employs deserters, with serious circumstances → elements established.
- **Article 373 fixed-term bounds**: up to three years = 6–36 months (criminal detention and public surveillance not modeled).

## Examples and boundaries

- Alternative plus conjunction: either act established with serious circumstances → established; both acts negated → negated; serious circumstances negated → negated; acts undetermined with serious circumstances established → undetermined; one act established with serious circumstances undetermined → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Military personnel”**: scope (including armed police, reserve personnel, etc.).
2. **“Leaving their units”**: the assessment standard.
3. **“Inciting” and “employing”**: forms of conduct and their boundary.
4. **“Serious circumstances”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 373 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IncitingMilitaryDesertionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IncitingMilitaryDesertionCrime.lean --check-downstream` generated 23 candidates (23 valid, 0 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
