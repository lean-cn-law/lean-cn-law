# Desertion from a military unit: elements and fixed-term bounds under Criminal Law Art. 435

[中文](../../../topics/criminal/criminal-desertion-from-military-unit.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DesertionFromMilitaryUnitCrime.lean) · [Mapping](../../mapping/criminal/criminal-desertion-from-military-unit.md)

Article 435 of the Criminal Law has two paragraphs: paragraph 1 — violating military service regulations by deserting from one's unit, if the circumstances are serious: up to three years or criminal detention. Paragraph 2 — committing the crime of the preceding paragraph in wartime: three to seven years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 435; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “military service regulations”, “deserting from one's unit”, “serious circumstances” and “wartime”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention under para. 1.

## Boundaries proved by the model

- **Article 435 para. 1 (elements)**: violates military service regulations ∧ deserts from unit ∧ serious circumstances → elements established.
- **Article 435 para. 1 fixed-term bounds**: up to three years = 6–36 months.
- **Article 435 para. 2 (elements)**: in wartime ∧ commits the crime of para. 1 → para. 2 established.
- **Article 435 para. 2 fixed-term bounds**: three to seven years = 36–84 months.

## Examples and boundaries

- Para. 1 three-way conjunction / para. 2 two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–84 tier, 35 negated, 36 and 84 established, 85 negated.

## Questions for legal review

1. **“Military service regulations”**: scope.
2. **“Deserting from one's unit”**: the assessment and time element.
3. **“Serious circumstances”**: the assessment standard.
4. **“Wartime”**: interaction with Article 451 “wartime as used in this chapter”.
5. **Boundary with Article 376 (reserve personnel or citizens refusing or evading call-up, training or service in wartime)**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 435 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DesertionFromMilitaryUnitCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DesertionFromMilitaryUnitCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
