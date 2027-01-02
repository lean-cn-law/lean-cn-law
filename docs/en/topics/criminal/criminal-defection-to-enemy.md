# Defection to the enemy and betrayal: elements and fixed-term bounds under Criminal Law Art. 108

[中文](../../../topics/criminal/criminal-defection-to-enemy.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DefectionToEnemyCrime.lean) · [Mapping](../../mapping/criminal/criminal-defection-to-enemy.md)

Article 108 of the Criminal Law provides: defection to the enemy and betrayal — three to ten years; if the circumstances are serious, or the offender leads armed forces personnel, people's police or militia members to defect to the enemy: ten years or more, or life imprisonment.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 108; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “defecting to the enemy”, “betrayal”, “serious circumstances” and “leading armed forces personnel, people's police or militia to defect”; life imprisonment; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 108 (elements)**: defects to the enemy ∧ betrays → elements established.
- **Article 108 (two penalty tiers)**: elements established and not aggravated → basic tier; elements established and serious circumstances or leading armed forces personnel, people's police or militia to defect → aggravated tier; the tiers are exclusive.
- **Article 108 fixed-term bounds**: basic tier three to ten years = 36–120 months; aggravated tier ten years or more, capped at fifteen years by Article 45 = 120–180 months (life imprisonment not modeled).

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.
- Exclusivity: when elements are established and aggravating circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 36–120 tier, 35 negated, 36 and 120 established, 121 negated; in the 120–180 tier, 119 negated, 120 and 180 established, 181 negated.

## Questions for legal review

1. **“Defection to the enemy and betrayal”**: whether splitting into “defects to the enemy” and “betrays” elements is sound.
2. **“Serious circumstances”**: the assessment standard.
3. **“Leading armed forces personnel, people's police or militia to defect”**: scope.
4. **Application of life imprisonment**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 108 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DefectionToEnemyCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DefectionToEnemyCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
