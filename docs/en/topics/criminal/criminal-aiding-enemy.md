# Aiding the enemy: elements and fixed-term bounds under Criminal Law Art. 112

[中文](../../../topics/criminal/criminal-aiding-enemy.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AidingEnemyCrime.lean) · [Mapping](../../mapping/criminal/criminal-aiding-enemy.md)

Article 112 of the Criminal Law provides: supplying weapons, equipment or military supplies to the enemy in wartime — ten years or more, or life imprisonment; if the circumstances are relatively minor: three to ten years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 112; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “wartime”, “supplying the enemy with weapons, equipment or military supplies”, “aiding the enemy” and “relatively minor circumstances”; life imprisonment; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 112 (elements)**: in wartime ∧ supplies the enemy with weapons, equipment or military supplies → elements established.
- **Article 112 (two penalty tiers)**: elements established and circumstances not relatively minor → basic tier; elements established and relatively minor circumstances → minor tier; the tiers are exclusive.
- **Article 112 fixed-term bounds**: basic tier ten years or more, capped at fifteen years by Article 45 = 120–180 months; minor tier three to ten years = 36–120 months.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.
- Exclusivity: when elements are established and relatively minor circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 120–180 tier, 119 negated, 120 and 180 established, 181 negated; in the 36–120 tier, 35 negated, 36 and 120 established, 121 negated.

## Questions for legal review

1. **“Wartime”**: interaction with Article 451 “wartime as used in this chapter”.
2. **“Supplying the enemy with weapons, equipment or military supplies”**: forms and objects.
3. **“Relatively minor circumstances”**: the assessment standard.
4. **Application of life imprisonment**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 112 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AidingEnemyCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AidingEnemyCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
