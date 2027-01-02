# Obstructing military personnel in the performance of their duties: elements and fixed-term bounds under Criminal Law Art. 426

[中文](../../../topics/criminal/criminal-obstructing-military-duties.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ObstructingMilitaryDutiesCrime.lean) · [Mapping](../../mapping/criminal/criminal-obstructing-military-duties.md)

Article 426 of the Criminal Law provides: using violence or threats to obstruct commanders or duty personnel in the performance of their duties — up to five years or criminal detention; if the circumstances are serious: five to ten years; if the circumstances are especially serious: ten years or more, or life imprisonment. Heavier punishment in wartime.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 426; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “violence or threats”, “commanders”, “duty personnel”, “performance of duties”, “serious circumstances”, “especially serious circumstances” and “heavier punishment in wartime”; life imprisonment; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 426 (elements)**: uses violence or threats ∧ obstructs commanders or duty personnel in the performance of their duties → elements established.
- **Article 426 (aggravating tiers)**: elements established ∧ serious circumstances ∧ not especially serious → serious tier; elements established ∧ serious circumstances ∧ especially serious → especially-serious tier; the tiers are exclusive.
- **Article 426 fixed-term bounds**: basic tier up to five years = 6–60 months; serious tier five to ten years = 60–120 months; especially-serious tier ten years or more, capped at fifteen years by Article 45 = 120–180 months (life imprisonment not modeled).

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.
- Exclusivity: when elements are established and especially serious circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–120 tier, 59 negated, 60 and 120 established, 121 negated; in the 120–180 tier, 119 negated, 120 and 180 established, 181 negated.

## Questions for legal review

1. **“Violence or threats”**: scope and degree.
2. **“Commanders” and “duty personnel”**: scope.
3. **“Performance of duties”**: the assessment standard.
4. **“Serious circumstances” and “especially serious circumstances”**: the assessment standard.
5. **“Heavier punishment in wartime”**: the extent of and specific issues in applying it (not modeled).

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 426 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ObstructingMilitaryDutiesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ObstructingMilitaryDutiesCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
