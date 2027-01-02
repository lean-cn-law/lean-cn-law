# Deserting before battle in wartime: elements and fixed-term bounds under Criminal Law Art. 424

[中文](../../../topics/criminal/criminal-desertion-before-battle.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DesertionBeforeBattleCrime.lean) · [Mapping](../../mapping/criminal/criminal-desertion-before-battle.md)

Article 424 of the Criminal Law provides: deserting before battle in wartime — up to three years; if the circumstances are serious: three to ten years; causing heavy losses to a battle or campaign: ten years or more, life imprisonment or death.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 424; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “wartime”, “deserting before battle”, “serious circumstances” and “causing heavy losses to a battle or campaign”; life imprisonment and death; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 424 (elements)**: in wartime ∧ deserts before battle → elements established.
- **Article 424 (aggravating tiers)**: elements established ∧ serious circumstances ∧ no major loss → serious tier; elements established ∧ causes heavy losses to a battle or campaign → major-loss tier; the tiers are exclusive (the third tier does not presuppose serious circumstances).
- **Article 424 fixed-term bounds**: basic tier up to three years = 6–36 months; serious tier three to ten years = 36–120 months; major-loss tier ten years or more, capped at fifteen years by Article 45 = 120–180 months (life imprisonment and death not modeled).

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.
- Exclusivity: when elements are established and major loss is undetermined, both tiers are undetermined.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–120 tier, 35 negated, 36 and 120 established, 121 negated; in the 120–180 tier, 119 negated, 120 and 180 established, 181 negated.

## Questions for legal review

1. **“Wartime”**: interaction with Article 451 “wartime as used in this chapter”.
2. **“Deserting before battle”**: forms of conduct and temporal-spatial scope.
3. **“Serious circumstances”**: the assessment standard.
4. **“Causing heavy losses to a battle or campaign”**: the assessment standard and causation.
5. **Application of life imprisonment and death**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 424 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DesertionBeforeBattleCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DesertionBeforeBattleCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
