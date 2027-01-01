# Stealing or snatching weapons, equipment or military supplies: elements and fixed-term bounds under Criminal Law Art. 438

[中文](../../../topics/criminal/criminal-stealing-weapons-military-supplies.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/StealingWeaponsMilitarySuppliesCrime.lean) · [Mapping](../../mapping/criminal/criminal-stealing-weapons-military-supplies.md)

Article 438 of the Criminal Law has two paragraphs: paragraph 1 — stealing or snatching weapons, equipment or military supplies: up to five years or criminal detention; if the circumstances are serious: five to ten years; if the circumstances are especially serious: ten years or more, life imprisonment or death. Paragraph 2 — stealing or snatching guns, ammunition or explosives is punished according to Article 127.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 438; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the cross-reference in para. 2 (punished according to Article 127); the assessment of “weapons and equipment”, “military supplies”, “stealing or snatching”, “serious circumstances” and “especially serious circumstances”; criminal detention, life imprisonment and death; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 438 para. 1 (elements)**: steals or snatches weapons equipment ∨ steals or snatches military supplies → elements established.
- **Article 438 para. 1 (aggravating tiers)**: elements established ∧ serious circumstances ∧ not especially serious → serious tier; elements established ∧ serious circumstances ∧ especially serious → especially-serious tier; the tiers are exclusive.
- **Article 438 para. 1 fixed-term bounds**: basic tier up to five years = 6–60 months; serious tier five to ten years = 60–120 months; especially-serious tier ten years or more, capped at fifteen years by Article 45 = 120–180 months (life imprisonment and death not modeled).

## Examples and boundaries

- Alternative elements: either object-based act established → established; both negated → negated; one undetermined with the other negated → undetermined; one undetermined with the other established → established.
- Exclusivity: when elements are established and especially serious circumstances are undetermined, both tiers are undetermined; when serious circumstances are negated, both tiers are negated.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–120 tier, 59 negated, 60 and 120 established, 121 negated; in the 120–180 tier, 119 negated, 120 and 180 established, 181 negated.

## Questions for legal review

1. **“Weapons and equipment” and “military supplies”**: scope and distinction.
2. **“Stealing or snatching”**: forms of conduct.
3. **“Serious circumstances” and “especially serious circumstances”**: the assessment standard.
4. **Relationship between para. 2 and Article 127**: cross-referenced application to stealing guns, ammunition or explosives (left to joint review with Article 127).
5. **Application of life imprisonment and death**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 438 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.StealingWeaponsMilitarySuppliesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/StealingWeaponsMilitarySuppliesCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
