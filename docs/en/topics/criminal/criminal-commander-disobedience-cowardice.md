# Commanders disobeying orders, shrinking from battle or being passive in operations: elements and fixed-term bounds under Criminal Law Art. 428

[中文](../../../topics/criminal/criminal-commander-disobedience-cowardice.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/CommanderDisobedienceCowardiceCrime.lean) · [Mapping](../../mapping/criminal/criminal-commander-disobedience-cowardice.md)

Article 428 of the Criminal Law provides: commanders who disobey orders, shrink from battle and are passive in operations, causing serious consequences — up to five years; causing major losses to battle or campaign or other especially serious circumstances: five years or more.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 428; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “commanders”, “disobeying orders”, “shrinking from battle”, “being passive in operations”, “serious consequences”, “major losses” and “other especially serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 428 (elements)**: commander disobeys orders ∧ shrinks from battle and is passive in operations ∧ causes serious consequences → elements established.
- **Article 428 (two penalty tiers)**: elements established and no aggravating circumstances → basic tier; elements established and major losses to battle or campaign or other especially serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 428 fixed-term bounds**: basic tier up to five years = 6–60 months (no criminal detention); aggravated tier five years or more, capped at fifteen years by Article 45 = 60–180 months.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Exclusivity: when elements are established and aggravating circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–180 tier, 59 negated, 60 and 180 established, 181 negated.

## Questions for legal review

1. **“Commanders”**: scope.
2. **“Shrinking from battle and being passive in operations”**: the assessment standard.
3. **“Serious consequences”**: the assessment standard.
4. **“Major losses to battle or campaign or other especially serious circumstances”**: the assessment of both aggravating circumstances.
5. **Boundary with disobeying orders in wartime (Article 421)**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 428 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CommanderDisobedienceCowardiceCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CommanderDisobedienceCowardiceCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
