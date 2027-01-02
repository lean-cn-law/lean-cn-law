# Harming innocent residents or plundering their property in wartime: elements and fixed-term bounds under Criminal Law Art. 446

[中文](../../../topics/criminal/criminal-wartime-harming-residents.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/WartimeHarmingResidentsCrime.lean) · [Mapping](../../mapping/criminal/criminal-wartime-harming-residents.md)

Article 446 of the Criminal Law provides: in wartime, in military operations areas, harming innocent residents or plundering their property — up to five years; if the circumstances are serious: five to ten years; if the circumstances are especially serious: ten years or more, life imprisonment or death.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 446; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “wartime”, “military operations areas”, “innocent residents”, “harming”, “plundering”, “serious circumstances” and “especially serious circumstances”; life imprisonment and death; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 446 (elements)**: in wartime in a military operations area ∧ (harms innocent residents ∨ plunders their property) → elements established.
- **Article 446 (aggravating tiers)**: elements established ∧ serious circumstances ∧ not especially serious → serious tier; elements established ∧ serious circumstances ∧ especially serious → especially-serious tier; the tiers are exclusive.
- **Article 446 fixed-term bounds**: basic tier up to five years = 6–60 months; serious tier five to ten years = 60–120 months; especially-serious tier ten years or more, capped at fifteen years by Article 45 = 120–180 months (life imprisonment and death not modeled).

## Examples and boundaries

- Conjunction plus alternative: where wartime in a military operations area holds, at least one of harming innocent residents or plundering their property established → established; that area condition negated or both acts negated → negated; where the area condition holds, one act undetermined and the other established → established, one act undetermined and the other negated → undetermined.
- Exclusivity: when elements are established and especially serious circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–120 tier, 59 negated, 60 and 120 established, 121 negated; in the 120–180 tier, 119 negated, 120 and 180 established, 181 negated.

## Questions for legal review

1. **“Military operations areas”**: scope.
2. **“Innocent residents”**: scope.
3. **“Harming” and “plundering”**: forms of conduct.
4. **“Serious circumstances” and “especially serious circumstances”**: the assessment standard.
5. **Application of life imprisonment and death**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 446 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeHarmingResidentsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeHarmingResidentsCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
