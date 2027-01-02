# Abusing power to direct subordinates to breach their duties: elements and fixed-term bounds under Criminal Law Art. 427

[中文](../../../topics/criminal/criminal-abusing-power-directing-subordinates.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AbusingPowerDirectingSubordinatesCrime.lean) · [Mapping](../../mapping/criminal/criminal-abusing-power-directing-subordinates.md)

Article 427 of the Criminal Law provides: abusing one's power to direct subordinates to engage in activities that breach their duties, causing serious consequences — up to five years or criminal detention; if the circumstances are especially serious: five to ten years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 427; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “abusing power”, “directing subordinates”, “activities breaching duties”, “serious consequences” and “especially serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 427 (elements)**: abuses power to direct subordinates to engage in activities breaching their duties ∧ causes serious consequences → elements established.
- **Article 427 (two penalty tiers)**: elements established and not especially serious circumstances → basic tier; elements established and especially serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 427 fixed-term bounds**: basic tier up to five years = 6–60 months; aggravated tier five to ten years = 60–120 months.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.
- Exclusivity: when elements are established and especially serious circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–120 tier, 59 negated, 60 and 120 established, 121 negated.

## Questions for legal review

1. **“Abusing power”**: forms of conduct.
2. **“Directing subordinates”**: command relationship and forms of direction.
3. **“Activities breaching duties”**: scope.
4. **“Serious consequences” and “especially serious circumstances”**: the assessment standard.
5. **Concurrence with abuse of power (Article 397) and other offences**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 427 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbusingPowerDirectingSubordinatesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbusingPowerDirectingSubordinatesCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
