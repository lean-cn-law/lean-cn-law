# Abusing power to mistreat subordinates: elements and fixed-term bounds under Criminal Law Art. 443

[中文](../../../topics/criminal/criminal-abusing-power-mistreating-subordinates.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AbusingPowerMistreatingSubordinatesCrime.lean) · [Mapping](../../mapping/criminal/criminal-abusing-power-mistreating-subordinates.md)

Article 443 of the Criminal Law provides: abusing one's power to mistreat subordinates, in vile circumstances, causing serious injury or other serious consequences — up to five years or criminal detention; causing death: five years or more.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 443; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “abusing power”, “mistreating subordinates”, “vile circumstances”, “serious injury”, “other serious consequences” and “death”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 443 (elements)**: abuses power to mistreat subordinates ∧ vile circumstances ∧ (causes serious injury ∨ other serious consequences) → elements established.
- **Article 443 (two penalty tiers)**: elements established and no death → basic tier; elements established and causes death → aggravated tier; the tiers are exclusive.
- **Article 443 fixed-term bounds**: basic tier up to five years = 6–60 months; aggravated tier five years or more, capped at fifteen years by Article 45 = 60–180 months.

## Examples and boundaries

- Conjunction plus alternative: where abuse of power/mistreatment of subordinates and vile circumstances both hold, at least one of serious injury or other serious consequences established → established; either of the first two elements negated, or both consequences negated → negated; where both first two elements hold, one consequence undetermined and the other established → established, one consequence undetermined and the other negated → undetermined.
- Exclusivity: when elements are established and death is undetermined, both tiers are undetermined.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–180 tier, 59 negated, 60 and 180 established, 181 negated.

## Questions for legal review

1. **“Abusing power” and “mistreating subordinates”**: forms of conduct and the scope of subordinates.
2. **“Vile circumstances”**: the assessment standard.
3. **“Serious injury” and “other serious consequences”**: the assessment standard.
4. **“Causing death”**: the assessment standard and causation.
5. **Concurrence with intentional injury and other offences**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 443 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbusingPowerMistreatingSubordinatesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbusingPowerMistreatingSubordinatesCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
