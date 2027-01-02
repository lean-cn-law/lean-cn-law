# Mistreating prisoners of war: elements and fixed-term bounds under Criminal Law Art. 448

[中文](../../../topics/criminal/criminal-mistreating-prisoners-of-war.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/MistreatingPrisonersOfWarCrime.lean) · [Mapping](../../mapping/criminal/criminal-mistreating-prisoners-of-war.md)

Article 448 of the Criminal Law provides: mistreating prisoners of war, in vile circumstances — up to three years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 448; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “prisoners of war”, “mistreating” and “vile circumstances”; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 448 (elements)**: mistreats prisoners of war ∧ vile circumstances → elements established.
- **Article 448 fixed-term bounds**: up to three years = 6–36 months (the only penalty provided is up to three years).

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Prisoners of war”**: scope.
2. **“Mistreating”**: forms of conduct and degree.
3. **“Vile circumstances”**: the assessment standard.
4. **Concurrence with intentional injury and other offences**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 448 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MistreatingPrisonersOfWarCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MistreatingPrisonersOfWarCrime.lean --check-downstream` generated 19 candidates (19 valid, 0 invalid), killed 19/19 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
