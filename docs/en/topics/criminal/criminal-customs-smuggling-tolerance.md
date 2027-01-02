# Tolerating smuggling: elements and fixed-term bounds under Criminal Law Art. 411

[中文](../../../topics/criminal/criminal-customs-smuggling-tolerance.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/CustomsSmugglingToleranceCrime.lean) · [Mapping](../../mapping/criminal/criminal-customs-smuggling-tolerance.md)

Article 411 of the Criminal Law provides: customs personnel who engage in favouritism and malpractice, tolerate smuggling, if the circumstances are serious — up to five years or criminal detention; if the circumstances are especially serious: five years or more.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 411; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “customs personnel”, “favouritism and malpractice”, “tolerating smuggling”, “serious circumstances” and “especially serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 411 (elements)**: customs personnel engage in favouritism and malpractice ∧ tolerate smuggling ∧ serious circumstances → elements established.
- **Article 411 (two penalty tiers)**: elements established and not especially serious circumstances → basic tier; elements established and especially serious circumstances → especially-serious tier; the tiers are exclusive.
- **Article 411 fixed-term bounds**: basic tier up to five years = 6–60 months; especially-serious tier five years or more, capped at fifteen years by Article 45 = 60–180 months.

## Examples and boundaries

- Three-way conjunction: all necessary conditions established → established; any element explicitly negated → negated; with no element negated, an undetermined element → undetermined.
- Exclusivity: when elements are established and especially serious circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–180 tier, 59 negated, 60 and 180 established, 181 negated.

## Questions for legal review

1. **“Customs personnel”**: scope.
2. **“Favouritism and malpractice”**: forms of conduct.
3. **“Tolerating smuggling”**: forms of conduct and connection with smuggling acts.
4. **“Serious circumstances” and “especially serious circumstances”**: the assessment standard.
5. **Boundary with accomplice liability for smuggling**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 411 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CustomsSmugglingToleranceCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CustomsSmugglingToleranceCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
