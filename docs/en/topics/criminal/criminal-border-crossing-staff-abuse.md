# Issuing exit-entry documents to persons seeking to cross the border illegally; releasing persons who crossed the border illegally: elements and fixed-term bounds under Criminal Law Art. 415

[中文](../../../topics/criminal/criminal-border-crossing-staff-abuse.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/BorderCrossingStaffAbuseCrime.lean) · [Mapping](../../mapping/criminal/criminal-border-crossing-staff-abuse.md)

Article 415 of the Criminal Law provides: state organ personnel responsible for issuing passports, visas and other exit-entry documents who knew that a person sought to cross the border illegally and issued such documents; or state organ personnel of border defence, customs and other authorities who knew that a person had crossed the border illegally and released them — up to three years or criminal detention; if the circumstances are serious: three to seven years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 415; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “state organ personnel responsible for issuing exit-entry documents”, “state organ personnel of border defence, customs and other authorities”, “knowingly”, “crossing the border illegally”, “issuing exit-entry documents”, “releasing” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 415 (elements)**: issues exit-entry documents to a person known to seek to cross the border illegally ∨ releases a person known to have crossed the border illegally → elements established.
- **Article 415 (two penalty tiers)**: elements established and not serious circumstances → basic tier; elements established and serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 415 fixed-term bounds**: basic tier up to three years = 6–36 months; aggravated tier three to seven years = 36–84 months.

## Examples and boundaries

- Alternative elements: either act established → established; both negated → negated; one undetermined with the other negated → undetermined; one undetermined with the other established → established.
- Exclusivity: when elements are established and serious circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–84 tier, 35 negated, 36 and 84 established, 85 negated.

## Questions for legal review

1. **“Personnel responsible for issuing exit-entry documents” and “state organ personnel of border defence, customs and other authorities”**: scope of both subject categories.
2. **“Knowingly”**: the assessment standard.
3. **“Crossing the border illegally”**: the assessment standard.
4. **“Serious circumstances”**: the assessment standard.
5. **Boundary with accomplice liability for illegal border crossing**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 415 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.BorderCrossingStaffAbuseCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/BorderCrossingStaffAbuseCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
