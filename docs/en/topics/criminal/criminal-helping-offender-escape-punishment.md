# Helping criminals escape punishment: elements and fixed-term bounds under Criminal Law Art. 417

[中文](../../../topics/criminal/criminal-helping-offender-escape-punishment.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/HelpingOffenderEscapePunishmentCrime.lean) · [Mapping](../../mapping/criminal/criminal-helping-offender-escape-punishment.md)

Article 417 of the Criminal Law provides: state organ personnel with duties to suppress criminal activities who tip off criminals or provide them convenience to help them escape punishment — up to three years or criminal detention; if the circumstances are serious: three to ten years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 417; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “state organ personnel with duties to suppress criminal activities”, “criminals”, “tipping off”, “providing convenience”, “helping criminals escape punishment” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 417 (elements)**: state organ personnel with duties to suppress criminal activities ∧ inform criminals or provide convenience ∧ help criminals escape punishment → elements established.
- **Article 417 (two penalty tiers)**: elements established and not serious circumstances → basic tier; elements established and serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 417 fixed-term bounds**: basic tier up to three years = 6–36 months; aggravated tier three to ten years = 36–120 months.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Exclusivity: when elements are established and serious circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–120 tier, 35 negated, 36 and 120 established, 121 negated.

## Questions for legal review

1. **“State organ personnel with duties to suppress criminal activities”**: scope (public security, procuratorate, court, etc.).
2. **“Criminals”**: scope (including suspects, defendants and convicted offenders).
3. **“Tipping off” and “providing convenience”**: forms of conduct.
4. **“Serious circumstances”**: the assessment standard.
5. **Concurrence with harbouring or shielding offenders and other offences**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 417 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HelpingOffenderEscapePunishmentCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/HelpingOffenderEscapePunishmentCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
