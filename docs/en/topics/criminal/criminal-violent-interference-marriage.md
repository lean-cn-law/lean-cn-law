# Violent interference with freedom of marriage: elements, two penalty tiers, fixed-term bounds and complaint-only rule under Criminal Law Art. 257

[中文](../../../topics/criminal/criminal-violent-interference-marriage.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ViolentInterferenceMarriageCrime.lean) · [Mapping](../../mapping/criminal/criminal-violent-interference-marriage.md)

Article 257 of the Criminal Law provides: using violence to interfere with another person's freedom of marriage — up to two years or criminal detention. Where the offence of the preceding paragraph causes the death of the victim — two to seven years. An offence under the first paragraph is handled only upon complaint.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 257; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “uses violence”, “interferes with another's freedom of marriage” and “causes the death of the victim”; the subject and procedure of complaint (including Article 98); surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 257(1) (elements)**: uses violence ∧ interferes with another's freedom of marriage → elements established.
- **Article 257 two penalty tiers**: elements established and victim's death not caused → basic tier (up to two years or criminal detention); elements established and victim's death caused → aggravated result tier (two to seven years); the tiers are mutually exclusive.
- **Fixed-term months**: basic tier 6–24 months; aggravated tier 24–84 months.
- **Article 257(3) (complaint-only)**: not the paragraph 2 result-aggravated case (i.e. a paragraph 1 offence) → complaint-only holds; a paragraph 2 offence → complaint-only does not apply.

## Examples and boundaries

- Uses violence + interferes with marriage freedom → elements established; either negated → negated; violence undetermined with interference established → undetermined.
- Tier selection: no death caused → basic tier; victim's death caused → aggravated tier; elements negated → neither tier applies.
- Month bounds: basic tier 5 negated, 6 and 24 established, 25 negated; aggravated tier 23 negated, 24 and 84 established, 85 negated.
- Complaint-only: not the paragraph 2 result-aggravated case → holds; paragraph 2 case → fails; undetermined → undetermined.

## Questions for legal review

1. **“Uses violence” and “interferes with another's freedom of marriage”**: the degree of violence and the scope of freedom of marriage (including engagement, marriage, divorce etc.).
2. **Paragraph 2 “causes the death of the victim”**: causation and the form of culpability.
3. **Paragraph 3**: the subject and procedure of complaint (including Article 98 substituted complaint); whether paragraph 2 offences are public prosecution.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 257 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ViolentInterferenceMarriageCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ViolentInterferenceMarriageCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
