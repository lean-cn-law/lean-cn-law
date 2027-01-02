# Illegally issuing financial certificates: elements and fixed-term bounds under Criminal Law Art. 188

[中文](../../../topics/criminal/criminal-illegal-financial-certificates.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/IllegalFinancialCertificatesCrime.lean) · [Mapping](../../mapping/criminal/criminal-illegal-financial-certificates.md)

Article 188 of the Criminal Law provides: bank or other financial institution staff who, in violation of regulations, issue letters of credit or other letters of guarantee, bills, deposit certificates or credit certificates for others, in serious circumstances — up to five years or criminal detention; in especially serious circumstances: five years or more.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 188; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “violating regulations”, “letters of credit or other letters of guarantee, bills, deposit certificates or credit certificates”, “serious circumstances” and “especially serious circumstances”; criminal detention; para. 2 unit crime; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 188 para. 1 (elements)**: staff of a bank or other financial institution ∧ violates regulations by issuing letters of credit or other letters of guarantee, bills, deposit certificates or credit certificates for others ∧ serious circumstances → elements established.
- **Article 188 para. 1 (two penalty tiers)**: elements established and not especially serious → basic tier; elements established and especially serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 188 fixed-term bounds**: basic tier up to five years = 6–60 months; aggravated tier five years or more, capped at fifteen years by Article 45 = 60–180 months.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Exclusivity: when elements are established and especially serious circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–180 tier, 59 negated, 60 and 180 established, 181 negated.

## Questions for legal review

1. **“Violating regulations”**: the scope of the regulations referred to.
2. **“Letters of credit or other letters of guarantee, bills, deposit certificates or credit certificates”**: scope of classes.
3. **“Serious circumstances” and “especially serious circumstances”**: the assessment standard.
4. **Para. 2 unit crime**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 188 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalFinancialCertificatesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalFinancialCertificatesCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
