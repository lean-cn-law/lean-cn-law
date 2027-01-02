# Funding crimes endangering national security: elements and fixed-term bounds under Criminal Law Art. 107

[中文](../../../topics/criminal/criminal-funding-national-security-crimes.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/FundingNationalSecurityCrimesCrime.lean) · [Mapping](../../mapping/criminal/criminal-funding-national-security-crimes.md)

Article 107 of the Criminal Law provides: institutions, organizations or individuals within or outside the territory that fund the commission of crimes provided in Articles 102, 103, 104 or 105 of this chapter — for the directly responsible persons, up to five years, criminal detention, public surveillance or deprivation of political rights; if the circumstances are serious: five years or more.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 107; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “funding”, “commission of crimes under Articles 102, 103, 104, 105”, “directly responsible persons” and “serious circumstances”; criminal detention, public surveillance and deprivation of political rights; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 107 (elements)**: funds the commission of crimes under Articles 102, 103, 104, 105 of this chapter ∧ punishable subject is the directly responsible person → elements established.
- **Article 107 (two penalty tiers)**: elements established and circumstances not serious → basic tier; elements established and serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 107 fixed-term bounds**: basic tier up to five years = 6–60 months; aggravated tier five years or more, capped at fifteen years by Article 45 = 60–180 months.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.
- Exclusivity: when elements are established and serious circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–180 tier, 59 negated, 60 and 180 established, 181 negated.

## Questions for legal review

1. **“Funding”**: forms of conduct.
2. **“Commission of crimes under Articles 102, 103, 104, 105”**: scope.
3. **“Directly responsible persons”**: scope.
4. **“Serious circumstances”**: the assessment standard.
5. **Criminal detention, public surveillance, deprivation of political rights**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 107 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FundingNationalSecurityCrimesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FundingNationalSecurityCrimesCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
