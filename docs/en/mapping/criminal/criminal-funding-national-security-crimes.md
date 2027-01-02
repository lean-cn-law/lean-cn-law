## Criminal Law Art. 107: funding crimes endangering national security

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 107: institutions, organizations or individuals within or outside the territory that fund the commission of crimes provided in Articles 102, 103, 104 or 105 of this chapter: for the directly responsible persons, up to five years, criminal detention, public surveillance or deprivation of political rights; if the circumstances are serious: five years or more. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.FundingNationalSecurityCrimesCrime` · namespace `CnLaw.Semantics.CriminalFundingNationalSecurityCrimes`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 107 (elements) | Funds the commission of crimes under Articles 102, 103, 104, 105 of this chapter ∧ punishable subject is the directly responsible person → elements established. | `art107_elements_iff`, `art107_elements_negated_iff`, `art107_elements_edges` |
| Article 107 (two penalty tiers) | Elements established ∧ circumstances not serious → basic tier (up to five years, criminal detention, public surveillance or deprivation of political rights); elements established ∧ serious circumstances → aggravated tier (five years or more); the tiers are exclusive. | `art107_penalty_tiers_iff`, `art107_penalty_tiers_negated_iff`, `art107_penalty_tiers_exclusive`, `art107_penalty_tiers_edges` |
| Article 107 basic fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention, public surveillance and deprivation of political rights not modeled here. | `art107_basic_fixed_term_bounds_iff`, `art107_basic_fixed_term_bounds_negated_iff`, `art107_basic_fixed_term_bounds_edges` |
| Article 107 aggravated fixed-term bounds | Five years or more, capped at fifteen years by Article 45, is 60 to 180 months (Article 99 inclusive). | `art107_aggravated_fixed_term_bounds_iff`, `art107_aggravated_fixed_term_bounds_negated_iff`, `art107_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “funding”, “commission of crimes under Articles 102, 103, 104, 105”, “directly responsible persons” and “serious circumstances”; criminal detention, public surveillance and deprivation of political rights; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 107 are a two-way conjunction; the penalty has a basic and a serious-circumstances tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (6–60, 60–180). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FundingNationalSecurityCrimesCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FundingNationalSecurityCrimesCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第107条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-funding-national-security-crimes.json`](../../../../data/semantic_coverage/criminal-funding-national-security-crimes.json).
