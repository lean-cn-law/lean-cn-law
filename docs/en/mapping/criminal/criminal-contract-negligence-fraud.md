## Criminal Law Art. 406: state organ personnel defrauded through gross negligence in concluding or performing contracts

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 406: state organ personnel who, in the course of concluding or performing a contract, are defrauded because of gross negligence and thereby cause major losses to state interests: up to three years or criminal detention; causing especially major losses: three to seven years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ContractNegligenceFraudCrime` · namespace `CnLaw.Semantics.CriminalContractNegligenceFraud`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 406 (elements) | State organ personnel in the course of concluding or performing a contract ∧ defrauded because of gross negligence ∧ cause major losses to state interests → elements established. | `art406_elements_iff`, `art406_elements_negated_iff`, `art406_elements_edges` |
| Article 406 (two penalty tiers) | Elements established ∧ no especially major losses → basic tier (up to three years or criminal detention); elements established ∧ especially major losses → aggravated tier (three to seven years); the tiers are exclusive. | `art406_penalty_tiers_iff`, `art406_penalty_tiers_negated_iff`, `art406_penalty_tiers_exclusive`, `art406_penalty_tiers_edges` |
| Article 406 basic fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art406_basic_fixed_term_bounds_iff`, `art406_basic_fixed_term_bounds_negated_iff`, `art406_basic_fixed_term_bounds_edges` |
| Article 406 aggravated fixed-term bounds | Three to seven years is 36 to 84 months (Article 99 inclusive). | `art406_aggravated_fixed_term_bounds_iff`, `art406_aggravated_fixed_term_bounds_negated_iff`, `art406_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “state organ personnel”, “in the course of concluding or performing a contract”, “gross negligence”, “defrauded”, “major losses” and “especially major losses”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 406 are a three-way conjunction (state organ personnel in contract process ∧ defrauded through gross negligence ∧ major losses to state interests); the penalty has a basic and an especially-major-losses tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (6–36, 36–84). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ContractNegligenceFraudCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ContractNegligenceFraudCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第406条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-contract-negligence-fraud.json`](../../../../data/semantic_coverage/criminal-contract-negligence-fraud.json).
