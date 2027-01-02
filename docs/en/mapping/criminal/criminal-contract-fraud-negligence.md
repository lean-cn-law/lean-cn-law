## Criminal Law Art. 167: dereliction of duty in signing or performing contracts resulting in fraud

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 167: directly responsible personnel of State-owned companies, enterprises and institutions who, in signing or performing contracts, are defrauded due to serious irresponsibility, causing major losses to State interests: up to three years or criminal detention; causing especially major losses to State interests: three to seven years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ContractFraudNegligenceCrime` · namespace `CnLaw.Semantics.CriminalContractFraudNegligence`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 167 (elements) | Directly responsible personnel of State-owned companies, enterprises and institutions ∧ in signing or performing contracts ∧ defrauded due to serious irresponsibility ∧ causes major losses to State interests → elements established. | `art167_elements_iff`, `art167_elements_negated_iff`, `art167_elements_edges` |
| Article 167 (two penalty tiers) | Elements established ∧ no especially major loss → basic tier (up to three years or criminal detention); elements established ∧ especially major loss → aggravated tier (three to seven years); the tiers are exclusive. | `art167_penalty_tiers_iff`, `art167_penalty_tiers_negated_iff`, `art167_penalty_tiers_exclusive`, `art167_penalty_tiers_edges` |
| Article 167 basic fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art167_basic_fixed_term_bounds_iff`, `art167_basic_fixed_term_bounds_negated_iff`, `art167_basic_fixed_term_bounds_edges` |
| Article 167 aggravated fixed-term bounds | Three to seven years is 36 to 84 months (Article 99 inclusive). | `art167_aggravated_fixed_term_bounds_iff`, `art167_aggravated_fixed_term_bounds_negated_iff`, `art167_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “directly responsible personnel of State-owned companies, enterprises and institutions”, “in signing or performing contracts”, “seriously irresponsible and defrauded”, “major losses to State interests” and “especially major losses”; criminal detention; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 167 are a four-way conjunction; the penalty has a basic and an especially-major-loss tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (6–36, 36–84). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ContractFraudNegligenceCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ContractFraudNegligenceCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第167条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-contract-fraud-negligence.json`](../../../../data/semantic_coverage/criminal-contract-fraud-negligence.json).
