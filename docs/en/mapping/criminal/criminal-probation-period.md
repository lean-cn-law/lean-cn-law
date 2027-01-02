## Criminal Law Art. 73: probation period

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 73: the probation period for criminal detention is from the term originally imposed up to one year, but not less than two months. The probation period for fixed-term imprisonment is from the term originally imposed up to five years, but not less than one year. The probation period runs from the date the judgment becomes final. Article 99 (“above, below and within include the number itself”) supports the closed intervals.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ProbationPeriodCrime` · namespace `CnLaw.Semantics.CriminalProbationPeriod`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 73 para. 1 (detention probation period) | Original detention term ≤ probation period ≤ 12 months, and probation period ≥ 2 months (i.e. [max(original term, 2), 12]). | `art73_detention_probation_bounds_iff`, `art73_detention_probation_bounds_negated_iff`, `art73_detention_probation_bounds_edges` |
| Article 73 para. 2 (fixed-term probation period) | Original fixed-term term ≤ probation period ≤ 60 months, and probation period ≥ 12 months (i.e. [max(original term, 12), 60]). | `art73_fixed_term_probation_bounds_iff`, `art73_fixed_term_probation_bounds_negated_iff`, `art73_fixed_term_probation_bounds_edges` |

**Outside this module.** Announcing the “original term” and probation period, para. 3 commencement date, Article 72 probation conditions, revocation of probation, combined punishment and sentencing discretion — all determined by external norms or facts.

**Scope note.** Article 73 para. 1 sets the detention probation period as the closed interval [max(original term, 2), 12] months; para. 2 sets the fixed-term probation period as [max(original term, 12), 60] months (Article 99 inclusive). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProbationPeriodCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ProbationPeriodCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第073条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-probation-period.json`](../../../../data/semantic_coverage/criminal-probation-period.json).
