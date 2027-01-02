## Criminal Law Art. 74: probation excluded for recidivists and ringleaders of criminal groups

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 74: probation shall not be granted to recidivists or ringleaders of criminal groups.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ProbationExclusionCrime` · namespace `CnLaw.Semantics.CriminalProbationExclusion`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 74 (probation exclusion) | Recidivist ∨ ringleader of a criminal group → probation not applied. | `art74_probation_exclusion_iff`, `art74_probation_exclusion_negated_iff`, `art74_probation_exclusion_edges` |

**Outside this module.** The assessment of “recidivist”, “criminal group” and “ringleader”; Article 72 probation conditions, Article 73 probation period, Articles 65 and 66 recidivism provisions, Article 26 criminal group provisions; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The Article 74 exclusion is “recidivist ∨ ringleader of a criminal group” (or). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProbationExclusionCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ProbationExclusionCrime.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第074条.md`; national coverage entries are in [`data/semantic_coverage/criminal-probation-exclusion.json`](../../../../data/semantic_coverage/criminal-probation-exclusion.json).
