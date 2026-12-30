## Criminal Law Art. 100: prior-conviction reporting duty

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 100: a person who has lawfully suffered criminal punishment shall, when enlisting in the armed forces or seeking employment, truthfully report to the relevant unit that he has suffered criminal punishment, and shall not conceal it. A person who committed the crime under eighteen years of age and was sentenced to fixed-term imprisonment of five years or less is exempt from the reporting duty in the preceding paragraph. Article 99 (“above, below and within include the number itself”) supports the month bound.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PriorConvictionReportCrime` · namespace `CnLaw.Semantics.CriminalPriorConvictionReport`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 100 para. 1 (reporting duty) | Lawfully suffered criminal punishment ∧ at enlistment or employment → reporting duty established. | `art100_report_obligation_iff`, `art100_report_obligation_negated_iff`, `art100_report_obligation_edges` |
| Article 100 para. 2 (exemption) | Under eighteen at the time of the crime ∧ sentenced to fixed-term imprisonment of five years or less → exempt from the reporting duty in the preceding paragraph. | `art100_report_exemption_iff`, `art100_report_exemption_negated_iff`, `art100_report_exemption_edges` |
| Article 100 para. 2 age threshold | Age at the crime < 18 → under eighteen; age ≥ 18 → not. | `art100_age_threshold_iff`, `art100_age_threshold_negated_iff`, `art100_age_threshold_edges` |
| Article 100 para. 2 sentence threshold | Fixed-term months ≤ 60 (five years or less, inclusive, Article 99) → “five years or less”; > 60 months → not. | `art100_sentence_threshold_iff`, `art100_sentence_threshold_negated_iff`, `art100_sentence_threshold_edges` |

**Outside this module.** The assessment of “lawfully suffered criminal punishment”, “enlistment or employment”, “truthfully report”, “shall not conceal” and “the relevant unit”, and the consequences of breach; other penalty types as numeric treatment of “five years or less” — all determined by external norms or facts.

**Scope note.** Paragraph 1 duty takes a two-way conjunction; paragraph 2 exemption takes a two-way conjunction and numericizes “under eighteen” (age < 18) and “five years or less” (fixed-term months ≤ 60). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PriorConvictionReportCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PriorConvictionReportCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第100条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-prior-conviction-report.json`](../../../../data/semantic_coverage/criminal-prior-conviction-report.json).
