## Criminal Law Art. 42: term of criminal detention

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 42: the term of criminal detention is one month or more but six months or less. Article 99 (“above, below and within include the number itself”) supports the closed interval.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.DetentionTermBoundsCrime` · namespace `CnLaw.Semantics.CriminalDetentionTermBounds`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 42 (term of criminal detention) | Detention term in months must be between 1 and 6 (inclusive, Article 99). | `art42_detention_term_bounds_iff`, `art42_detention_term_bounds_negated_iff`, `art42_detention_term_bounds_edges` |

**Outside this module.** Announcing the detention term and credit computation; Article 43 execution, Article 44 term credit, Article 69 detention term under combined punishment — all determined by external norms or facts.

**Scope note.** Article 42 detention term is the closed interval [1, 6] months (Article 99 inclusive). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DetentionTermBoundsCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DetentionTermBoundsCrime.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第042条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-detention-term-bounds.json`](../../../../data/semantic_coverage/criminal-detention-term-bounds.json).
