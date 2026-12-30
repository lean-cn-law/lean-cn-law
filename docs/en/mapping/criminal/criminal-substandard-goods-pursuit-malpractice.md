## Criminal Law Art. 414: conniving at crimes of producing or selling fake or substandard goods

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 414: state organ personnel responsible for pursuing crimes of producing or selling fake or substandard goods who engage in favouritism and malpractice, fail to perform the statutory duty of pursuit, if the circumstances are serious: up to five years or criminal detention. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.SubstandardGoodsPursuitMalpracticeCrime` · namespace `CnLaw.Semantics.CriminalSubstandardGoodsPursuitMalpractice`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 414 (elements) | State organ personnel responsible for pursuing crimes of producing or selling fake or substandard goods ∧ engage in favouritism and malpractice ∧ fail to perform the statutory duty of pursuit ∧ serious circumstances → elements established. | `art414_elements_iff`, `art414_elements_negated_iff`, `art414_elements_edges` |
| Article 414 fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art414_fixed_term_bounds_iff`, `art414_fixed_term_bounds_negated_iff`, `art414_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “state organ personnel responsible for pursuing crimes of producing or selling fake or substandard goods”, “favouritism and malpractice”, “failing to perform the statutory duty of pursuit” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 414 are a four-way conjunction; the sanction is up to five years or criminal detention; fixed-term months follow Articles 45 and 99 (6–60). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SubstandardGoodsPursuitMalpracticeCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SubstandardGoodsPursuitMalpracticeCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第414条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-substandard-goods-pursuit-malpractice.json`](../../../../data/semantic_coverage/criminal-substandard-goods-pursuit-malpractice.json).
