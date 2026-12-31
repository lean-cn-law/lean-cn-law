## Criminal Law Art. 216: patent counterfeiting

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 216: counterfeiting another person's patent, in serious circumstances: up to three years or criminal detention, and/or a fine. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PatentCounterfeitingCrime` · namespace `CnLaw.Semantics.CriminalPatentCounterfeiting`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 216 (elements) | Counterfeits another's patent ∧ serious circumstances → elements established. | `art216_elements_iff`, `art216_elements_negated_iff`, `art216_elements_edges` |
| Article 216 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and fine not modeled here. | `art216_fixed_term_bounds_iff`, `art216_fixed_term_bounds_negated_iff`, `art216_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “counterfeiting another person's patent” and “serious circumstances”; criminal detention and fine; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 216 are a two-way conjunction; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PatentCounterfeitingCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PatentCounterfeitingCrime.lean --check-downstream` (19 candidates: 19 valid, 0 invalid; killed 19/19, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第216条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-patent-counterfeiting.json`](../../../../data/semantic_coverage/criminal-patent-counterfeiting.json).
