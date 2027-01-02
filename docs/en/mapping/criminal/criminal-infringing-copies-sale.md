## Criminal Law Art. 218: selling infringing copies

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 218: for the purpose of profit, selling copies knowing them to be infringing copies provided in Article 217, where the illegal gains are huge or other serious circumstances exist: up to five years, and a fine or solely a fine. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.InfringingCopiesSaleCrime` · namespace `CnLaw.Semantics.CriminalInfringingCopiesSale`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 218 (elements) | For profit ∧ sells infringing copies under Article 217 knowingly ∧ huge illegal gains or other serious circumstances → elements established. | `art218_elements_iff`, `art218_elements_negated_iff`, `art218_elements_edges` |
| Article 218 fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); fine not modeled here. | `art218_fixed_term_bounds_iff`, `art218_fixed_term_bounds_negated_iff`, `art218_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “for profit”, “knowingly”, “infringing copies under Article 217” and “huge illegal gains or other serious circumstances”; fine; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 218 are a three-way conjunction; fixed-term months follow Articles 45 and 99 (6–60). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InfringingCopiesSaleCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InfringingCopiesSaleCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第218条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-infringing-copies-sale.json`](../../../../data/semantic_coverage/criminal-infringing-copies-sale.json).
