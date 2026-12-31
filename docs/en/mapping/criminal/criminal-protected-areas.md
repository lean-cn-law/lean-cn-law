## Criminal Law Art. 342-1: damaging protected natural areas

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 342-1: violating regulations on protected natural areas, carrying out reclamation or development activities or constructing buildings in national parks or national nature reserves, causing serious consequences or other vile circumstances: up to five years or criminal detention, and/or a fine. Where the act in the preceding paragraph simultaneously constitutes another crime: convicted and punished under the heavier penalty.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ProtectedAreasCrime` · namespace `CnLaw.Semantics.CriminalProtectedAreas`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 342-1 para. 1 (elements) | Violates protected area regulations ∧ carries out reclamation/development or construction in national parks or national nature reserves ∧ serious consequences or other vile circumstances → elements established. | `art342_1_elements_iff`, `art342_1_elements_negated_iff`, `art342_1_elements_edges` |
| Article 342-1 para. 1 fixed-term bounds | Up to five years = 6–60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled. | `art342_1_fixed_term_bounds_iff`, `art342_1_fixed_term_bounds_negated_iff`, `art342_1_fixed_term_bounds_edges` |
| Article 342-1 para. 2 (concurrence) | Commits para. 1 act ∧ simultaneously constitutes another crime → convicted and punished under the heavier penalty. | `art342_1_concurrence_iff`, `art342_1_concurrence_negated_iff`, `art342_1_concurrence_edges` |

**Outside this module.** The assessment of “violating protected area regulations”, “national parks and national nature reserves”, “reclamation, development or construction”, “serious consequences or other vile circumstances” and “heavier penalty”; sentencing discretion; criminal detention — all determined by external norms or facts.

**Scope note.** The para. 1 elements are a three-way conjunction; fixed-term months follow Articles 45 and 99 (6–60); para. 2 is a two-way concurrence conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProtectedAreasCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.ProtectedAreasCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第342条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-protected-areas.json`](../../../../data/semantic_coverage/criminal-protected-areas.json).
