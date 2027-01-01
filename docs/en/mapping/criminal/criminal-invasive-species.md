## Criminal Law Art. 344-1: illegally introducing, releasing or discarding invasive alien species

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 344-1: violating State regulations, illegally introducing, releasing or discarding invasive alien species, in serious circumstances: up to three years or criminal detention, and/or a fine.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.InvasiveSpeciesCrime` · namespace `CnLaw.Semantics.CriminalInvasiveSpecies`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 344-1 (elements) | Violates State regulations ∧ illegally introduces, releases or discards invasive alien species ∧ serious circumstances → elements established. | `art344_1_elements_iff`, `art344_1_elements_negated_iff`, `art344_1_elements_edges` |
| Article 344-1 fixed-term bounds | Up to three years = 6–36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled. | `art344_1_fixed_term_bounds_iff`, `art344_1_fixed_term_bounds_negated_iff`, `art344_1_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “violating State regulations”, “invasive alien species”, “introducing, releasing or discarding” and “serious circumstances”; sentencing discretion; criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 344-1 are a three-way conjunction; fixed-term months follow Articles 45 and 99 (6–36). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InvasiveSpeciesCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.InvasiveSpeciesCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第344条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-invasive-species.json`](../../../../data/semantic_coverage/criminal-invasive-species.json).
