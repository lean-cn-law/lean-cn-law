## Criminal Law Art. 261: abandonment

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 261: where a person who has a duty of support refuses to support an elderly, young, ill or otherwise incapable-of-independent-living person, under vile circumstances — up to five years, criminal detention or public surveillance. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.AbandonmentCrime` · namespace `CnLaw.Semantics.CriminalAbandonment`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 261 (elements) | (Elderly ∨ young ∨ ill ∨ otherwise lacking independent living ability) ∧ has a duty of support ∧ refuses to support ∧ vile circumstances → elements established. | `art261_abandonment_elements_iff`, `art261_abandonment_elements_negated_iff`, `art261_abandonment_elements_edges` |
| Article 261 fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and public surveillance not modeled here. | `art261_fixed_term_bounds_iff`, `art261_fixed_term_bounds_negated_iff`, `art261_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “elderly”, “young”, “ill”, “otherwise lacking independent living ability”, “duty of support”, “refuses to support” and “vile circumstances”; the civil and family-law basis of the duty of support; surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 261 are “(elderly ∨ young ∨ ill ∨ otherwise lacking independent living ability) ∧ has a duty of support ∧ refuses to support ∧ vile circumstances”; fixed-term months follow Articles 45 and 99 (6–60). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbandonmentCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbandonmentCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第261条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-abandonment.json`](../../../../data/semantic_coverage/criminal-abandonment.json).
