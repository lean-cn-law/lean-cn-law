## Criminal Law Art. 340: illegally fishing aquatic products

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 340: violating regulations on the protection of aquatic resources, fishing aquatic products in a closed fishing area, during a closed fishing season, or with prohibited tools or methods, if the circumstances are serious: up to three years, criminal detention, public surveillance or a fine. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.AquaticResourceFishingCrime` · namespace `CnLaw.Semantics.CriminalAquaticResourceFishing`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 340 (elements) | Violates aquatic resource protection regulations ∧ (fishes in a closed area ∨ closed season ∨ with prohibited tools or methods) ∧ serious circumstances → elements established. | `art340_elements_iff`, `art340_elements_negated_iff`, `art340_elements_edges` |
| Article 340 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention, public surveillance and fines not modeled here. | `art340_fixed_term_bounds_iff`, `art340_fixed_term_bounds_negated_iff`, `art340_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “aquatic resource protection regulations”, “closed fishing area”, “closed fishing season”, “prohibited tools or methods”, “aquatic products” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention, public surveillance and fines — all determined by external norms or facts.

**Scope note.** The elements of Article 340 are “violates aquatic resource protection regulations ∧ (closed area ∨ closed season ∨ prohibited tools or methods) ∧ serious circumstances”; the sanction is up to three years, criminal detention, public surveillance or a fine; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AquaticResourceFishingCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AquaticResourceFishingCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第340条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-aquatic-resource-fishing.json`](../../../../data/semantic_coverage/criminal-aquatic-resource-fishing.json).
