## Criminal Law Art. 323: intentionally destroying border markers, boundary posts or permanent surveying markers

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 323: intentionally destroying boundary tablets or boundary posts on the national border, or permanent surveying markers: up to three years or criminal detention. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.DestroyingBorderMarkersCrime` · namespace `CnLaw.Semantics.CriminalDestroyingBorderMarkers`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 323 (elements) | Intentionally destroys boundary tablets or posts on the national border ∨ intentionally destroys permanent surveying markers → elements established; not established only when neither object is destroyed. | `art323_elements_iff`, `art323_elements_negated_iff`, `art323_elements_edges` |
| Article 323 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art323_fixed_term_bounds_iff`, `art323_fixed_term_bounds_negated_iff`, `art323_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “boundary tablets or posts on the national border”, “permanent surveying markers” and “intentionally destroying”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 323 are alternative acts on two kinds of object; the sanction is up to three years or criminal detention; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DestroyingBorderMarkersCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DestroyingBorderMarkersCrime.lean --check-downstream` (19 candidates: 19 valid, 0 invalid; killed 19/19, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第323条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-destroying-border-markers.json`](../../../../data/semantic_coverage/criminal-destroying-border-markers.json).
