## Criminal Law Art. 230: evading commodity inspection

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 230: violating the Import and Export Commodity Inspection Law, evading commodity inspection, selling or using imported commodities subject to inspection without inspection, or exporting export commodities subject to inspection without passing inspection, in serious circumstances: up to three years or criminal detention, and/or a fine. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.EvadingCommodityInspectionCrime` · namespace `CnLaw.Semantics.CriminalEvadingCommodityInspection`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 230 (elements) | Violates the inspection law ∧ evades inspection ∧ (sells/uses uninspected imports or exports uninspected exports) ∧ serious circumstances → elements established. | `art230_elements_iff`, `art230_elements_negated_iff`, `art230_elements_edges` |
| Article 230 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and fine not modeled here. | `art230_fixed_term_bounds_iff`, `art230_fixed_term_bounds_negated_iff`, `art230_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “violating the Import and Export Commodity Inspection Law”, “evading inspection”, “import/export commodities subject to inspection”, “selling/using or exporting without inspection” and “serious circumstances”; criminal detention and fine; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 230 are a four-way conjunction; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EvadingCommodityInspectionCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EvadingCommodityInspectionCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第230条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-evading-commodity-inspection.json`](../../../../data/semantic_coverage/criminal-evading-commodity-inspection.json).
