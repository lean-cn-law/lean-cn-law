## Criminal Law Art. 447: releasing prisoners of war

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 447: releasing prisoners of war: up to five years; releasing important prisoners of war, multiple prisoners of war or in other serious circumstances: five years or more. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ReleasingPowCrime` · namespace `CnLaw.Semantics.CriminalReleasingPow`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 447 (two penalty tiers) | Releases POWs without important/multiple/serious circumstances → basic tier; releases POWs and important/multiple/serious circumstances → aggravated tier; the tiers are exclusive. | `art447_penalty_tiers_iff`, `art447_penalty_tiers_negated_iff`, `art447_penalty_tiers_exclusive`, `art447_penalty_tiers_edges` |
| Article 447 basic fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive). | `art447_basic_fixed_term_bounds_iff`, `art447_basic_fixed_term_bounds_negated_iff`, `art447_basic_fixed_term_bounds_edges` |
| Article 447 aggravated fixed-term bounds | Five years or more is 60 to 180 months (Article 45 fifteen-year ceiling; Article 99 inclusive). | `art447_aggravated_fixed_term_bounds_iff`, `art447_aggravated_fixed_term_bounds_negated_iff`, `art447_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “releasing POWs”, “important prisoners of war”, “multiple prisoners of war” and “other serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** Article 447 has a basic and an aggravated tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (6–60, 60–180; the aggravated tier's ceiling follows Article 45's fifteen-year general maximum). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ReleasingPowCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ReleasingPowCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第447条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-releasing-pow.json`](../../../../data/semantic_coverage/criminal-releasing-pow.json).
