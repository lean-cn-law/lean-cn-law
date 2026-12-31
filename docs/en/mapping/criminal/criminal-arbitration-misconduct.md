## Criminal Law Art. 399-1: perverting the law in arbitration

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 399-1: persons who bear arbitration duties according to law and, in arbitration activities, deliberately violate facts and law to make an unlawful award, in serious circumstances: up to three years or criminal detention; in especially serious circumstances: three to seven years.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ArbitrationMisconductCrime` · namespace `CnLaw.Semantics.CriminalArbitrationMisconduct`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 399-1 (two penalty tiers) | Arbitrator deliberately perverts facts and law to make an unlawful award in arbitration ∧ serious ∧ not especially serious → up to three years or criminal detention; especially serious → three to seven years; the tiers are exclusive. | `art399_1_penalty_tiers_iff`, `art399_1_penalty_tiers_negated_iff`, `art399_1_penalty_tiers_exclusive`, `art399_1_penalty_tiers_edges` |
| Article 399-1 fixed-term bounds | Basic 6–36 months; aggravated 36–84 months. | `art399_1_basic_fixed_term_bounds_iff`, `art399_1_aggravated_fixed_term_bounds_iff`, plus `*_negated_iff`/`*_edges` |

**Outside this module.** The assessment of “persons bearing arbitration duties according to law”, “arbitration activities”, “deliberately violating facts and law to make an unlawful award”, “serious circumstances” and “especially serious circumstances”; sentencing discretion; criminal detention — all determined by external norms or facts.

**Scope note.** The two penalty tiers are exclusive; fixed-term months follow Articles 45 and 99 (6–36, 36–84). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ArbitrationMisconductCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.ArbitrationMisconductCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第399条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-arbitration-misconduct.json`](../../../../data/semantic_coverage/criminal-arbitration-misconduct.json).
