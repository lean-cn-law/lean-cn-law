## Criminal Law Art. 219-1: stealing, probing, buying or illegally providing trade secrets for overseas entities

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 219-1: stealing, probing, buying or illegally providing trade secrets for overseas institutions, organizations or personnel: up to five years, and/or a fine; in serious circumstances: five years or more and a fine.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.OverseasTradeSecretsCrime` · namespace `CnLaw.Semantics.CriminalOverseasTradeSecrets`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 219-1 (two penalty tiers) | Steals, probes, buys or illegally provides trade secrets for overseas institutions, organizations or personnel ∧ not serious → up to five years, and/or fine; serious → five years or more and fine; the tiers are exclusive. | `art219_1_penalty_tiers_iff`, `art219_1_penalty_tiers_negated_iff`, `art219_1_penalty_tiers_exclusive`, `art219_1_penalty_tiers_edges` |
| Article 219-1 fixed-term bounds | Basic 6–60 months; aggravated 60–180 months (Article 45 fifteen-year ceiling). | `art219_1_basic_fixed_term_bounds_iff`, `art219_1_aggravated_fixed_term_bounds_iff`, plus `*_negated_iff`/`*_edges` |

**Outside this module.** The assessment of “overseas institutions, organizations or personnel”, “stealing, probing, buying or illegally providing”, “trade secrets” and “serious circumstances”; sentencing discretion — all determined by external norms or facts.

**Scope note.** The two penalty tiers are exclusive; fixed-term months follow Articles 45 and 99 (6–60, 60–180). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OverseasTradeSecretsCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.OverseasTradeSecretsCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第219条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-overseas-trade-secrets.json`](../../../../data/semantic_coverage/criminal-overseas-trade-secrets.json).
