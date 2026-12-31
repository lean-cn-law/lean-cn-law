## Criminal Law Art. 262-2: organizing minors to engage in acts violating public security administration

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 262-2: organizing minors to commit theft, fraud, snatching, extortion or other acts violating public security administration: up to three years or criminal detention, and fine; in serious circumstances: three to seven years and fine.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingMinorsViolationsCrime` · namespace `CnLaw.Semantics.CriminalOrganizingMinorsViolations`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 262-2 (two penalty tiers) | Organizes minors to commit theft, fraud, snatching, extortion or other acts violating public security administration ∧ not serious → up to three years or criminal detention, and fine; serious → three to seven years and fine; the tiers are exclusive. | `art262_2_penalty_tiers_iff`, `art262_2_penalty_tiers_negated_iff`, `art262_2_penalty_tiers_exclusive`, `art262_2_penalty_tiers_edges` |
| Article 262-2 (age requirement) | Organizes violation acts ∧ minor age < 18 → “minors”. | `art262_2_minor_age_requirement_iff`, `art262_2_minor_age_requirement_negated_iff`, `art262_2_minor_age_requirement_edges` |
| Article 262-2 fixed-term bounds | Basic 6–36 months; aggravated 36–84 months. | `art262_2_basic_fixed_term_bounds_iff`, `art262_2_aggravated_fixed_term_bounds_iff`, plus `*_negated_iff`/`*_edges` |

**Outside this module.** The assessment of “organizing”, “theft, fraud, snatching, extortion or other acts violating public security administration” and “serious circumstances”; sentencing discretion; criminal detention — all determined by external norms or facts.

**Scope note.** The two penalty tiers are exclusive; fixed-term months follow Articles 45 and 99 (6–36, 36–84); “minors” has a separate numeric age model (age < 18, see assumptions). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingMinorsViolationsCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingMinorsViolationsCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第262条之二.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-organizing-minors-violations.json`](../../../../data/semantic_coverage/criminal-organizing-minors-violations.json).
