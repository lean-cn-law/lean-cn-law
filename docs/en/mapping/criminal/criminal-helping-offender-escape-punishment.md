## Criminal Law Art. 417: helping criminals escape punishment

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 417: state organ personnel with duties to suppress criminal activities who tip off criminals or provide them convenience to help them escape punishment: up to three years or criminal detention; if the circumstances are serious: three to ten years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.HelpingOffenderEscapePunishmentCrime` · namespace `CnLaw.Semantics.CriminalHelpingOffenderEscapePunishment`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 417 (elements) | State organ personnel with duties to suppress criminal activities ∧ inform criminals or provide convenience ∧ help criminals escape punishment → elements established. | `art417_elements_iff`, `art417_elements_negated_iff`, `art417_elements_edges` |
| Article 417 (two penalty tiers) | Elements established ∧ not serious circumstances → basic tier (up to three years or criminal detention); elements established ∧ serious circumstances → aggravated tier (three to ten years); the tiers are exclusive. | `art417_penalty_tiers_iff`, `art417_penalty_tiers_negated_iff`, `art417_penalty_tiers_exclusive`, `art417_penalty_tiers_edges` |
| Article 417 basic fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art417_basic_fixed_term_bounds_iff`, `art417_basic_fixed_term_bounds_negated_iff`, `art417_basic_fixed_term_bounds_edges` |
| Article 417 aggravated fixed-term bounds | Three to ten years is 36 to 120 months (Article 99 inclusive). | `art417_aggravated_fixed_term_bounds_iff`, `art417_aggravated_fixed_term_bounds_negated_iff`, `art417_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “state organ personnel with duties to suppress criminal activities”, “criminals”, “tipping off”, “providing convenience”, “helping criminals escape punishment” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 417 are a three-way conjunction; the penalty has a basic and an aggravated tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (6–36, 36–120). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HelpingOffenderEscapePunishmentCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/HelpingOffenderEscapePunishmentCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第417条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-helping-offender-escape-punishment.json`](../../../../data/semantic_coverage/criminal-helping-offender-escape-punishment.json).
