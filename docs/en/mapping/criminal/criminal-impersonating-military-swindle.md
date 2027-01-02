## Criminal Law Art. 372: impersonating military personnel and swindling

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 372: impersonating military personnel and swindling: up to three years, criminal detention, public surveillance or deprivation of political rights; if the circumstances are serious: three to ten years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ImpersonatingMilitarySwindleCrime` · namespace `CnLaw.Semantics.CriminalImpersonatingMilitarySwindle`.

[`art372ImpersonationModel`](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/NationalSecurityDefenseAndMilitaryDuty.lean) already covers Article 372. The [coverage file](../../../../data/semantic_coverage/criminal-national-security-defense-military-duty.json) lists the joint theorem `art368_and_art372_tiers_iff` under Article 368. The existing model encodes the full penalty bands of 0–36 and 36–120 months. The basic band includes criminal detention, public surveillance or deprivation of political rights alone. This module evaluates both tiers in three-valued logic and checks only fixed-term imprisonment, at 6–36 and 36–120 months respectively. When the elements are established but seriousness is undetermined, the existing model selects the basic band. Both tiers remain undetermined here.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 372 (elements) | Impersonates military personnel ∧ swindles → elements established. | `art372_elements_iff`, `art372_elements_negated_iff`, `art372_elements_edges` |
| Article 372 (two penalty tiers) | Elements established ∧ not serious circumstances → basic tier (up to three years, criminal detention, public surveillance or deprivation of political rights); elements established ∧ serious circumstances → aggravated tier (three to ten years); the tiers are exclusive. | `art372_penalty_tiers_iff`, `art372_penalty_tiers_negated_iff`, `art372_penalty_tiers_exclusive`, `art372_penalty_tiers_edges` |
| Article 372 basic fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention, public surveillance and deprivation of political rights not modeled here. | `art372_basic_fixed_term_bounds_iff`, `art372_basic_fixed_term_bounds_negated_iff`, `art372_basic_fixed_term_bounds_edges` |
| Article 372 aggravated fixed-term bounds | Three to ten years is 36 to 120 months (Article 99 inclusive). | `art372_aggravated_fixed_term_bounds_iff`, `art372_aggravated_fixed_term_bounds_negated_iff`, `art372_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “military personnel”, “impersonating”, “swindling” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention, public surveillance and deprivation of political rights — all determined by external norms or facts.

**Scope note.** The elements of Article 372 are “impersonates military personnel ∧ swindles”; the penalty has a basic and an aggravated tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (6–36, 36–120). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ImpersonatingMilitarySwindleCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ImpersonatingMilitarySwindleCrime.lean --check-downstream` (24 mutants sampled locally, all valid and killed). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第372条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-impersonating-military-swindle.json`](../../../../data/semantic_coverage/criminal-impersonating-military-swindle.json).
