## Criminal Law Art. 373: inciting military personnel to desert, employing deserters

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 373: inciting military personnel to leave their units, or knowingly employing military personnel who have left their units, if the circumstances are serious: up to three years, criminal detention or public surveillance. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.IncitingMilitaryDesertionCrime` · namespace `CnLaw.Semantics.CriminalIncitingMilitaryDesertion`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 373 (elements) | (Incites military personnel to leave their units ∨ knowingly employs military personnel who have left their units) ∧ serious circumstances → elements established. | `art373_elements_iff`, `art373_elements_negated_iff`, `art373_elements_edges` |
| Article 373 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and public surveillance not modeled here. | `art373_fixed_term_bounds_iff`, `art373_fixed_term_bounds_negated_iff`, `art373_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “military personnel”, “leaving their units”, “inciting”, “knowingly”, “employing” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention and public surveillance — all determined by external norms or facts.

**Scope note.** The elements of Article 373 are “(incites military personnel to leave their units ∨ knowingly employs deserters) ∧ serious circumstances”; the sanction is up to three years, criminal detention or public surveillance; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IncitingMilitaryDesertionCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IncitingMilitaryDesertionCrime.lean --check-downstream` (23 candidates: 23 valid, 0 invalid; killed 23/23, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第373条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-inciting-military-desertion.json`](../../../../data/semantic_coverage/criminal-inciting-military-desertion.json).
