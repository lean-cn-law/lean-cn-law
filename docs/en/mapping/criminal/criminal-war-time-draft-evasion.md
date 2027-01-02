## Criminal Law Art. 376: refusing or evading call-up or military training in wartime; refusing or evading military service in wartime

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 376 (two paragraphs): paragraph 1 — reserve personnel refusing or evading call-up or military training in wartime, if the circumstances are serious: up to three years or criminal detention. Paragraph 2 — a citizen refusing or evading military service in wartime, if the circumstances are serious: up to two years or criminal detention. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.WartimeDraftEvasionCrime` · namespace `CnLaw.Semantics.CriminalWartimeDraftEvasion`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 376 para. 1 (elements) | Reserve personnel ∧ refuses or evades call-up or military training in wartime ∧ serious circumstances → elements established. | `art376_para1_elements_iff`, `art376_para1_elements_negated_iff`, `art376_para1_elements_edges` |
| Article 376 para. 1 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art376_para1_fixed_term_bounds_iff`, `art376_para1_fixed_term_bounds_negated_iff`, `art376_para1_fixed_term_bounds_edges` |
| Article 376 para. 2 (elements) | Citizen ∧ refuses or evades military service in wartime ∧ serious circumstances → elements established. | `art376_para2_elements_iff`, `art376_para2_elements_negated_iff`, `art376_para2_elements_edges` |
| Article 376 para. 2 fixed-term bounds | Up to two years is 6 to 24 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art376_para2_fixed_term_bounds_iff`, `art376_para2_fixed_term_bounds_negated_iff`, `art376_para2_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “reserve personnel”, “wartime”, “call-up”, “military training”, “military service” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The two paragraphs of Article 376 are modeled separately: para. 1 applies to reserve personnel with up to three years or criminal detention; para. 2 applies to citizens with up to two years or criminal detention; fixed-term months follow Articles 45 and 99 (6–36, 6–24). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeDraftEvasionCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (see CI for the commit); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeDraftEvasionCrime.lean --check-downstream` (46 candidates generated, 24 selected deterministically under the default cap, all 24 valid and killed). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第376条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-war-time-draft-evasion.json`](../../../../data/semantic_coverage/criminal-war-time-draft-evasion.json).
