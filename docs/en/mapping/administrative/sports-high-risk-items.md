## Sports Law Art. 105: operation of high-risk sports items

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 105: operating high-risk sports items requires meeting the listed conditions — (1) sports facilities comply with national standards; (2) a required number of social sports instructors and rescuers holding corresponding national vocational qualification certificates or vocational skill level certificates; (3) corresponding safety guarantee, emergency rescue systems and measures — and applying to the county-level-or-above sports administrative department; the department shall conduct on-site verification within 30 days of receipt and decide to approve or not; approved applicants receive a license, denied applicants are notified in writing with reasons; the State Council sports administrative department, together with relevant departments, formulates, adjusts and publishes the high-risk sports item catalogue.

Module `CnLaw.Semantics.Administrative.Sports.HighRiskSportsItems`, namespace `CnLaw.Semantics.Administrative.Sports.HighRiskSportsItems`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 105(1) | Facilities meet national standards ∧ required certified guides/rescuers ∧ safety and emergency systems ∧ application to sports department → Article 105 satisfied. | `art105_high_risk_sports_items_iff`, `art105_high_risk_sports_items_negated_iff`, `art105_high_risk_sports_items_edges` |
| Article 105(2),(3) (supporting) | On-site verification and decision within 30 days ∧ license/denial notice with reasons ∧ catalogue formulated/adjusted/published; article and paragraph pinned by theorem. | `art105_high_risk_sports_items_iff`, `art105_supporting_provisions` |

**Outside this module.** The assessment of conditions, application, 30-day deadline, decisions and catalogue — all determined by external norms or facts.

**Scope note.** Article 105 is a seven-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.HighRiskSportsItems`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.HighRiskSportsItems.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第105条.md`; national coverage entries are in [`data/semantic_coverage/sports-high-risk-items.json`](../../../../data/semantic_coverage/sports-high-risk-items.json).
