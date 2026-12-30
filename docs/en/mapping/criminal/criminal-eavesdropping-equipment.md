## Criminal Law Art. 284: illegally using special eavesdropping or photo-taking equipment

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 284: illegally using special eavesdropping or photo-taking equipment, causing serious consequences — up to two years, criminal detention or public surveillance. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.EavesdroppingEquipmentCrime` · namespace `CnLaw.Semantics.CriminalEavesdroppingEquipment`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 284 (elements) | Illegally uses special eavesdropping or photo-taking equipment ∧ causes serious consequences → elements established. | `art284_eavesdropping_equipment_elements_iff`, `art284_eavesdropping_equipment_elements_negated_iff`, `art284_eavesdropping_equipment_elements_edges` |
| Article 284 fixed-term bounds | Up to two years is 6 to 24 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and public surveillance not modeled here. | `art284_fixed_term_bounds_iff`, `art284_fixed_term_bounds_negated_iff`, `art284_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “special eavesdropping or photo-taking equipment”, “illegally uses” and “causes serious consequences”; surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 284 are “illegally uses special eavesdropping or photo-taking equipment ∧ causes serious consequences”; fixed-term months follow Articles 45 and 99 (6–24). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EavesdroppingEquipmentCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EavesdroppingEquipmentCrime.lean --check-downstream` (19 candidates: 19 valid, 0 invalid; killed 19/19, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第284条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-eavesdropping-equipment.json`](../../../../data/semantic_coverage/criminal-eavesdropping-equipment.json).
