## Criminal Law Art. 281: illegally producing or selling police equipment

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 281: illegally producing or selling uniforms of the people's police, vehicle license plates and other special marks or police equipment, under serious circumstances — up to three years, criminal detention or public surveillance, and/or a fine. Where a unit commits the offence of the preceding paragraph, the unit is fined and its directly responsible persons in charge and other directly responsible persons are punished under the preceding paragraph. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PoliceEquipmentProductionSaleCrime` · namespace `CnLaw.Semantics.CriminalPoliceEquipmentProductionSale`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 281(1) (elements) | Illegally produces or sells people's police uniforms, vehicle license plates and other special marks or police equipment ∧ serious circumstances → elements established. | `art281_police_equipment_elements_iff`, `art281_police_equipment_elements_negated_iff`, `art281_police_equipment_elements_edges` |
| Article 281 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention, public surveillance and fine not modeled here. | `art281_fixed_term_bounds_iff`, `art281_fixed_term_bounds_negated_iff`, `art281_fixed_term_bounds_edges` |
| Article 281(2) (unit crime) | Unit ∧ commits the paragraph 1 offence → the unit is fined and the directly responsible persons are punished under paragraph 1. | `art281_unit_crime_iff`, `art281_unit_crime_negated_iff`, `art281_unit_crime_edges` |

**Outside this module.** The assessment of “people's police uniforms, vehicle license plates and other special marks or police equipment”, “illegally produces or sells”, “serious circumstances”, “unit”, “directly responsible persons in charge and other directly responsible persons”; fine amounts; surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 281(1) are “illegally produces or sells people's police uniforms, vehicle license plates and other special marks or police equipment ∧ serious circumstances”, fixed-term 6–36; paragraph 2 conditions unit liability on “unit ∧ commits the paragraph 1 offence”. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PoliceEquipmentProductionSaleCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PoliceEquipmentProductionSaleCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第281条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-police-equipment-production-sale.json`](../../../../data/semantic_coverage/criminal-police-equipment-production-sale.json).
