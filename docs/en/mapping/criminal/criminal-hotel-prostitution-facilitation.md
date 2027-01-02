## Criminal Law Art. 361: personnel of hotels and similar units organizing, forcing, inducing, harbouring or introducing prostitution

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 361: personnel of hotels, catering services, cultural and entertainment businesses, taxi services and similar units who, using the conditions of their unit, organize, force, induce, harbour or introduce others into prostitution: convicted and punished under Articles 358 and 359. Where the principal person in charge of a unit listed in the preceding paragraph commits the crime in the preceding paragraph: punished more severely.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.HotelProstitutionFacilitationCrime` · namespace `CnLaw.Semantics.CriminalHotelProstitutionFacilitation`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 361 para. 1 (elements) | Personnel of listed units ∧ uses the unit's conditions ∧ organizes, forces, induces, harbours or introduces others into prostitution → convicted and punished under Articles 358 and 359. | `art361_paragraph_one_elements_iff`, `art361_paragraph_one_elements_negated_iff`, `art361_paragraph_one_elements_edges` |
| Article 361 para. 2 (principal punished more severely) | Principal person in charge of a listed unit ∧ commits the para. 1 crime → punished more severely. | `art361_paragraph_two_aggravation_iff`, `art361_paragraph_two_aggravation_negated_iff`, `art361_paragraph_two_aggravation_edges` |

**Outside this module.** The assessment of “personnel of listed units”, “using the unit's conditions”, “organizing, forcing, inducing, harbouring or introducing others into prostitution” and “principal person in charge”; the elements and penalties of Articles 358 and 359; the concrete extent of “punished more severely” — all determined by external norms or facts.

**Scope note.** The para. 1 elements are a three-way conjunction referring to Articles 358 and 359; the para. 2 requirement is a two-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HotelProstitutionFacilitationCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/HotelProstitutionFacilitationCrime.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; killed 16/16, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第361条.md`; national coverage entries are in [`data/semantic_coverage/criminal-hotel-prostitution-facilitation.json`](../../../../data/semantic_coverage/criminal-hotel-prostitution-facilitation.json).
