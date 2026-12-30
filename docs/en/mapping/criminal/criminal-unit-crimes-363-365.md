## Criminal Law Art. 366: punishment of unit crimes in this section

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 366: where a unit commits a crime provided for in Articles 363, 364 or 365 of this section, a fine is imposed on the unit, and the directly responsible persons in charge and other directly responsible persons are punished according to the respective article.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.UnitCrimesSection363To365` · namespace `CnLaw.Semantics.CriminalUnitCrimesSection363To365`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 366 as to Article 363 (unit crime) | Unit ∧ commits a crime provided for in Article 363 → fine on the unit, and the directly responsible persons in charge and other directly responsible persons are punished according to Article 363. | `art366_unit_crime_363_iff`, `art366_unit_crime_363_negated_iff`, `art366_unit_crime_363_edges` |
| Article 366 as to Article 364 (unit crime) | Unit ∧ commits a crime provided for in Article 364 → fine on the unit, and the directly responsible persons in charge and other directly responsible persons are punished according to Article 364. | `art366_unit_crime_364_iff`, `art366_unit_crime_364_negated_iff`, `art366_unit_crime_364_edges` |
| Article 366 as to Article 365 (unit crime) | Unit ∧ commits a crime provided for in Article 365 → fine on the unit, and the directly responsible persons in charge and other directly responsible persons are punished according to Article 365. | `art366_unit_crime_365_iff`, `art366_unit_crime_365_negated_iff`, `art366_unit_crime_365_edges` |

**Outside this module.** The elements and penalties of Articles 363, 364 and 365 are not re-modeled here; the assessment of “unit” and “directly responsible persons in charge and other directly responsible persons” and the amount of fines are determined by external norms or facts.

**Scope note.** Article 366 is the unit-crime provision of this section (crimes of producing, trafficking and disseminating obscene materials); it applies separately to crimes under Articles 363, 364 and 365: a fine on the unit and punishment of the responsible persons according to the respective article. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnitCrimesSection363To365`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnitCrimesSection363To365.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第366条.md`, `第363条.md`, `第364条.md` and `第365条.md`; national coverage entries are in [`data/semantic_coverage/criminal-unit-crimes-363-365.json`](../../../../data/semantic_coverage/criminal-unit-crimes-363-365.json).
