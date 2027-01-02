## Criminal Law Art. 211: unit crimes under this section

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 211: where a unit commits a crime provided in Article 201, 203, 204, 207, 208 or 209 of this section, the unit shall be fined, and the directly responsible persons in charge and other directly responsible personnel shall be punished in accordance with the respective articles.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.UnitTaxCrimesCrime` · namespace `CnLaw.Semantics.CriminalUnitTaxCrimes`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 211 (unit crimes under this section) | Unit ∧ commits one of the crimes in Articles 201, 203, 204, 207, 208, 209 → unit fined and directly responsible personnel punished per respective articles. | `art211_unit_crimes_iff`, `art211_unit_crimes_negated_iff`, `art211_unit_crimes_edges` |

**Outside this module.** The assessment of “unit”, “crimes under Articles 201, 203, 204, 207, 208, 209 of this section” and “directly responsible persons in charge and other directly responsible personnel”; the elements and penalties of the respective articles — all determined by external norms or facts.

**Scope note.** The requirement of Article 211 is a two-way conjunction (the listed articles are aggregated into one element). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnitTaxCrimesCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnitTaxCrimesCrime.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第211条.md`; national coverage entries are in [`data/semantic_coverage/criminal-unit-tax-crimes.json`](../../../../data/semantic_coverage/criminal-unit-tax-crimes.json).
